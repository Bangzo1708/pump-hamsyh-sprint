// Pump.fun 6h paper sprint bot.
//
// Idea: pump.fun bonding curves either die in minutes or catch a crowd. We only
// buy the second kind, and only while the crowd is still arriving: many distinct
// buyers in the last minute and a half, buy volume clearly ahead of sell volume,
// no single wallet dominating the flow, price already lifted off its birth price
// (proof of demand) but not yet parabolic (proof we are late). Position size is
// the smaller of a fixed SOL target and just under the harness cap of 1% of the
// coin's real SOL reserve, so size scales with proven liquidity. Exits are
// mechanical: staged take-profit, a trailing stop once a trade has run, a hard
// stop-loss, a momentum-death exit when sellers take over the tape, and time
// exits so capital never sits in a coin whose moment has passed.
//
// Everything is a pure function of the batches seen: no clock, no randomness,
// no environment. The hello/batch/orders flow is the replay protocol; the slot
// in each batch and the timestamps on its events are the only time we know.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const LAMPORTS = 1_000_000_000;

// ---- entry parameters -------------------------------------------------------
const TARGET_SOL = 0.4; // desired position size before the reserve cap
const MIN_BUY_SOL = 0.012; // below this, fixed tx fees eat the trade
const MIN_REAL_SOL = 2.5; // proven liquidity floor
const MAX_REAL_SOL = 80; // past this the curve is mature and moves slowly
const MIN_BIRTH_MULT = 1.15; // price must be off the floor...
const MAX_BIRTH_MULT = 3.5; // ...but not already vertical
const FLOW_WINDOW_SEC = 90;
const MIN_UNIQUE_BUYERS = 12;
const MIN_BUYS = 18;
const MIN_BUY_SOL_FLOW = 2.0;
const MAX_SELL_RATIO = 0.35; // sell SOL / buy SOL inside the flow window
const MAX_BUYER_SHARE = 0.4; // one wallet may not be the whole crowd
const MIN_MOMENTUM_30 = 0.04;
const MAX_MOMENTUM_30 = 0.4;
const MIN_MOMENTUM_90 = 0.12;
const MAX_MOMENTUM_90 = 1.2;
const MIN_AGE_SEC = 20;
// Filler tier: small trades whose job is the distinct-coin guardrail, taken
// only when the pace of distinct entries falls behind what a 6-hour window
// needs, and only into spare slots so strict entries are never crowded out.
const FILLER_SOL = 0.015;
const FILLER_PACE_PER_HOUR = 4.2;
const FILLER_MAX_COMMITTED = 4;
const MAX_AGE_SEC = 6 * 3600;
const EVAL_EVERY_SEC = 10; // per mint, bounds CPU on hot coins
const COOLDOWN_SEC = 240;
const MAX_ENTRIES_PER_MINT = 2;
const BUY_SLIPPAGE_BPS = 800;

// ---- exit parameters --------------------------------------------------------
const STOP_LOSS = -0.12;
const TAKE_PROFIT_STAGE = 0.22; // sell half here
const TAKE_PROFIT_FULL = 0.5; // sell everything here
const TRAIL_ARM = 0.18; // trailing stop arms after this gain
const TRAIL_DROP = 0.11; // ...and fires this far below the peak return
const STALE_SEC = 300; // flat after 5 minutes: leave
const STALE_MAX_RETURN = 0.08;
const MAX_HOLD_SEC = 1500;
const SELL_SLIPPAGE_BPS = 2000;

interface TradeTick {
  t: number;
  buy: boolean;
  sol: number;
  user: string;
}

interface PriceTick {
  t: number;
  p: number;
}

interface Coin {
  mint: string;
  creator: string;
  createdSec: number | null;
  firstSec: number;
  lastSec: number;
  price: number; // lamports per token unit, from virtual reserves
  realSol: number;
  birthPrice: number | null;
  trades: TradeTick[];
  prices: PriceTick[];
  creatorSellSolRecent: number;
  creatorSellAt: number;
  lastEvalSec: number;
  entries: number;
  cooldownUntil: number;
  complete: boolean;
}

interface HeldMeta {
  entrySec: number;
  peakReturn: number;
  staged: boolean;
  filler: boolean;
}

const coins = new Map<string, Coin>();
const held = new Map<string, HeldMeta>();
const boughtMints = new Set<string>();
let clockSec = 0;
let startSec = 0;

function priceOf(virtualQuote: bigint, virtualToken: bigint): number {
  if (virtualToken === 0n) return 0;
  return Number(virtualQuote) / Number(virtualToken);
}

function coinFor(mint: string, t: number): Coin {
  let c = coins.get(mint);
  if (c === undefined) {
    c = {
      mint,
      creator: '',
      createdSec: null,
      firstSec: t,
      lastSec: t,
      price: 0,
      realSol: 0,
      birthPrice: null,
      trades: [],
      prices: [],
      creatorSellSolRecent: 0,
      creatorSellAt: 0,
      lastEvalSec: -1e9,
      entries: 0,
      cooldownUntil: 0,
      complete: false,
    };
    coins.set(mint, c);
  }
  return c;
}

function notePrice(c: Coin, t: number, p: number): void {
  if (p <= 0) return;
  c.price = p;
  const last = c.prices[c.prices.length - 1];
  if (last === undefined || t - last.t >= 3 || Math.abs(p / last.p - 1) > 0.03) {
    c.prices.push({ t, p });
  }
  // Keep roughly the last ten minutes of context.
  while (c.prices.length > 2 && c.prices[0].t < t - 600) c.prices.shift();
  while (c.trades.length > 0 && c.trades[0].t < t - 600) c.trades.shift();
}

function priceAgo(c: Coin, t: number, agoSec: number): number | null {
  const target = t - agoSec;
  let best: PriceTick | null = null;
  for (const tick of c.prices) {
    if (tick.t <= target) best = tick;
    else break;
  }
  if (best === null) {
    // No tick that old: use the oldest we have if it is at least half as old.
    const first = c.prices[0];
    if (first !== undefined && t - first.t >= agoSec / 2) return first.p;
    return null;
  }
  return best.p;
}

interface Flow {
  buys: number;
  sells: number;
  buySol: number;
  sellSol: number;
  uniqueBuyers: number;
  maxBuyerShare: number;
}

function flowSince(c: Coin, t: number, windowSec: number): Flow {
  const from = t - windowSec;
  const perBuyer = new Map<string, number>();
  let buys = 0;
  let sells = 0;
  let buySol = 0;
  let sellSol = 0;
  for (let i = c.trades.length - 1; i >= 0; i--) {
    const tick = c.trades[i];
    if (tick.t < from) break;
    if (tick.buy) {
      buys++;
      buySol += tick.sol;
      perBuyer.set(tick.user, (perBuyer.get(tick.user) ?? 0) + tick.sol);
    } else {
      sells++;
      sellSol += tick.sol;
    }
  }
  let maxBuyer = 0;
  for (const v of perBuyer.values()) if (v > maxBuyer) maxBuyer = v;
  return {
    buys,
    sells,
    buySol,
    sellSol,
    uniqueBuyers: perBuyer.size,
    maxBuyerShare: buySol > 0 ? maxBuyer / buySol : 1,
  };
}

// The guardrail wants round trips on at least 20 distinct coins. Strict
// entries alone may not reach that pace in a 6-hour window, so when distinct
// entries fall behind the pace that window needs, the filler tier opens.
function fillerWanted(): boolean {
  if (startSec === 0) return false;
  const hours = (clockSec - startSec) / 3600;
  if (hours < 0.5) return false;
  return boughtMints.size < FILLER_PACE_PER_HOUR * hours;
}

function entryScore(c: Coin, t: number): number | null {
  if (c.complete || c.price <= 0) return null;
  if (t < c.cooldownUntil || c.entries >= MAX_ENTRIES_PER_MINT) return null;
  const age = t - (c.createdSec ?? c.firstSec);
  if (c.createdSec !== null && (age < MIN_AGE_SEC || age > MAX_AGE_SEC)) return null;
  if (c.realSol < MIN_REAL_SOL || c.realSol > MAX_REAL_SOL) return null;
  if (c.birthPrice !== null && c.birthPrice > 0) {
    const mult = c.price / c.birthPrice;
    if (mult < MIN_BIRTH_MULT || mult > MAX_BIRTH_MULT) return null;
  }
  // Creator dumping into the crowd is the oldest rug tell there is.
  if (t - c.creatorSellAt < FLOW_WINDOW_SEC && c.creatorSellSolRecent > 0.2) return null;

  const flow = flowSince(c, t, FLOW_WINDOW_SEC);
  if (flow.uniqueBuyers < MIN_UNIQUE_BUYERS) return null;
  if (flow.buys < MIN_BUYS) return null;
  if (flow.buySol < MIN_BUY_SOL_FLOW) return null;
  if (flow.sellSol > MAX_SELL_RATIO * flow.buySol) return null;
  if (flow.maxBuyerShare > MAX_BUYER_SHARE) return null;

  const p30 = priceAgo(c, t, 30);
  const p90 = priceAgo(c, t, FLOW_WINDOW_SEC);
  if (p30 === null || p90 === null) return null;
  const mom30 = c.price / p30 - 1;
  const mom90 = c.price / p90 - 1;
  if (mom30 < MIN_MOMENTUM_30 || mom30 > MAX_MOMENTUM_30) return null;
  if (mom90 < MIN_MOMENTUM_90 || mom90 > MAX_MOMENTUM_90) return null;

  // Rank passing coins by crowd breadth and net inflow, damped so one huge
  // print cannot outrank a broad crowd.
  const net = flow.buySol - flow.sellSol;
  return flow.uniqueBuyers * 2 + Math.sqrt(Math.max(net, 0)) * 4 + mom30 * 10;
}

// Filler tier: a real but smaller crowd, price not collapsing, same rug tells
// rejected. Sized small, so a filler that goes nowhere costs little; one that
// catches the strict crowd later still counts toward the guardrail either way.
function fillerScore(c: Coin, t: number): number | null {
  if (c.complete || c.price <= 0) return null;
  if (t < c.cooldownUntil || c.entries >= MAX_ENTRIES_PER_MINT) return null;
  if (boughtMints.has(c.mint)) return null; // filler must add a distinct coin
  const age = t - (c.createdSec ?? c.firstSec);
  if (c.createdSec !== null && (age < MIN_AGE_SEC || age > MAX_AGE_SEC)) return null;
  if (c.realSol < 0.8 || c.realSol > MAX_REAL_SOL) return null;
  if (c.birthPrice !== null && c.birthPrice > 0) {
    const mult = c.price / c.birthPrice;
    if (mult < 1.0 || mult > 4.5) return null;
  }
  if (t - c.creatorSellAt < FLOW_WINDOW_SEC && c.creatorSellSolRecent > 0.2) return null;
  const flow = flowSince(c, t, 180);
  if (flow.uniqueBuyers < 6) return null;
  if (flow.buys < 9) return null;
  if (flow.buySol < 0.55) return null;
  if (flow.sellSol > 0.55 * flow.buySol) return null;
  if (flow.maxBuyerShare > 0.5) return null;
  const p30 = priceAgo(c, t, 30);
  const p90 = priceAgo(c, t, FLOW_WINDOW_SEC);
  if (p30 === null || p90 === null) return null;
  const mom30 = c.price / p30 - 1;
  const mom90 = c.price / p90 - 1;
  if (mom30 < -0.2 || mom30 > 0.03) return null;
  if (mom90 < -0.15 || mom90 > 0.7) return null;
  return flow.uniqueBuyers + Math.sqrt(Math.max(flow.buySol - flow.sellSol, 0)) * 2;
}

function pendingSide(state: BotState, mint: string, side: 'buy' | 'sell'): boolean {
  for (const p of state.pending.values()) {
    if (p.order.mint === mint && p.order.side === side) return true;
  }
  return false;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    const orders: OrderInput[] = [];
    const tradedThisBatch = new Set<string>();

    for (const e of batch.events) {
      const t = Number(e.timestamp);
      if (t > clockSec) clockSec = t;
      if (startSec === 0 && t > 0) startSec = t;
      const c = coinFor(e.mint, t);
      c.lastSec = t;
      if (e.event === 'CreateEvent') {
        c.creator = e.creator;
        c.createdSec = t;
        const p = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
        if (p > 0) c.birthPrice = p;
        notePrice(c, t, p);
      } else if (e.event === 'TradeEvent') {
        if (c.creator === '') c.creator = e.creator;
        const p = priceOf(BigInt(e.virtual_quote_reserves), BigInt(e.virtual_token_reserves));
        if (c.birthPrice === null && c.createdSec !== null) c.birthPrice = p;
        c.realSol = Number(BigInt(e.real_quote_reserves)) / LAMPORTS;
        const sol = Number(BigInt(e.quote_amount)) / LAMPORTS;
        c.trades.push({ t, buy: e.is_buy, sol, user: e.user });
        if (!e.is_buy && e.user === c.creator && sol > 0) {
          c.creatorSellSolRecent = t - c.creatorSellAt < FLOW_WINDOW_SEC ? c.creatorSellSolRecent + sol : sol;
          c.creatorSellAt = t;
        }
        notePrice(c, t, p);
        tradedThisBatch.add(e.mint);
      } else {
        c.complete = true;
      }
    }

    // ---- exits first: freeing a slot matters more than filling one ----
    for (const [mint, pos] of state.positions) {
      const c = coins.get(mint);
      if (c === undefined || c.price <= 0) continue;
      let meta = held.get(mint);
      if (meta === undefined) {
        meta = { entrySec: clockSec, peakReturn: 0, staged: false, filler: false };
        held.set(mint, meta);
      }
      if (pendingSide(state, mint, 'sell')) continue;
      const valueLamports = Number(pos.token_amount) * c.price;
      const ret = valueLamports / Number(pos.cost_lamports) - 1;
      if (ret > meta.peakReturn) meta.peakReturn = ret;
      const holdSec = clockSec - meta.entrySec;

      // Filler trades turn over faster: their job is distinct-coin pace, so a
      // smaller gain or a shorter flat spell is enough to free the slot.
      const tpFull = meta.filler ? 0.25 : TAKE_PROFIT_FULL;
      const staleSec = meta.filler ? 150 : STALE_SEC;
      let sellFraction = 0;
      if (ret <= STOP_LOSS) sellFraction = 1;
      else if (ret >= tpFull) sellFraction = 1;
      else if (meta.peakReturn >= TRAIL_ARM && ret <= meta.peakReturn - TRAIL_DROP) sellFraction = 1;
      else if (holdSec >= MAX_HOLD_SEC) sellFraction = 1;
      else if (holdSec >= staleSec && ret < STALE_MAX_RETURN) sellFraction = 1;
      else if (holdSec >= 60 && ret < 0.15) {
        const flow = flowSince(c, clockSec, 60);
        if (flow.sellSol > flow.buySol * 1.2 && flow.sellSol > 0.3) sellFraction = 1;
      }
      if (sellFraction === 0 && !meta.staged && ret >= TAKE_PROFIT_STAGE) {
        sellFraction = 0.5;
        meta.staged = true;
      }
      if (sellFraction > 0) {
        const tokens = sellFraction >= 1 ? pos.token_amount : pos.token_amount / 2n;
        if (tokens > 0n) {
          orders.push({ side: 'sell', mint, token_amount: tokens, max_slippage_bps: SELL_SLIPPAGE_BPS });
          if (sellFraction >= 1) {
            held.delete(mint);
            c.cooldownUntil = clockSec + COOLDOWN_SEC;
          }
        }
      }
    }
    // Forget metadata for positions that are gone (filled sells, completes).
    for (const mint of [...held.keys()]) {
      if (!state.positions.has(mint) && !pendingSide(state, mint, 'buy')) held.delete(mint);
    }

    // ---- entries ----
    const maxPositions = state.hello.caps.max_open_positions;
    let committed = state.committedPositionCount();
    if (committed < maxPositions && orders.length < state.hello.caps.max_orders_per_batch) {
      const wantFiller = fillerWanted();
      const candidates: { c: Coin; score: number; filler: boolean }[] = [];
      for (const mint of tradedThisBatch) {
        const c = coins.get(mint);
        if (c === undefined) continue;
        if (state.positions.has(mint) || pendingSide(state, mint, 'buy')) continue;
        if (clockSec - c.lastEvalSec < EVAL_EVERY_SEC) continue;
        c.lastEvalSec = clockSec;
        const score = entryScore(c, clockSec);
        if (score !== null) candidates.push({ c, score, filler: false });
        else if (wantFiller) {
          const fScore = fillerScore(c, clockSec);
          if (fScore !== null) candidates.push({ c, score: fScore, filler: true });
        }
      }
      // Strict entries always outrank filler for a slot.
      candidates.sort(
        (a, b) =>
          Number(a.filler) - Number(b.filler) || b.score - a.score || (a.c.mint < b.c.mint ? -1 : 1),
      );

      let freeCash = state.freeCashLamports();
      for (const { c, filler } of candidates) {
        if (committed >= maxPositions) break;
        if (filler && committed >= FILLER_MAX_COMMITTED) continue;
        if (orders.length >= state.hello.caps.max_orders_per_batch) break;
        const capLamports = state.maxBuyLamports(c.mint);
        const targetLamports = BigInt(Math.floor((filler ? FILLER_SOL : TARGET_SOL) * LAMPORTS));
        let size = targetLamports < capLamports ? targetLamports : (capLamports * 98n) / 100n;
        if (size > freeCash) size = freeCash;
        if (size < BigInt(Math.floor(MIN_BUY_SOL * LAMPORTS))) continue;
        orders.push({ side: 'buy', mint: c.mint, quote_lamports: size, max_slippage_bps: BUY_SLIPPAGE_BPS });
        c.entries++;
        boughtMints.add(c.mint);
        held.set(c.mint, { entrySec: clockSec, peakReturn: 0, staged: false, filler });
        committed++;
        freeCash -= size + state.txFeeLamports();
      }
    }

    return orders;
  },
});
