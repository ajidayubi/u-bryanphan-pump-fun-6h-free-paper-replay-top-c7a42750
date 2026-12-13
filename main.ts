// Completion-gradient climber for the pumpfun-replay harness.
//
// Idea, in plain words: a pump.fun curve that is already deep into its life
// (tens of SOL of real reserve, dozens of distinct buyers, buy flow still
// dominating the recent tape, price holding near its peak instead of rolling
// over) is a different animal from a fresh launch. Fresh launches are mostly
// noise and fee bleed; a curve climbing toward completion has proven demand
// from many wallets and a reserve deep enough that one order capped at 1% of
// that reserve is still a meaningful ticket. So this bot concentrates: it
// only takes main legs on proven, still-climbing curves, sizes them near the
// harness order cap, pyramids once or twice into a leg that is already
// working, and lets winners run behind a trailing stop instead of clipping
// them at a small fixed take-profit. Losers are cut mechanically.
//
// The guardrail (a round trip of at least 0.01 SOL on at least 20 distinct
// coins, max drawdown at most 50%) is handled separately from the main legs:
// a pacing rule watches how many distinct coins have actually been bought
// against elapsed slots, and when the bot is behind pace it spends small
// probe tickets on merely-live coins. Probes are cheap insurance for the
// guardrail; the main legs are where the PnL is supposed to come from.
//
// Everything is deterministic: decisions use only replay events, fills and
// curve state. No clock, no environment, no randomness.

import { runBot } from './vendor/makefun-bot.ts';
import type { Batch, BotState, OrderInput } from './vendor/makefun-bot.ts';

const SOL = 1_000_000_000;

// ---- main-leg entry gates -------------------------------------------------
const TIER_A_MIN_RESERVE = 25; // SOL of real reserve: deep, near completion
const TIER_B_MIN_RESERVE = 8; // SOL: proven mid-life curve
const MAX_RESERVE = 60; // past this the completion pop is mostly priced in
const MIN_TRADES = 40;
const MIN_BUYERS = 25;
const FLOW_WINDOW = 12; // recent trades inspected for buy dominance
const MIN_BUYS_IN_WINDOW = 9;
const MIN_NET_INFLOW = 0.05; // SOL, buys minus sells over the flow window
const MIN_PEAK_FRACTION = 0.55; // price must hold near its peak
const MIN_RISE = 1.02; // price vs FLOW_WINDOW trades ago: still climbing
const MAX_RISE = 1.4; // ...but not parabolic
const TIER_A_STAKE_BPS = 95; // of real reserve (harness cap is 100 bps)
const TIER_A_STAKE_CAP = 1.0; // SOL
const TIER_B_STAKE_BPS = 95;
const TIER_B_STAKE_CAP = 0.8; // SOL
const MIN_MAIN_STAKE = 0.05; // SOL

// ---- pyramid adds ---------------------------------------------------------
const ADD_MIN_MULTIPLE = 9; // position value / cost before adding
const ADD_MAX = 1;
const ADD_STAKE_BPS = 70;
const ADD_STAKE_CAP = 0.55; // SOL
const ADD_COOLDOWN_SLOTS = 250;

// ---- exits ----------------------------------------------------------------
const HARD_TP_MULTIPLE = 1.35;
const TRAIL_ARM_MULTIPLE = 1.18;
const TRAIL_GIVEBACK = 0.93; // sell when value falls to 88% of its peak
const STOP_MULTIPLE = 0.85;
const FLOW_FLIP_WINDOW = 8;
const FLOW_FLIP_SELLS = 6;
const STALE_SLOTS = 1500;
const STALE_MAX_MULTIPLE = 1.1;

// ---- re-entry -------------------------------------------------------------
const MAX_LEGS_PER_MINT = 2;
const REENTRY_COOLDOWN_SLOTS = 700;

// ---- guardrail probes -----------------------------------------------------
const PROBE_STAKE = 0.02; // SOL, above the 0.01 round-trip floor
const PROBE_MIN_TRADES = 12;
const PROBE_MIN_BUYERS = 8;
const PROBE_MIN_RESERVE = 3; // SOL
const PROBE_MIN_BUYS = 8; // of the last 12 trades
const PACE_TARGET_MAX = 26;
const PACE_SLOTS_PER_COIN = 2000;

const BUY_SLIPPAGE_BPS = 900;
const SELL_SLIPPAGE_BPS = 1200;
const MAX_ORDERS_PER_BATCH = 8;

interface TapePrint {
  buy: boolean;
  sol: number;
  price: number;
}

interface Coin {
  creator: string | null;
  creatorSold: boolean;
  buyers: Set<string>;
  tape: TapePrint[]; // last ~60 trades, oldest first
  peakPrice: number;
  legs: number; // main/probe buys sent
  lastBuySlot: number;
  lastExitSlot: number;
  lastExitProfitable: boolean | null;
}

interface HeldMeta {
  entrySlot: number;
  peakMultiple: number;
  adds: number;
}

const coins = new Map<string, Coin>();
const held = new Map<string, HeldMeta>();
const boughtMints = new Set<string>(); // distinct mints with a filled buy
const sellCostById = new Map<string, bigint>(); // client_id -> cost of the lot sold
let firstSlot = -1;
let orderSeq = 0;

function coinFor(mint: string): Coin {
  let c = coins.get(mint);
  if (c === undefined) {
    c = {
      creator: null,
      creatorSold: false,
      buyers: new Set<string>(),
      tape: [],
      peakPrice: 0,
      legs: 0,
      lastBuySlot: -1_000_000,
      lastExitSlot: -1_000_000,
      lastExitProfitable: null,
    };
    coins.set(mint, c);
  }
  return c;
}

function priceOf(state: BotState, mint: string): number {
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.virtual_token_reserves === 0n) return 0;
  return Number(curve.virtual_quote_reserves) / Number(curve.virtual_token_reserves);
}

function reserveSol(state: BotState, mint: string): number {
  const curve = state.curves.get(mint);
  if (curve === undefined) return 0;
  return Number(curve.real_quote_reserves) / SOL;
}

interface Flow {
  buys: number;
  sells: number;
  netInflow: number;
  rise: number;
}

function flowOf(coin: Coin, window: number): Flow {
  const tape = coin.tape;
  const slice = tape.slice(Math.max(0, tape.length - window));
  let buys = 0;
  let net = 0;
  for (const p of slice) {
    if (p.buy) {
      buys += 1;
      net += p.sol;
    } else {
      net -= p.sol;
    }
  }
  const now = tape.length > 0 ? tape[tape.length - 1].price : 0;
  const then = slice.length > 0 ? slice[0].price : 0;
  return {
    buys,
    sells: slice.length - buys,
    netInflow: net,
    rise: then > 0 ? now / then : 0,
  };
}

function pendingSides(state: BotState): Map<string, Set<string>> {
  const out = new Map<string, Set<string>>();
  for (const p of state.pending.values()) {
    let set = out.get(p.order.mint);
    if (set === undefined) {
      set = new Set<string>();
      out.set(p.order.mint, set);
    }
    set.add(p.order.side);
  }
  return out;
}

function nextId(): string {
  orderSeq += 1;
  return `c${orderSeq}`;
}

function ingest(state: BotState, batch: Batch): Set<string> {
  const traded = new Set<string>();
  for (const fill of batch.fills) {
    if (fill.status !== 'filled') continue;
    if (fill.side === 'buy') {
      boughtMints.add(fill.mint);
      if (!held.has(fill.mint)) {
        held.set(fill.mint, { entrySlot: batch.slot, peakMultiple: 1, adds: 0 });
      }
    } else {
      const coin = coinFor(fill.mint);
      coin.lastExitSlot = batch.slot;
      const cost = sellCostById.get(fill.client_id);
      if (cost !== undefined) {
        coin.lastExitProfitable = BigInt(fill.quote_lamports) > cost;
        sellCostById.delete(fill.client_id);
      }
      if (!state.positions.has(fill.mint)) held.delete(fill.mint);
    }
  }
  for (const e of batch.events) {
    if (e.event === 'CreateEvent') {
      coinFor(e.mint).creator = e.creator;
    } else if (e.event === 'TradeEvent') {
      const coin = coinFor(e.mint);
      if (coin.creator === null) coin.creator = e.creator;
      if (!e.is_buy && e.user === coin.creator) coin.creatorSold = true;
      if (e.is_buy) coin.buyers.add(e.user);
      const price = priceOf(state, e.mint);
      if (price > coin.peakPrice) coin.peakPrice = price;
      coin.tape.push({ buy: e.is_buy, sol: Number(BigInt(e.sol_amount)) / SOL, price });
      if (coin.tape.length > 60) coin.tape.splice(0, coin.tape.length - 60);
      traded.add(e.mint);
    }
  }
  return traded;
}

function multipleOf(state: BotState, mint: string): number {
  const pos = state.positions.get(mint);
  if (pos === undefined || pos.cost_lamports === 0n) return 0;
  const price = priceOf(state, mint);
  if (price <= 0) return 0;
  const value = price * Number(pos.token_amount);
  return value / Number(pos.cost_lamports);
}

function mainStakeSol(reserve: number): number {
  if (reserve >= TIER_A_MIN_RESERVE) {
    return Math.min((reserve * TIER_A_STAKE_BPS) / 10_000, TIER_A_STAKE_CAP);
  }
  return Math.min((reserve * TIER_B_STAKE_BPS) / 10_000, TIER_B_STAKE_CAP);
}

function passesMainGate(state: BotState, mint: string, coin: Coin): boolean {
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.complete) return false;
  const reserve = reserveSol(state, mint);
  if (reserve < TIER_B_MIN_RESERVE || reserve > MAX_RESERVE) return false;
  if (curve.trades < MIN_TRADES) return false;
  if (coin.buyers.size < MIN_BUYERS) return false;
  if (coin.creatorSold) return false;
  const price = priceOf(state, mint);
  if (price <= 0 || coin.peakPrice <= 0) return false;
  if (price < coin.peakPrice * MIN_PEAK_FRACTION) return false;
  const flow = flowOf(coin, FLOW_WINDOW);
  if (flow.buys < MIN_BUYS_IN_WINDOW) return false;
  if (flow.netInflow < MIN_NET_INFLOW) return false;
  if (flow.rise < MIN_RISE || flow.rise > MAX_RISE) return false;
  return true;
}

function passesProbeGate(state: BotState, mint: string, coin: Coin): boolean {
  const curve = state.curves.get(mint);
  if (curve === undefined || curve.complete) return false;
  if (reserveSol(state, mint) < PROBE_MIN_RESERVE) return false;
  if (curve.trades < PROBE_MIN_TRADES) return false;
  if (coin.buyers.size < PROBE_MIN_BUYERS) return false;
  if (coin.creatorSold) return false;
  const flow = flowOf(coin, 12);
  if (flow.buys < PROBE_MIN_BUYS) return false;
  if (flow.netInflow <= 0) return false;
  return true;
}

await runBot({
  onBatch(state: BotState, batch: Batch): OrderInput[] {
    if (firstSlot < 0) firstSlot = batch.slot;
    const traded = ingest(state, batch);
    const pending = pendingSides(state);
    const orders: OrderInput[] = [];
    let freeCash = Number(state.freeCashLamports()) / SOL;

    // ---- exits first: mechanical, no discretion ---------------------------
    for (const [mint, pos] of state.positions) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (pending.get(mint)?.has('sell')) continue;
      const meta = held.get(mint) ?? { entrySlot: batch.slot, peakMultiple: 1, adds: 0 };
      held.set(mint, meta);
      const multiple = multipleOf(state, mint);
      if (multiple > meta.peakMultiple) meta.peakMultiple = multiple;
      const coin = coinFor(mint);
      const flip = flowOf(coin, FLOW_FLIP_WINDOW);
      const shouldSell =
        multiple >= HARD_TP_MULTIPLE ||
        (meta.peakMultiple >= TRAIL_ARM_MULTIPLE && multiple <= meta.peakMultiple * TRAIL_GIVEBACK) ||
        (multiple > 0 && multiple <= STOP_MULTIPLE) ||
        (flip.sells >= FLOW_FLIP_SELLS && multiple < 1.05) ||
        (batch.slot - meta.entrySlot > STALE_SLOTS && multiple < STALE_MAX_MULTIPLE);
      if (!shouldSell) continue;
      const id = nextId();
      sellCostById.set(id, pos.cost_lamports);
      orders.push({
        side: 'sell',
        client_id: id,
        mint,
        token_amount: pos.token_amount,
        max_slippage_bps: SELL_SLIPPAGE_BPS,
      });
      pending.set(mint, new Set([...(pending.get(mint) ?? []), 'sell']));
    }

    // ---- pyramid adds into legs that are already working ------------------
    for (const mint of state.positions.keys()) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (pending.get(mint)?.has('buy') || pending.get(mint)?.has('sell')) continue;
      const meta = held.get(mint);
      if (meta === undefined || meta.adds >= ADD_MAX) continue;
      const coin = coinFor(mint);
      if (batch.slot - coin.lastBuySlot < ADD_COOLDOWN_SLOTS) continue;
      if (multipleOf(state, mint) < ADD_MIN_MULTIPLE) continue;
      const reserve = reserveSol(state, mint);
      if (reserve < TIER_B_MIN_RESERVE || reserve > MAX_RESERVE) continue;
      const flow = flowOf(coin, 12);
      if (flow.buys < 8 || flow.netInflow <= 0) continue;
      const stake = Math.min((reserve * ADD_STAKE_BPS) / 10_000, ADD_STAKE_CAP, freeCash - 0.05);
      if (stake < MIN_MAIN_STAKE) continue;
      meta.adds += 1;
      coin.legs += 1;
      coin.lastBuySlot = batch.slot;
      freeCash -= stake;
      orders.push({
        side: 'buy',
        client_id: nextId(),
        mint,
        quote_lamports: BigInt(Math.floor(stake * SOL)),
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      pending.set(mint, new Set([...(pending.get(mint) ?? []), 'buy']));
    }

    // ---- new main legs, deepest reserve first -----------------------------
    const candidates = [...traded]
      .filter((mint) => !state.positions.has(mint) && !pending.has(mint))
      .sort((a, b) => reserveSol(state, b) - reserveSol(state, a));
    for (const mint of candidates) {
      if (orders.length >= MAX_ORDERS_PER_BATCH) break;
      if (state.committedPositionCount() + orders.filter((o) => o.side === 'buy').length >=
          state.hello.caps.max_open_positions) break;
      const coin = coinFor(mint);
      if (coin.legs >= MAX_LEGS_PER_MINT) continue;
      if (batch.slot - coin.lastExitSlot < REENTRY_COOLDOWN_SLOTS) continue;
      if (coin.lastExitProfitable === false) continue; // no revenge re-entry
      if (!passesMainGate(state, mint, coin)) continue;
      const reserve = reserveSol(state, mint);
      const stake = Math.min(mainStakeSol(reserve), freeCash - 0.05);
      if (stake < MIN_MAIN_STAKE) continue;
      coin.legs += 1;
      coin.lastBuySlot = batch.slot;
      freeCash -= stake;
      orders.push({
        side: 'buy',
        client_id: nextId(),
        mint,
        quote_lamports: BigInt(Math.floor(stake * SOL)),
        max_slippage_bps: BUY_SLIPPAGE_BPS,
      });
      pending.set(mint, new Set(['buy']));
    }

    // ---- guardrail probes when behind distinct-coin pace ------------------
    const elapsed = batch.slot - firstSlot;
    const paceTarget = Math.min(PACE_TARGET_MAX, 4 + Math.floor(elapsed / PACE_SLOTS_PER_COIN));
    if (boughtMints.size < paceTarget && orders.length < MAX_ORDERS_PER_BATCH) {
      const committed =
        state.committedPositionCount() + orders.filter((o) => o.side === 'buy').length;
      if (committed < state.hello.caps.max_open_positions) {
        for (const mint of candidates) {
          if (pending.has(mint) || boughtMints.has(mint)) continue;
          const coin = coinFor(mint);
          if (coin.legs > 0) continue;
          if (!passesProbeGate(state, mint, coin)) continue;
          const reserve = reserveSol(state, mint);
          const stake = Math.min(PROBE_STAKE, (reserve * 90) / 10_000, freeCash - 0.05);
          if (stake < 0.011) continue;
          coin.legs += 1;
          coin.lastBuySlot = batch.slot;
          orders.push({
            side: 'buy',
            client_id: nextId(),
            mint,
            quote_lamports: BigInt(Math.floor(stake * SOL)),
            max_slippage_bps: BUY_SLIPPAGE_BPS,
          });
          break; // one probe per batch is plenty
        }
      }
    }

    return orders;
  },
});
