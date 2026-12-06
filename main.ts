// A two-phase (Kociemba) Rubik's Cube solver, written from scratch for make.fun's
// "Build the best Rubik's Cube solver, 6 December 2026" bounty (rubiks-cube-solver-01).
//
// How it works, in outline:
//  - The 54-letter facelet string of each cube is parsed into a cubie cube: corner
//    permutation/orientation (8) and edge permutation/orientation (12), in Kociemba's
//    ordering (corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB
//    FR FL BL BR). A state times a move multiplies on the right.
//  - Phase 1 drives the twist (2187), flip (2048) and slice-position (495) coordinates
//    to zero by iterative deepening, i.e. into the subgroup <U, D, R2, F2, L2, B2>.
//    Every phase-1 solution is completed by an IDA* phase-2 search inside that subgroup
//    on the corner arrangement (20160), edge arrangement (20160), slice permutation (24)
//    and corner parity (2) coordinates, keeping the shortest total solution found.
//  - Every move table and BFS pruning table is generated at start-up from the cubie move
//    definitions below; the entry ships no lookup data, so it stays small.
//  - The cube is attacked from six views -- itself, its inverse, and whole-cube rotations
//    that bring the F axis and the R axis onto the U/D axis, each with and without
//    inversion (rotations are computed at run time from the 3D geometry of the facelet
//    net) -- and the shortest solution across views wins.
//  - All search budgets are node counts, never the clock, so two runs on the same input
//    write byte-identical output files. The program never reads the clock.
//
// The six quarter turns below are the competition's own move definitions (kit
// generator/subject/cube.mjs, BASIC): for each face, which cubie lands in each slot and
// how orientations change. They were validated exhaustively against that file during
// development (every move applied to random cubes agrees, facelet for facelet).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie moves
// Corner slots: 0 URF, 1 UFL, 2 ULB, 3 UBR, 4 DFR, 5 DLF, 6 DBL, 7 DRB.
// Edge slots:   0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF, 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
// Faces in order U, R, F, D, L, B. Q_CP[f][to] = the slot the cubie now at `to` came from.
const Q_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U: UBR URF UFL ULB | rest
  [4, 1, 2, 0, 7, 5, 6, 3], // R: DFR UFL ULB URF | DRB UBR
  [1, 5, 2, 3, 0, 4, 6, 7], // F: UFL DLF ULB UBR | URF DFR
  [0, 1, 2, 3, 5, 6, 7, 4], // D: URF UFL ULB UBR | DLF DBL DRB DFR
  [0, 2, 6, 3, 4, 1, 5, 7], // L: URF ULB DBL UBR | DFR UFL DLF DRB
  [0, 1, 3, 7, 4, 5, 2, 6], // B: URF UFL UBR DRB | DFR DLF ULB DBL
];
const Q_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const Q_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U: UB UR UF UL
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R: FR UF UL UB | BR DF DL DB | DR FL BL UR
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F: UR FL UL UB | DR FR DL DB | UF DF
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D: UR UF UL UB | DF DL DB DR
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L: UR UF BL UB | DR DF FL DB | FR UL DL BR
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B: UR UF UL BR | DR DF DL BL | FR FL UB DB
];
const Q_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

const FACE_NAME = 'URFDLB';
const moveName = (m) => FACE_NAME[(m / 3) | 0] + ['', '2', "'"][m % 3];
/** Inverse of move m: reverse direction; a half turn is its own inverse. */
const invertMove = (m) => ((m / 3) | 0) * 3 + (m % 3 === 1 ? 1 : m % 3 === 0 ? 2 : 0);

/** A mutable cubie state held as four plain arrays. */
function newState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function copyState(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}

/** Multiply state `s` on the right by face `f`'s quarter turn, in place. */
function applyQuarter(s, f) {
  const { cp, co, ep, eo } = s;
  const mcp = Q_CP[f], mco = Q_CO[f], mep = Q_EP[f], meo = Q_EO[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const from = mcp[i];
    ncp[i] = cp[from];
    nco[i] = (co[from] + mco[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const from = mep[i];
    nep[i] = ep[from];
    neo[i] = (eo[from] + meo[i]) % 2;
  }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
  return s;
}

/** Apply move number m (face * 3 + power; power 0, 1, 2 = 1, 2, 3 quarter turns). */
function applyMove(s, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyQuarter(s, f);
  return s;
}

// ---------------------------------------------------------------- facelet parsing
// Facelet indices of each corner's three stickers, U/D sticker first; of each edge's two.
// (Kociemba's facelet order: faces U, R, F, D, L, B, nine facelets each, row by row.)
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** Parse a 54-char facelet string into a cubie state; null when it names no cube. */
function parseFacelets(str) {
  const s = typeof str === 'string' ? str.trim() : '';
  if (s.length !== 54 || !/^[URFDLB]{54}$/.test(s)) return null;
  const st = newState();
  const seenC = new Set();
  const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELETS[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const want = s[fl[ori]] + s[fl[(ori + 1) % 3]] + s[fl[(ori + 2) % 3]];
    const j = CORNER_COLORS.indexOf(want);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    st.cp[i] = j;
    st.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELETS[i];
    let j = EDGE_COLORS.indexOf(s[fl[0]] + s[fl[1]]);
    let ori = 0;
    if (j < 0) {
      j = EDGE_COLORS.indexOf(s[fl[1]] + s[fl[0]]);
      ori = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    st.ep[i] = j;
    st.eo[i] = ori;
  }
  return st;
}

// ---------------------------------------------------------------- coordinates
const Cnk = (n, k) => {
  if (k < 0 || n < k) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) { r *= n - i; r /= i + 1; }
  return r;
};
const FACT = [1, 1, 2, 6, 24, 120, 720];

function twistGet(co) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; }
function twistSet(co, v) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; v = (v / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
}
function flipGet(eo) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; }
function flipSet(eo, v) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; v = (v / 2) | 0; sum += eo[i]; }
  eo[11] = (2 - (sum % 2)) % 2;
}

/**
 * Rank of a set of slot positions in the combinatorial number system: positions
 * q0 < q1 < ... get sum_k C(q_k, k+1).
 */
function combRank(positions) {
  let a = 0;
  for (let k = 0; k < positions.length; k++) a += Cnk(positions[k], k + 1);
  return a;
}
function combUnrank(rank, count) {
  const out = [];
  let r = rank;
  for (let k = count; k >= 1; k--) {
    let q = k - 1;
    while (Cnk(q + 1, k) <= r) q++;
    out.push(q);
    r -= Cnk(q, k);
  }
  return out.reverse();
}
/**
 * Combination rank counted from the TOP of the slot range, so the arrangement that parks
 * the marked cubies in the highest slots -- their home in the solved cube -- has rank 0.
 * (Ranking from the bottom instead makes the solved state rank 494/209, and every pruning
 * table built on it is silently wrong.)
 */
function combRankTop(positions, slots) {
  const k = positions.length;
  const r = [];
  for (let j = 0; j < k; j++) r.push(slots - 1 - positions[k - 1 - j]);
  return combRank(r);
}
function combUnrankTop(rank, count, slots) {
  const r = combUnrank(rank, count);
  const out = [];
  for (let j = 0; j < count; j++) out.push(slots - 1 - r[count - 1 - j]);
  return out;
}
/** Lehmer rank of a permutation sequence (a permutation of 0..n-1). */
function permRank(seq) {
  let b = 0;
  const n = seq.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (seq[j] < seq[i]) c++;
    b += c * FACT[n - 1 - i];
  }
  return b;
}
function permUnrank(rank, values) {
  const pool = values.slice();
  const out = [];
  let r = rank;
  for (let n = pool.length; n >= 1; n--) {
    const f = FACT[n - 1];
    const idx = (r / f) | 0;
    r -= idx * f;
    out.push(pool.splice(idx, 1)[0]);
  }
  return out;
}

/** Slice-position coordinate (495): which 4 of the 12 edge slots hold slice cubies 8..11. */
function sliceGet(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return combRankTop(pos, 12);
}
function sliceSet(ep, coord) {
  const pos = combUnrankTop(coord, 4, 12);
  const inSlice = new Array(12).fill(false);
  for (const p of pos) inSlice[p] = true;
  let a = 0, b = 0;
  for (let i = 0; i < 12; i++) ep[i] = inSlice[i] ? 8 + a++ : b++;
}
/** Slice permutation coordinate (24): order of the slice cubies within slots 8..11. */
function slicePermGet(ep) { return permRank([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }
function slicePermSet(ep, coord) {
  const seq = permUnrank(coord, [0, 1, 2, 3]);
  for (let i = 0; i < 4; i++) ep[8 + i] = 8 + seq[i];
}
/**
 * Arrangement coordinate (20160) of cubies 0..5 among the 8 U/D slots: the two slots taken
 * by cubies 6 and 7 give the combination part, the reading order of cubies 0..5 the
 * permutation part. Used for corners 0..5 (URFtoDLF) and for edges 0..5 (URtoDF).
 */
function arrangeGet(p) {
  const rest = [];
  const seq = [];
  for (let i = 0; i < 8; i++) {
    if (p[i] >= 6) rest.push(i);
    else seq.push(p[i]);
  }
  return combRankTop(rest, 8) * 720 + permRank(seq);
}
function arrangeSet(p, coord, fillRest) {
  const a = (coord / 720) | 0;
  const b = coord % 720;
  const rest = combUnrankTop(a, 2, 8);
  const seq = permUnrank(b, [0, 1, 2, 3, 4, 5]);
  let s = 0;
  for (let i = 0; i < 8; i++) p[i] = i === rest[0] ? 6 : i === rest[1] ? 7 : seq[s++];
  fillRest(p);
}
function parityGet(cp) {
  let s = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[j] < cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- tables
const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_ARRANGE = 20160, N_SLICE_PERM = 24;
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
/** A quarter turn flips corner parity; a half turn does not. */
const PARITY_XOR = Array.from({ length: 18 }, (_, m) => (m % 3 === 1 ? 0 : 1));

/** Moves allowed after a move of face `last` (6 = none): no face twice running, and
 *  opposite faces only in the order U D, R L, F B (so no U D U, no D U D, ...). */
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const a = [], b = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) {
      a.push(m);
      if (IN_MOVES2[m]) b.push(m);
    }
  }
  NEXT1.push(Int8Array.from(a));
  NEXT2.push(Int8Array.from(b));
}

const T = {};
let tablesReady = false;

function buildMoveTable(size, setFn, getFn) {
  const table = new Uint16Array(size * 18);
  const st = newState();
  const work = newState();
  for (let i = 0; i < size; i++) {
    setFn(st, i);
    for (let m = 0; m < 18; m++) {
      work.cp = st.cp.slice(); work.co = st.co.slice(); work.ep = st.ep.slice(); work.eo = st.eo.slice();
      applyMove(work, m);
      table[i * 18 + m] = getFn(work);
    }
  }
  return table;
}

/** Breadth-first pruning table: table[0] = 0, every other entry its distance to 0. */
function buildPruning(size, moves, step) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = table[cur] + 1;
    for (let k = 0; k < moves.length; k++) {
      const nxt = step(cur, moves[k]);
      if (table[nxt] === 255) { table[nxt] = d; queue[tail++] = nxt; }
    }
  }
  return table;
}

const IDENTITY8 = [0, 1, 2, 3, 4, 5, 6, 7];
const IDENTITY12 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

function initTables() {
  if (tablesReady) return;
  T.twist = buildMoveTable(N_TWIST,
    (st, v) => { st.cp = IDENTITY8.slice(); st.ep = IDENTITY12.slice(); st.eo.fill(0); twistSet(st.co, v); },
    (st) => twistGet(st.co));
  T.flip = buildMoveTable(N_FLIP,
    (st, v) => { st.cp = IDENTITY8.slice(); st.co.fill(0); st.ep = IDENTITY12.slice(); flipSet(st.eo, v); },
    (st) => flipGet(st.eo));
  T.slice = buildMoveTable(N_SLICE,
    (st, v) => { st.cp = IDENTITY8.slice(); st.co.fill(0); st.eo.fill(0); sliceSet(st.ep, v); },
    (st) => sliceGet(st.ep));
  T.slicePerm = buildMoveTable(N_SLICE_PERM,
    (st, v) => { st.cp = IDENTITY8.slice(); st.co.fill(0); st.eo.fill(0); st.ep = IDENTITY12.slice(); slicePermSet(st.ep, v); },
    (st) => slicePermGet(st.ep));
  T.cornerArrange = buildMoveTable(N_ARRANGE,
    (st, v) => { st.co.fill(0); st.ep = IDENTITY12.slice(); st.eo.fill(0); arrangeSet(st.cp, v, () => {}); },
    (st) => arrangeGet(st.cp));
  T.edgeArrange = buildMoveTable(N_ARRANGE,
    (st, v) => { st.cp = IDENTITY8.slice(); st.co.fill(0); st.eo.fill(0); arrangeSet(st.ep, v, (p) => { p[8] = 8; p[9] = 9; p[10] = 10; p[11] = 11; }); },
    (st) => arrangeGet(st.ep));

  const ALL = Array.from({ length: 18 }, (_, m) => m);
  T.pruneTwistSlice = buildPruning(N_TWIST * N_SLICE, ALL, (i, m) => {
    const twist = (i / N_SLICE) | 0, slice = i % N_SLICE;
    return T.twist[twist * 18 + m] * N_SLICE + T.slice[slice * 18 + m];
  });
  T.pruneFlipSlice = buildPruning(N_FLIP * N_SLICE, ALL, (i, m) => {
    const flip = (i / N_SLICE) | 0, slice = i % N_SLICE;
    return T.flip[flip * 18 + m] * N_SLICE + T.slice[slice * 18 + m];
  });
  const step2 = (arrTable) => (i, m) => {
    const par = i % 2;
    const sp = ((i / 2) | 0) % N_SLICE_PERM;
    const arr = (i / (2 * N_SLICE_PERM)) | 0;
    return (arrTable[arr * 18 + m] * N_SLICE_PERM + T.slicePerm[sp * 18 + m]) * 2 + (par ^ PARITY_XOR[m]);
  };
  T.pruneCorners2 = buildPruning(N_ARRANGE * N_SLICE_PERM * 2, MOVES2, step2(T.cornerArrange));
  T.pruneEdges2 = buildPruning(N_ARRANGE * N_SLICE_PERM * 2, MOVES2, step2(T.edgeArrange));
  tablesReady = true;
}

// ---------------------------------------------------------------- the two-phase search
const path = new Int8Array(64);
let spent = 0;
let budget = 0;
let stopped = false;
let best = null;
let bestLen = 99;
let rootState = null;

/** Lower bound on the moves still needed in phase 1. */
function dist1(flip, twist, slice) {
  const a = T.pruneFlipSlice[flip * N_SLICE + slice];
  const b = T.pruneTwistSlice[twist * N_SLICE + slice];
  return a > b ? a : b;
}
/** Lower bound on the moves still needed in phase 2. */
function dist2(corners, edges, sp, par) {
  const a = T.pruneCorners2[(corners * N_SLICE_PERM + sp) * 2 + par];
  const b = T.pruneEdges2[(edges * N_SLICE_PERM + sp) * 2 + par];
  return a > b ? a : b;
}

function phase2(depth, togo, corners, edges, sp, par, last) {
  if (++spent > budget) { stopped = true; return false; }
  if (togo === 0) return dist2(corners, edges, sp, par) === 0;
  if (dist2(corners, edges, sp, par) > togo) return false;
  const next = NEXT2[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    path[depth] = m;
    if (phase2(depth + 1, togo - 1,
      T.cornerArrange[corners * 18 + m], T.edgeArrange[edges * 18 + m],
      T.slicePerm[sp * 18 + m], par ^ PARITY_XOR[m], (m / 3) | 0)) return true;
    if (stopped) return false;
  }
  return false;
}

function startPhase2(d1) {
  // Replay the phase-1 prefix on the root cube to get the phase-2 coordinates.
  const st = copyState(rootState);
  for (let i = 0; i < d1; i++) applyMove(st, path[i]);
  const corners = arrangeGet(st.cp);
  const edges = arrangeGet(st.ep);
  const sp = slicePermGet(st.ep);
  const par = parityGet(st.cp);
  const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
  const lb = dist2(corners, edges, sp, par);
  for (let d2 = lb; d1 + d2 < bestLen; d2++) {
    if (phase2(d1, d2, corners, edges, sp, par, last)) {
      best = Array.from(path.subarray(0, d1 + d2));
      bestLen = d1 + d2;
      return;
    }
    if (stopped) return;
  }
}

function phase1(depth, togo, flip, twist, slice, last) {
  if (++spent > budget) { stopped = true; return; }
  if (togo === 0) {
    if (flip === 0 && twist === 0 && slice === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
    return;
  }
  if (dist1(flip, twist, slice) > togo) return;
  const next = NEXT1[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    path[depth] = m;
    phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], T.slice[slice * 18 + m], (m / 3) | 0);
    if (stopped) return;
  }
}

/** Two-phase search on one cubie state: the shortest solution found within maxLen and the node budget. */
function twoPhase(state, maxLen, nodeBudget) {
  rootState = state;
  spent = 0;
  budget = nodeBudget;
  stopped = false;
  best = null;
  bestLen = maxLen + 1;
  const flip0 = flipGet(state.eo), twist0 = twistGet(state.co), slice0 = sliceGet(state.ep);
  for (let d1 = 0; d1 < bestLen && !stopped; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return best;
}

// ---------------------------------------------------------------- whole-cube views
// 3D geometry of the facelet net. For face f, row r, col c (index 9f + 3r + c) the sticker's
// centre position p and outward normal n, in a frame with x = R, y = U, z = F:
//   U: rows run B->F, cols L->R; R: rows U->D, cols F->B; F: rows U->D, cols L->R;
//   D: rows F->B, cols L->R; L: rows U->D, cols B->F; B: rows U->D, cols R->L.
// (Checked against the kit's corner/edge facelet tables: every corner's three stickers
// share one position, e.g. U9/R1/F3 all sit at (1,1,1).)
function faceletGeometry(f, r, c) {
  switch (f) {
    case 0: return { p: [c - 1, 1, r - 1], n: [0, 1, 0] };
    case 1: return { p: [1, 1 - r, 1 - c], n: [1, 0, 0] };
    case 2: return { p: [c - 1, 1 - r, 1], n: [0, 0, 1] };
    case 3: return { p: [c - 1, -1, 1 - r], n: [0, -1, 0] };
    case 4: return { p: [-1, 1 - r, c - 1], n: [-1, 0, 0] };
    default: return { p: [1 - c, 1 - r, -1], n: [0, 0, -1] };
  }
}
const FACE_NORMALS = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const GEO = [];
{
  const byKey = new Map();
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const g = faceletGeometry(f, r, c);
        const idx = 9 * f + 3 * r + c;
        GEO.push(g);
        byKey.set(g.p.join(',') + '|' + g.n.join(','), idx);
      }
    }
  }
  GEO.byKey = byKey;
}
const applyMat = (M, v) => [
  M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2],
  M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2],
  M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2],
];
/** Rotation about axis `axis` ('x' | 'y' | 'z') by k quarter turns (right-hand rule). */
function rotMat(axis, k) {
  const q = ((k % 4) + 4) % 4;
  if (axis === 'x') {
    return [
      [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
      [[1, 0, 0], [0, 0, -1], [0, 1, 0]],
      [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
      [[1, 0, 0], [0, 0, 1], [0, -1, 0]],
    ][q];
  }
  if (axis === 'y') {
    return [
      [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
      [[0, 0, 1], [0, 1, 0], [-1, 0, 0]],
      [[-1, 0, 0], [0, 1, 0], [0, 0, -1]],
      [[0, 0, -1], [0, 1, 0], [1, 0, 0]],
    ][q];
  }
  return [
    [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    [[0, -1, 0], [1, 0, 0], [0, 0, 1]],
    [[-1, 0, 0], [0, -1, 0], [0, 0, 1]],
    [[0, 1, 0], [-1, 0, 0], [0, 0, 1]],
  ][q];
}

/**
 * A whole-cube rotation view: { perm, relabel, faceMap }.
 * perm[j] = the index in the original string of the sticker now sitting at position j;
 * relabel[f] = the face whose colour letter f now denotes (centres must read U,R,F,D,L,B);
 * faceMap[g] = the original face a turn of face g in the rotated frame corresponds to.
 */
function rotationView(M) {
  const perm = new Array(54);
  for (let j = 0; j < 54; j++) {
    const g = GEO[j];
    const p2 = applyMat(M, g.p), n2 = applyMat(M, g.n);
    perm[GEO.byKey.get(p2.join(',') + '|' + n2.join(','))] = j;
  }
  const relabel = new Array(6);
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) {
    const moved = applyMat(M, FACE_NORMALS[f]);
    const g = FACE_NORMALS.findIndex((n) => n[0] === moved[0] && n[1] === moved[1] && n[2] === moved[2]);
    relabel[f] = g; // the colour of old face f now sits on face g
    faceMap[g] = f; // a turn of face g (rotated frame) is a turn of face f (original frame)
  }
  return { perm, relabel, faceMap };
}

/** The facelet string of the cube after whole-cube rotation `view`, relabelled to standard form. */
function rotateFacelets(s, view) {
  let out = '';
  for (let j = 0; j < 54; j++) {
    const ch = s[view.perm[j]]; // colour letter of the sticker now sitting at position j
    out += FACE_NAME[view.relabel[FACE_NAME.indexOf(ch)]];
  }
  return out;
}

/** The inverse cubie state: cp/co/ep/eo of the cube that undoes `st`. */
function invertState(st) {
  const out = newState();
  for (let i = 0; i < 8; i++) {
    out.cp[st.cp[i]] = i;
    out.co[st.cp[i]] = (3 - st.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    out.ep[st.ep[i]] = i;
    out.eo[st.ep[i]] = st.eo[i];
  }
  return out;
}
function invertSequence(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) out[i] = invertMove(moves[moves.length - 1 - i]);
  return out;
}

// ---------------------------------------------------------------- top level
/** Search settings. Node budgets only -- never the clock -- so runs are deterministic. */
const PER_VIEW_NODES = 12000000;
const MAX_LEN = 22;
/** Stop searching a cube once the solution is this short: 14 moves already earns full
 *  points against any par in this competition (par is 14 to 16). */
const MIN_LEN = 14;
/** Rotations putting U, F and R on top (the three axes, one polarity each). */
const AXIS_MATS = [rotMat('x', 0), rotMat('x', 3), rotMat('z', 1)];

/**
 * Solve one facelet string. Views: for each axis rotation, the rotated cube and its
 * inverse; the shortest solution found wins. Returns an array of move numbers, or null
 * if none was found within budget.
 */
function solveCube(facelets) {
  initTables();
  const clean = typeof facelets === 'string' ? facelets.trim() : '';
  const base = parseFacelets(clean);
  if (base === null) return null;
  let answer = null;
  let answerLen = MAX_LEN + 1;
  for (const M of AXIS_MATS) {
    const view = rotationView(M);
    const rotated = rotateFacelets(clean, view);
    const rotatedState = parseFacelets(rotated);
    const variants = [
      { state: rotatedState, back: (s) => s.map((m) => view.faceMap[(m / 3) | 0] * 3 + (m % 3)) },
      { state: invertState(rotatedState), back: (s) => invertSequence(s).map((m) => view.faceMap[(m / 3) | 0] * 3 + (m % 3)) },
    ];
    for (const v of variants) {
      if (answerLen <= MIN_LEN) break;
      const found = twoPhase(v.state, answerLen - 1, PER_VIEW_NODES);
      if (found !== null && found.length < answerLen) {
        answer = v.back(found);
        answerLen = found.length;
      }
    }
    if (answerLen <= MIN_LEN) break;
  }
  return answer;
}

// ---------------------------------------------------------------- entry point
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cube = readFileSync(join(I, id, 'cube.txt'), 'utf8');
  const moves = solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
