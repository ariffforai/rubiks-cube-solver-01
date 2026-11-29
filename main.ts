// Two-phase Rubik's Cube solver (Kociemba), written from scratch. v5.
// Phase 1 orients all corners/edges and puts the middle-slice edges in
// place; phase 2 solves inside <U,D,R2,L2,F2,B2>. Pruning tables are
// generated at runtime by BFS, so the repo ships no tables. The search
// is budgeted by WORK (node counts), never by the clock, so two runs
// write byte-identical answers.
// v5 changes over v4 (practice 775,553 -> 816,714): (1) the phase-1 child
// bounds are checked in the parent loop before recursing, so pruned
// children never pay a function call and are not counted in `nodes` --
// the budget now counts unpruned nodes only, which lets the cap cover
// far more of the tree (this alone regains i009's 19, lost in v4 when RX
// burned the budget before UD could run). (2) The depth-13 pass now runs
// for cubes at 19+ after depth-12 (was 20+), in first-to-best order --
// the variant that first reached the best depth-12 length first, then
// RX, then the rest -- which finds i006's and i007's 16s (UDinv/RZinv
// depth-13) while keeping i004's 15 (RX depth-13 after RZ). (3) The
// depth-13 pass stops as soon as a variant improves nothing: a later
// variant almost never wins after a full tree found nothing, and each
// extra depth-13 tree costs ~6-12M nodes (this is what keeps the run
// inside the 60s wall; without it the wall is ~76s). The symmetry
// leap (16-Sym class tables) was measured and DROPPED: canonical
// classes cut the depth-12 tree only 1.52x (10.3M nodes -> 6.8M
// classes on i006) because the visited set is sparse, far from 16x,
// and the per-node canonicalisation would cost more than it saves.
// Remaining gaps are i008 (19 vs 17) and i009 (19 vs 17), which need
// depth-14/15 -- unaffordable without symmetry or a compiled rewrite.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------- cube notation: 54 facelets, faces U,R,F,D,L,B ----------
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CC = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EC = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
const MN = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
// The six clockwise quarter turns as cubie transforms.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// Move m = face*3 + power (0 quarter, 1 half, 2 counter-quarter).
function comp(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const MV = [];
for (let f = 0; f < 6; f++) {
  MV[f * 3] = BASIC[f];
  MV[f * 3 + 1] = comp(BASIC[f], BASIC[f]);
  MV[f * 3 + 2] = comp(MV[f * 3 + 1], BASIC[f]);
}
const _nc = new Array(8), _no = new Array(8), _ne = new Array(12), _nf = new Array(12);
function applyM(cp, co, ep, eo, m) {
  const M = MV[m];
  for (let i = 0; i < 8; i++) { _nc[i] = cp[M.cp[i]]; _no[i] = (co[M.cp[i]] + M.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { _ne[i] = ep[M.ep[i]]; _nf[i] = (eo[M.ep[i]] + M.eo[i]) % 2; }
  for (let i = 0; i < 8; i++) { cp[i] = _nc[i]; co[i] = _no[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = _ne[i]; eo[i] = _nf[i]; }
}

// ---------- facelets -> cubie ----------
function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    const f = CF[i], a = s[f[0]], b = s[f[1]], c = s[f[2]];
    let cub = -1;
    for (let k = 0; k < 8; k++) {
      const col = CC[k];
      if ((col[0] === a || col[0] === b || col[0] === c) && (col[1] === a || col[1] === b || col[1] === c) && (col[2] === a || col[2] === b || col[2] === c)) { cub = k; break; }
    }
    cp[i] = cub;
    co[i] = (3 - CC[cub].indexOf(a)) % 3;
  }
  for (let i = 0; i < 12; i++) {
    const f = EF[i], a = s[f[0]], b = s[f[1]];
    let ed = -1;
    for (let k = 0; k < 12; k++) {
      const col = EC[k];
      if ((col[0] === a && col[1] === b) || (col[0] === b && col[1] === a)) { ed = k; break; }
    }
    ep[i] = ed;
    eo[i] = EC[ed][0] === a ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// ---------- coordinates ----------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const P3 = [1, 3, 9, 27, 81, 243, 729];
const P2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];
const C12 = [];
for (let n = 0; n <= 12; n++) { C12[n] = []; for (let k = 0; k <= 4; k++) C12[n][k] = k > n ? 0 : k === 0 ? 1 : C12[n - 1][k - 1] + (C12[n - 1][k] || 0); }
function permIdx(p, n) {
  let x = 0;
  for (let i = 0; i < n; i++) { let c = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++; x += c * FACT[n - 1 - i]; }
  return x;
}
function idxPerm(x, n, out) {
  const rem = [];
  for (let i = 0; i < n; i++) rem.push(i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i], q = (x / f) | 0; x %= f; out[i] = rem.splice(q, 1)[0]; }
  return out;
}
const twistOf = (co) => { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * P3[6 - i]; return t; };
const flipOf = (eo) => { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] * P2[10 - i]; return f; };
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return C12[pos[0]][1] + C12[pos[1]][2] + C12[pos[2]][3] + C12[pos[3]][4];
}
function decodeSlice(s, ep) {
  let d = 11; while (C12[d][4] > s) d--; s -= C12[d][4];
  let c = 10; while (C12[c][3] > s) c--; s -= C12[c][3];
  let b = 9; while (C12[b][2] > s) b--; s -= C12[b][2];
  let a = 8; while (C12[a][1] > s) a--; s -= C12[a][1];
  const pos = [a, b, c, d];
  let si = 0, oi = 0;
  for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? 8 + si++ : oi++;
}

// ---------- coordinate move tables (built at runtime) ----------
const TM = new Int16Array(2187 * 18), FM = new Int16Array(2048 * 18), SM = new Int16Array(495 * 18);
const CPM = new Int32Array(40320 * 18), EPM = new Int32Array(40320 * 18), MPM = new Int16Array(24 * 18);
function buildMoveTables() {
  const cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  const ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  const ident = () => {
    for (let i = 0; i < 8; i++) { cp[i] = i; co[i] = 0; }
    for (let i = 0; i < 12; i++) { ep[i] = i; eo[i] = 0; }
  };
  const p8 = new Array(8), p4 = new Array(4);
  for (let t = 0; t < 2187; t++) {
    let x = t;
    const dc = [0, 0, 0, 0, 0, 0, 0, 0];
    for (let i = 6; i >= 0; i--) { dc[i] = x % 3; x = (x / 3) | 0; }
    let sum = 0; for (let i = 0; i < 7; i++) sum += dc[i];
    dc[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      ident(); for (let i = 0; i < 8; i++) co[i] = dc[i];
      applyM(cp, co, ep, eo, m);
      TM[t * 18 + m] = twistOf(co);
    }
  }
  for (let f = 0; f < 2048; f++) {
    for (let m = 0; m < 18; m++) {
      ident();
      for (let i = 0; i < 11; i++) eo[i] = (f >> (10 - i)) & 1;
      let s2 = 0; for (let i = 0; i < 11; i++) s2 += eo[i];
      eo[11] = s2 % 2;
      applyM(cp, co, ep, eo, m);
      FM[f * 18 + m] = flipOf(eo);
    }
  }
  for (let s = 0; s < 495; s++) {
    for (let m = 0; m < 18; m++) {
      ident(); decodeSlice(s, ep);
      applyM(cp, co, ep, eo, m);
      SM[s * 18 + m] = sliceOf(ep);
    }
  }
  for (let c = 0; c < 40320; c++) {
    idxPerm(c, 8, p8);
    for (let m = 0; m < 18; m++) {
      ident(); for (let i = 0; i < 8; i++) cp[i] = p8[i];
      applyM(cp, co, ep, eo, m);
      CPM[c * 18 + m] = permIdx(cp, 8);
    }
  }
  for (let e = 0; e < 40320; e++) {
    idxPerm(e, 8, p8);
    for (let m = 0; m < 18; m++) {
      ident(); for (let i = 0; i < 8; i++) ep[i] = p8[i];
      applyM(cp, co, ep, eo, m);
      EPM[e * 18 + m] = permIdx(ep.slice(0, 8), 8);
    }
  }
  for (let q = 0; q < 24; q++) {
    idxPerm(q, 4, p4);
    for (let m = 0; m < 18; m++) {
      ident(); for (let i = 0; i < 4; i++) ep[8 + i] = 8 + p4[i];
      applyM(cp, co, ep, eo, m);
      MPM[q * 18 + m] = permIdx(ep.slice(8, 12).map((v) => v - 8), 4);
    }
  }
}

// ---------- pruning tables (BFS at runtime) ----------
const M18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const P2M = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U,D,R2,L2,F2,B2
// Pair BFS: state = a*n2 + b, moves via tables T1 (a) and T2 (b). Decodes the
// state once (one division) instead of once per transition.
function bfsPair(T1, n1, T2, n2, moves, start) {
  const d = new Uint8Array(n1 * n2);
  d.fill(255);
  const q = new Int32Array(n1 * n2);
  d[start] = 0;
  let h = 0, t = 0;
  q[t++] = start;
  while (h < t) {
    const s = q[h++], nd = d[s] + 1;
    const a = (s / n2) | 0, b = s % n2, a18 = a * 18, b18 = b * 18;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k], ns = T1[a18 + m] * n2 + T2[b18 + m];
      if (d[ns] === 255) { d[ns] = nd; q[t++] = ns; }
    }
  }
  return d;
}
// The solved cube has slice coordinate 494 (slice edges at positions
// 8..11), so phase-1 pruning BFS starts there, not at 0.
const SL_SOLVED = 494;
let STP, SFP, TWF, CPMEP, EPMEP;
function buildPruning() {
  STP = bfsPair(SM, 495, TM, 2187, M18, SL_SOLVED * 2187);
  SFP = bfsPair(SM, 495, FM, 2048, M18, SL_SOLVED * 2048);
  // Joint twist x flip table (ignores slice): a third phase-1 lower bound.
  TWF = bfsPair(TM, 2187, FM, 2048, M18, 0);
  CPMEP = bfsPair(CPM, 40320, MPM, 24, P2M, 0);
  EPMEP = bfsPair(EPM, 40320, MPM, 24, P2M, 0);
}

// ---------- MITM-6 phase-2 tail table ----------
// Every phase-2 state within 6 moves of solved, keyed by (cp, ep, me),
// valued by its shortest tail: len * 18^6 + base-18 move digits.
const POW18 = [1, 18, 324, 5832, 104976, 1889568, 34012224];
const TAIL = new Map();
const tailPath = new Int8Array(6);
function tailDFS(cp, ep, me, depth, target, prev) {
  if (depth === target) {
    const key = (cp * 40320 + ep) * 24 + me;
    if (!TAIL.has(key)) {
      // Store the INVERSE of the reaching sequence: it solves this state.
      let v = 0;
      for (let i = 0; i < target; i++) {
        const m = tailPath[target - 1 - i], p = m % 3;
        v += (m - p + (p === 0 ? 2 : p === 1 ? 1 : 0)) * POW18[target - 1 - i];
      }
      TAIL.set(key, target * 34012224 + v);
    }
    return;
  }
  const cb = cp * 18, eb = ep * 18, mb = me * 18;
  for (let k = 0; k < 10; k++) {
    const m = P2M[k], f = (m / 3) | 0;
    if (f === prev) continue;
    if (prev >= 0 && prev < 3 && f === prev + 3) continue;
    tailPath[depth] = m;
    tailDFS(CPM[cb + m], EPM[eb + m], MPM[mb + m], depth + 1, target, f);
  }
}
function buildTail() {
  for (let d = 0; d <= 6; d++) tailDFS(0, 0, 0, 0, d, -1);
}

// ---------- search (budgeted by nodes, never by clock) ----------
// Phase 1 enumerates G1 nodes (depth <= 12) in DFS order; at each one,
// phase 2 runs its own iterative deepening to find the shortest
// completion. The best total found within the node budget wins. A deep
// single DFS is a trap: it dives to the depth limit and only meets G1
// at the bottom, with no room left for phase 2.
let nodes = 0, nodeLimit = 0, solvedDepth = 0, maxD1 = 12;
let best = null, bestLen = 99;
const BUDGET = { tag: 'budget' };
const P2CAP = { tag: 'p2cap' };
const P2_NODE_CAP = 200000; // one G1 node's phase-2 may never eat the budget
let p2start = 0;
const path = new Int8Array(48);
let ep0 = null, cp0 = null; // the cube's starting edge/corner perms (G1 replay)
// Edges/corners-only move application (phase-1 path replay at G1 nodes).
const _e = new Array(12);
function applyEp(ep, m) {
  const M = MV[m].ep;
  for (let i = 0; i < 12; i++) _e[i] = ep[M[i]];
  for (let i = 0; i < 12; i++) ep[i] = _e[i];
}
const _c = new Array(8);
function applyCp(cp, m) {
  const M = MV[m].cp;
  for (let i = 0; i < 8; i++) _c[i] = cp[M[i]];
  for (let i = 0; i < 8; i++) cp[i] = _c[i];
}
function p2(cp, ep, me, depth, maxD, prev, base) {
  nodes++;
  if ((nodes & 511) === 0 && nodes > nodeLimit) throw BUDGET;
  if (nodes - p2start > P2_NODE_CAP) throw P2CAP;
  if (cp === 0 && ep === 0 && me === 0) { solvedDepth = base + depth; return true; }
  if (depth === maxD) return false;
  const r = maxD - depth;
  if (r <= 6) {
    // Exact: the tail table knows every state within 6 moves of solved.
    const t = TAIL.get((cp * 40320 + ep) * 24 + me);
    if (t !== undefined) {
      const L = (t / 34012224) | 0;
      if (L <= r) {
        let v = t % 34012224;
        for (let i = 0; i < L; i++) { const d = POW18[L - 1 - i]; path[base + depth + i] = (v / d) | 0; v %= d; }
        solvedDepth = base + depth + L;
        return true;
      }
    }
    return false;
  }
  const pr = CPMEP[cp * 24 + me], pr2 = EPMEP[ep * 24 + me];
  if ((pr > pr2 ? pr : pr2) > maxD - depth) return false;
  const cb = cp * 18, eb = ep * 18, mb = me * 18;
  for (let k = 0; k < 10; k++) {
    const m = P2M[k], f = (m / 3) | 0;
    if (f === prev) continue;
    if (prev >= 0 && prev < 3 && f === prev + 3) continue; // U D == D U: one order
    path[base + depth] = m;
    if (p2(CPM[cb + m], EPM[eb + m], MPM[mb + m], depth + 1, maxD, f, base)) return true;
  }
  return false;
}
function p1enum(tw, fl, sl, depth, prev) {
  nodes++;
  if ((nodes & 511) === 0 && nodes > nodeLimit) throw BUDGET;
  p1body(tw, fl, sl, depth, prev);
}
function p1body(tw, fl, sl, depth, prev) {
  // Bounds were checked by the caller (parent loop / p1enum root).
  if (tw === 0 && fl === 0 && sl === SL_SOLVED) {
    // In G1: replay the phase-1 path to get cp and the phase-2 edge coords
    // (the UD/slice edge split is only defined once the slice is in place).
    // cp is not tracked during enumeration; the replay is cheap (<= 13 moves)
    // and only runs at the rare G1 nodes.
    const epR = ep0.slice();
    const cpR = cp0.slice();
    for (let k = 0; k < depth; k++) { applyEp(epR, path[k]); applyCp(cpR, path[k]); }
    const cp = permIdx(cpR, 8);
    const ep8 = permIdx(epR.slice(0, 8), 8);
    const me = permIdx(epR.slice(8, 12).map((v) => v - 8), 4);
    const lb2 = Math.max(CPMEP[cp * 24 + me], EPMEP[ep8 * 24 + me]);
    const limit = bestLen < 99 ? bestLen - depth - 1 : 12;
    p2start = nodes;
    try {
      for (let d2 = lb2; d2 <= limit; d2++) {
        if (p2(cp, ep8, me, 0, d2, -1, depth)) {
          const sol = Array.from(path.slice(0, solvedDepth));
          if (curBack.fm) for (let i = 0; i < sol.length; i++) sol[i] = curBack.fm[(sol[i] / 3) | 0] * 3 + (sol[i] % 3);
          if (curBack.inv) { sol.reverse(); for (let i = 0; i < sol.length; i++) { const p = sol[i] % 3; sol[i] += p === 0 ? 2 : p === 2 ? -2 : 0; } }
          best = sol;
          bestLen = solvedDepth;
          break;
        }
      }
    } catch (e) { if (e !== P2CAP) throw e; }
    // fall through: keep enumerating deeper G1 nodes
  }
  if (depth === maxD1) return;
  const tb = tw * 18, fb = fl * 18, sb = sl * 18;
  // Opposite-face moves commute (U D == D U): keep one order only, so the
  // DFS never explores the same cube state twice via a swapped pair.
  // ALLOWED[prev+1] is the precomputed move list for this prev face.
  // The child's bounds are checked here, before recursing, so pruned
  // children never pay a function call and are not counted in `nodes`
  // (the budget now counts unpruned nodes only, which lets the cap cover
  // more of the tree). r2 is recomputed per child: bestLen may have
  // dropped while this loop runs.
  const list = ALLOWED[prev + 1];
  for (let k = 0; k < list.length; k++) {
    const m = list[k];
    const tw2 = TM[tb + m], fl2 = FM[fb + m], sl2 = SM[sb + m];
    const r2 = maxD1 - depth - 1 < bestLen - 2 - depth ? maxD1 - depth - 1 : bestLen - 2 - depth;
    if (STP[sl2 * 2187 + tw2] > r2) continue;
    if (SFP[sl2 * 2048 + fl2] > r2) continue;
    if (TWF[tw2 * 2048 + fl2] > r2) continue;
    path[depth] = m;
    nodes++;
    if ((nodes & 511) === 0 && nodes > nodeLimit) throw BUDGET;
    p1body(tw2, fl2, sl2, depth + 1, FACE18[m]);
  }
}
// Moves allowed after a move on face `prev` (-1 = start).
const FACE18 = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5];
const ALLOWED = (() => {
  const A = [];
  const all = [];
  for (let m = 0; m < 18; m++) all.push(m);
  A[0] = all;
  for (let p = 0; p < 6; p++) {
    const list = [];
    for (let m = 0; m < 18; m++) {
      const f = (m / 3) | 0;
      if (f === p) continue;
      if (p < 3 && f === p + 3) continue;
      list.push(m);
    }
    A[p + 1] = list;
  }
  return A;
})();

// ---------- whole-cube rotations (verified against the kit Cube class) ----------
// Rotate the facelet string by the sticker permutation, then relabel the
// colours by the face map so the centres read U,R,F,D,L,B again. Solving
// the rotated cube and conjugating each move back by the inverse face map
// gives a solution of the same length for the original cube.
const RXPI = [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0];
const RZPI = [11, 14, 17, 10, 13, 16, 9, 12, 15, 29, 32, 35, 28, 31, 34, 27, 30, 33, 20, 23, 26, 19, 22, 25, 18, 21, 24, 38, 41, 44, 37, 40, 43, 36, 39, 42, 2, 5, 8, 1, 4, 7, 0, 3, 6, 51, 48, 45, 52, 49, 46, 53, 50, 47];
const FMX = [2, 1, 3, 5, 4, 0], FMZ = [1, 3, 2, 4, 0, 5];
const IFMX = [5, 1, 0, 2, 4, 3], IFMZ = [4, 0, 2, 1, 3, 5];
function rotateCubeStr(s, pi, fm) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[pi[i]] = 'URFDLB'[fm['URFDLB'.indexOf(s[i])]];
  return out.join('');
}

// ---------- cubie <-> facelet, inverse cube ----------
// toFacelets mirrors fromFacelets (same CF/EF/CC/EC tables); verified
// against the kit Cube class by round-trip on random and practice cubes.
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = 'URFDLB'[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CC[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EC[c.ep[i]][n];
  return out.join('');
}
// The inverse cube state: a solution S' of C^-1 inverts to a solution of C
// of the same length, and the two-phase search on C^-1 explores a
// genuinely different tree (verified on the practice set).
function invCubie(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------- solve one cube ----------
// Six variants: three axes (UD, RX = FB axis, RZ = RL axis) times the cube
// and its inverse. Each variant is searched to phase-1 depth <= 12 first;
// any budget left over is spent on depth-13 passes in RX-first order
// (RX, UDinv, RXinv, RZinv, RZ; UD's depth-13 pass is skipped — it is
// the most expensive and found nothing on the hard cubes), but only for
// cubes still at 20+ after depth-12 — the node budget cannot afford a
// depth-13 pass for every hard cube. A cube already solved in <= 17 moves
// stops early: later variants are unlikely to shave more than one move,
// and the time is better spent on the cubes still at 19-20. The best
// solution is kept in the original frame.
const PER_CUBE_CAP = 100000000; // nodes per cube (v4: RX-first d1=13)
let curBack = { fm: null, inv: false };
function solveAxis(cube, maxD) {
  const tw = twistOf(cube.co), fl = flipOf(cube.eo), sl = sliceOf(cube.ep);
  ep0 = cube.ep.slice();
  cp0 = cube.cp.slice();
  maxD1 = maxD; p1enum(tw, fl, sl, 0, -1);
}
let curAxis = 0;
function solveCube(cube) {
  best = null;
  bestLen = 99;
  nodeLimit = nodes + PER_CUBE_CAP;
  const ci = invCubie(cube);
  const variants = [
    { c: cube, back: { fm: null, inv: false } },
    { c: fromFacelets(rotateCubeStr(toFacelets(cube), RXPI, FMX)), back: { fm: IFMX, inv: false } },
    { c: ci, back: { fm: null, inv: true } },
    { c: fromFacelets(rotateCubeStr(toFacelets(cube), RZPI, FMZ)), back: { fm: IFMZ, inv: false } },
    { c: fromFacelets(rotateCubeStr(toFacelets(ci), RXPI, FMX)), back: { fm: IFMX, inv: true } },
    { c: fromFacelets(rotateCubeStr(toFacelets(ci), RZPI, FMZ)), back: { fm: IFMZ, inv: true } },
  ];
  let firstBest = 0;
  let md13Stall = false;
  try {
    for (const md of [12, 13]) {
      // Depth-13 for the worst cubes (19+ after depth-12). Depth-12 is
      // exhaustive for every variant, so the md=13 pass is where the
      // remaining moves are won.
      if (md === 13 && bestLen <= 18) break;
      // md=13 order: the variant that first reached the best md=12 length
      // first (it is the most likely winner), then RX, then the rest.
      // RX-first alone regressed i009 in v4 (RX burns the budget before UD
      // can run); first-to-best alone loses i004's 15 (first-to-best is RZ
      // there, RX is the winner). Both, in this order, win both.
      const order = md === 12 ? [0, 1, 2, 3, 4, 5] : Array.from(new Set([firstBest, 1, 2, 4, 5, 3]));
      for (const a of order) {
        if (bestLen <= 17) break;
        // In the md=13 pass, stop as soon as a variant improves nothing:
        // a later variant almost never wins after a full tree found
        // nothing, and each extra md=13 tree costs ~6-12M nodes. (i004
        // still gets RX after RZ: RZ improved 20->19, so the pass
        // continues. i008 stops after UD finds nothing: its 18 via RXinv
        // is unaffordable within the wall.)
        if (md === 13 && md13Stall) break;
        curAxis = a; curBack = variants[a].back;
        const bl = bestLen;
        solveAxis(variants[a].c, md);
        if (md === 12 && bestLen < bl) firstBest = a;
        if (md === 13 && bestLen >= bl) md13Stall = true;
      }
      if (bestLen <= 17) break;
    }
  } catch (e) {
    if (e !== BUDGET) throw e;
  }
  return best || [];
}

// ---------- main ----------
buildMoveTables();
buildPruning();
buildTail();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(fromFacelets(s));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MN[m]).join(' ') + '\n');
}
