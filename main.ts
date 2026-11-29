// Two-phase Rubik's Cube solver (Kociemba), written from scratch. v2.
// Phase 1 orients all corners/edges and puts the middle-slice edges in
// place; phase 2 solves inside <U,D,R2,L2,F2,B2>. Pruning tables are
// generated at runtime by BFS, so the repo ships no tables. The search
// is budgeted by WORK (node counts), never by the clock, so two runs
// write byte-identical answers.
// v2 changes over v1 (practice 645,160 -> 675,609): the phase-1 DFS keeps
// only one order for commuting opposite-face moves (U D == D U), which
// removes every duplicate subtree; a joint twist x flip pruning table
// tightens the phase-1 bound; the search runs in two passes (phase-1
// depth <= 12, then 13) so shallow G1 nodes are never starved; corner
// permutation is replayed at G1 nodes instead of tracked in the loop.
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
  // Prune on the tightest of the three phase-1 lower bounds (short-circuit).
  const r = maxD1 - depth < bestLen - 1 - depth ? maxD1 - depth : bestLen - 1 - depth;
  if (STP[sl * 2187 + tw] > r) return;
  if (SFP[sl * 2048 + fl] > r) return;
  if (TWF[tw * 2048 + fl] > r) return;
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
          best = Array.from(path.slice(0, solvedDepth));
          bestLen = solvedDepth;
          break;
        }
      }
    } catch (e) { if (e !== P2CAP) throw e; }
    // fall through: keep enumerating deeper G1 nodes
  }
  if (depth === maxD1) return;
  const tb = tw * 18, fb = fl * 18, sb = sl * 18;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === prev) continue;
    // Opposite-face moves commute (U D == D U): keep one order only, so the
    // DFS never explores the same cube state twice via a swapped pair.
    if (prev >= 0 && prev < 3 && f === prev + 3) continue;
    path[depth] = m;
    p1enum(TM[tb + m], FM[fb + m], SM[sb + m], depth + 1, f);
  }
}

// ---------- solve one cube ----------
// Two passes: first enumerate G1 nodes with phase-1 depth <= 12 to completion
// (this alone fixes the best over d1 <= 12), then spend the remaining budget
// on depth-13 G1 nodes with the best bound carried over, so the shallow nodes
// are never starved by the much larger depth-13 tree.
const PER_CUBE_CAP = 40000000; // nodes per cube
function solveCube(cube) {
  const tw = twistOf(cube.co), fl = flipOf(cube.eo), sl = sliceOf(cube.ep);
  ep0 = cube.ep.slice();
  cp0 = cube.cp.slice();
  best = null;
  bestLen = 99;
  nodeLimit = nodes + PER_CUBE_CAP;
  try {
    maxD1 = 12; p1enum(tw, fl, sl, 0, -1);
    maxD1 = 13; p1enum(tw, fl, sl, 0, -1);
  } catch (e) {
    if (e !== BUDGET) throw e;
  }
  return best || [];
}

// ---------- main ----------
buildMoveTables();
buildPruning();
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const s = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const moves = solveCube(fromFacelets(s));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map((m) => MN[m]).join(' ') + '\n');
}
