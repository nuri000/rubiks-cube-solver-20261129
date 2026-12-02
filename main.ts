// 16-sym Exact-B8 (Bloom4-7 + 1-bit Le8) + 16-sym cornerG1[2..4] + G1-MITM(7) + 6-view G1-Sandwich solver.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const T_START = performance.now();
const COARSE_MS = 45_500;
const EMERGENCY_MS = 55_000;

const FACES = 'URFDLB';
const BASIC_CP = [[3,0,1,2,4,5,6,7],[4,1,2,0,7,5,6,3],[1,5,2,3,0,4,6,7],[0,1,2,3,5,6,7,4],[0,2,6,3,4,1,5,7],[0,1,3,7,4,5,2,6]];
const BASIC_CO = [[0,0,0,0,0,0,0,0],[2,0,0,1,1,0,0,2],[1,2,0,0,2,1,0,0],[0,0,0,0,0,0,0,0],[0,1,2,0,0,2,1,0],[0,0,1,2,0,0,2,1]];
const BASIC_EP = [[3,0,1,2,4,5,6,7,8,9,10,11],[8,1,2,3,11,5,6,7,4,9,10,0],[0,9,2,3,4,8,6,7,1,5,10,11],[0,1,2,3,5,6,7,4,8,9,10,11],[0,1,10,3,4,5,9,7,8,2,6,11],[0,1,2,11,4,5,6,10,8,9,3,7]];
const BASIC_EO = [[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0,1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1,0,0,1,1]];
const CF = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EF = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CC = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EC = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];

function makeSolved() {
  const c = new Uint8Array(40);
  for (let i = 0; i < 8; i++) c[i] = i;
  for (let i = 0; i < 12; i++) c[16 + i] = i;
  return c;
}

function mulCubie(a, b, out = new Uint8Array(40)) {
  for (let i = 0; i < 8; i++) {
    const f = b[i], o = a[8 + f] + b[8 + i];
    out[i] = a[f];
    out[8 + i] = o >= 3 ? o - 3 : o;
  }
  for (let i = 0; i < 12; i++) {
    const f = b[16 + i];
    out[16 + i] = a[16 + f];
    out[28 + i] = a[28 + f] ^ b[28 + i];
  }
  return out;
}

function invCubie(a, out = new Uint8Array(40)) {
  for (let i = 0; i < 8; i++) {
    const p = a[i], o = a[8 + i];
    out[p] = i;
    out[8 + p] = o === 0 ? 0 : 3 - o;
  }
  for (let i = 0; i < 12; i++) {
    const p = a[16 + i];
    out[16 + p] = i;
    out[28 + p] = a[28 + i];
  }
  return out;
}

function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c[i] !== i || c[8 + i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c[16 + i] !== i || c[28 + i] !== 0) return false;
  return true;
}

function parseFacelets(s) {
  const c = new Uint8Array(40);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    c[i] = CC.indexOf(s[CF[i][o]] + s[CF[i][(o + 1) % 3]] + s[CF[i][(o + 2) % 3]]);
    c[8 + i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EC.indexOf(a + b), o = 0;
    if (j < 0) { j = EC.indexOf(b + a); o = 1; }
    c[16 + i] = j; c[28 + i] = o;
  }
  return c;
}

const MOVE_CUBE = [];
for (let f = 0; f < 6; f++) {
  const q = new Uint8Array(40);
  q.set(BASIC_CP[f], 0); q.set(BASIC_CO[f], 8); q.set(BASIC_EP[f], 16); q.set(BASIC_EO[f], 28);
  const h = mulCubie(q, q);
  MOVE_CUBE.push(q, h, mulCubie(h, q));
}

const G1_MOVES = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const MOVE_TO_G1 = new Int8Array(18).fill(-1);
for (let i = 0; i < 10; i++) MOVE_TO_G1[G1_MOVES[i]] = i;

// 16-fold D4h symmetry group (bit 0 = mirror)
function makeSym(cp, ep, eo) {
  const c = new Uint8Array(40);
  c.set(cp, 0); c.set(ep, 16); if (eo) c.set(eo, 28);
  return c;
}
const S_F2 = makeSym([5,4,7,6,1,0,3,2], [6,5,4,7,2,1,0,3,9,8,11,10]);
const S_U4 = makeSym([3,0,1,2,7,4,5,6], [3,0,1,2,7,4,5,6,11,8,9,10], [0,0,0,0,0,0,0,0,1,1,1,1]);
const S_LR2 = makeSym([1,0,3,2,5,4,7,6], [2,1,0,3,6,5,4,7,9,8,11,10]);

const SYM_CUBE = new Array(16);
const SYM_INV = new Uint8Array(16);
const SYM_MUL = new Uint8Array(256);
const SYM_CONJ_REL = new Uint8Array(256);
{
  let cF2 = makeSolved();
  for (let f2 = 0; f2 < 2; f2++) {
    let cU4 = cF2;
    for (let u4 = 0; u4 < 4; u4++) {
      let cLR = cU4;
      for (let lr = 0; lr < 2; lr++) {
        SYM_CUBE[(f2 << 3) | (u4 << 1) | lr] = cLR;
        cLR = mulCubie(cLR, S_LR2);
      }
      cU4 = mulCubie(cU4, S_U4);
    }
    cF2 = mulCubie(cF2, S_F2);
  }
  const eq = (a, b) => { for (let i = 0; i < 40; i++) if (a[i] !== b[i]) return false; return true; };
  for (let i = 0; i < 16; i++) for (let j = 0; j < 16; j++) {
    const p = mulCubie(SYM_CUBE[i], SYM_CUBE[j]);
    for (let k = (i ^ j) & 1; k < 16; k += 2) {
      if (eq(p, SYM_CUBE[k])) { SYM_MUL[(i << 4) | j] = k; if (k === 0) SYM_INV[i] = j; break; }
    }
  }
  for (let f = 0; f < 16; f++) for (let c = 0; c < 16; c++) SYM_CONJ_REL[(f << 4) | c] = SYM_MUL[(c << 4) | SYM_INV[f]];
}

function conjSym(s, c, out = new Uint8Array(40)) {
  const S = SYM_CUBE[s], Si = SYM_CUBE[SYM_INV[s]], mir = s & 1;
  for (let i = 0; i < 8; i++) {
    const f = Si[i], o = c[8 + f];
    out[i] = S[c[f]];
    out[8 + i] = mir ? (o === 0 ? 0 : 3 - o) : o;
  }
  for (let i = 0; i < 12; i++) {
    const f = Si[16 + i];
    out[16 + i] = S[16 + c[16 + f]];
    out[28 + i] = S[28 + c[16 + f]] ^ c[28 + f] ^ Si[28 + i];
  }
  return out;
}

function buildAxisRot() {
  const fd = [[0,1,0],[1,0,0],[0,0,1],[0,-1,0],[-1,0,0],[0,0,-1]];
  const rot = (f) => { const [x, y, z] = fd[f]; return fd.findIndex(([a, b, c]) => a === y && b === z && c === x); };
  const rs = (s) => [...s].map((ch) => FACES[rot(FACES.indexOf(ch))]).join('');
  const T = new Uint8Array(40);
  for (let i = 0; i < 8; i++) {
    const r = rs(CC[i]);
    for (let k = 0; k < 8; k++) for (let o = 0; o < 3; o++) {
      if (CC[k][o] === r[0] && CC[k][(o + 1) % 3] === r[1] && CC[k][(o + 2) % 3] === r[2]) {
        T[i] = k; T[8 + i] = o === 0 ? 0 : 3 - o;
      }
    }
  }
  for (let i = 0; i < 12; i++) {
    const r = rs(EC[i]);
    let j = EC.indexOf(r), o = 0;
    if (j < 0) { j = EC.indexOf(r[1] + r[0]); o = 1; }
    T[16 + i] = j; T[28 + i] = o;
  }
  return T;
}

const AXIS_CUBE = [makeSolved(), buildAxisRot(), new Uint8Array(40)];
mulCubie(AXIS_CUBE[1], AXIS_CUBE[1], AXIS_CUBE[2]);
const AXIS_INV = [AXIS_CUBE[0], AXIS_CUBE[2], AXIS_CUBE[1]];
{
  const t = mulCubie(mulCubie(AXIS_CUBE[1], MOVE_CUBE[0]), AXIS_INV[1]);
  for (let i = 0; i < 40; i++) if (t[i] !== MOVE_CUBE[3][i]) {
    for (let j = 0; j < 8; j++) { const o = AXIS_CUBE[1][8 + j]; AXIS_CUBE[1][8 + j] = o === 0 ? 0 : 3 - o; }
    mulCubie(AXIS_CUBE[1], AXIS_CUBE[1], AXIS_CUBE[2]);
    break;
  }
}

function conjAxis(ax, c, out = new Uint8Array(40)) {
  if (ax === 0) { out.set(c); return out; }
  return mulCubie(mulCubie(AXIS_CUBE[ax], c), AXIS_INV[ax], out);
}

const SYM_MOVE = new Uint8Array(16 * 18);
const AXIS_MOVE = new Uint8Array(3 * 18);
{
  const tmp = new Uint8Array(40);
  const findMove = (c) => {
    for (let m = 0; m < 18; m++) {
      let ok = true;
      for (let i = 0; i < 40; i++) if (c[i] !== MOVE_CUBE[m][i]) { ok = false; break; }
      if (ok) return m;
    }
    throw new Error('sym move mismatch');
  };
  for (let s = 0; s < 16; s++) for (let m = 0; m < 18; m++) SYM_MOVE[s * 18 + m] = findMove(conjSym(s, MOVE_CUBE[m], tmp));
  for (let a = 0; a < 3; a++) for (let m = 0; m < 18; m++) AXIS_MOVE[a * 18 + m] = findMove(conjAxis(a, MOVE_CUBE[m], tmp));
}

// Coordinates
const Cnk = new Int32Array(65);
for (let n = 0; n <= 12; n++) {
  Cnk[n * 5] = 1;
  for (let k = 1; k <= 4 && k <= n; k++) Cnk[n * 5 + k] = Cnk[(n - 1) * 5 + k - 1] + Cnk[(n - 1) * 5 + k];
}
const maskToSl = new Int16Array(4096).fill(-1);

const getFlip = (c) => { let x = 0; for (let i = 0; i < 11; i++) x = (x << 1) | c[28 + i]; return x; };
const setFlip = (c, x) => { let p = 0; for (let i = 10; i >= 0; i--) { const b = x & 1; c[28 + i] = b; p ^= b; x >>= 1; } c[39] = p; };
const getTwist = (c) => { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + c[8 + i]; return x; };
const setTwist = (c, x) => { let p = 0; for (let i = 6; i >= 0; i--) { const o = x % 3; c[8 + i] = o; p += o; x = (x / 3) | 0; } c[15] = (3 - (p % 3)) % 3; };
const getSlice = (c) => { let s = 0, k = 4; for (let i = 11; i >= 0 && k > 0; i--) { if (c[16 + i] >= 8) k--; else s += Cnk[i * 5 + k - 1]; } return s; };
const setSlice = (c, x) => {
  let k = 4, ud = 0, sl = 8;
  for (let i = 11; i >= 0; i--) {
    if (k > 0 && x >= Cnk[i * 5 + k - 1]) { x -= Cnk[i * 5 + k - 1]; c[16 + i] = ud++; }
    else if (k > 0) { c[16 + i] = sl++; k--; }
    else c[16 + i] = ud++;
  }
};
const getPerm8 = (arr, off) => {
  let r = 0;
  for (let i = 0; i < 7; i++) {
    let cnt = 0; const v = arr[off + i];
    for (let j = i + 1; j < 8; j++) if (arr[off + j] < v) cnt++;
    r = (r + cnt) * (7 - i);
  }
  return r;
};
const setPerm8 = (arr, off, r) => {
  let avail = 0xff, fact = 5040;
  for (let i = 0; i < 8; i++) {
    const q = (r / fact) | 0; r -= q * fact;
    if (i < 7) fact = (fact / (7 - i)) | 0;
    let cnt = 0;
    for (let v = 0; v < 8; v++) if (avail & (1 << v)) { if (cnt === q) { arr[off + i] = v; avail ^= 1 << v; break; } cnt++; }
  }
};
const getSlEP = (c) => {
  let r = 0;
  for (let i = 0; i < 3; i++) {
    let cnt = 0; const v = c[24 + i];
    for (let j = i + 1; j < 4; j++) if (c[24 + j] < v) cnt++;
    r = (r + cnt) * (3 - i);
  }
  return r;
};
const setSlEP = (c, r) => {
  let avail = 0x0f, fact = 6;
  for (let i = 0; i < 4; i++) {
    const q = (r / fact) | 0; r -= q * fact;
    if (i < 3) fact = (fact / (3 - i)) | 0;
    let cnt = 0;
    for (let v = 0; v < 4; v++) if (avail & (1 << v)) { if (cnt === q) { c[24 + i] = 8 + v; avail ^= 1 << v; break; } cnt++; }
  }
};

// Tables
const flipMove = new Uint16Array(2048 * 18);
const twistMove = new Uint16Array(2187 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cpMove18 = new Uint16Array(40320 * 18);
const cpMove = new Uint16Array(40320 * 10);
const cpLeft18 = new Uint16Array(18 * 40320);
const CP_LEFT_M2 = [4, 7, 13, 16].map((m) => cpLeft18.subarray(m * 40320, (m + 1) * 40320));
let curLeftM2 = CP_LEFT_M2[0];
const udepMove = new Uint16Array(40320 * 10);
const slepMove = new Uint8Array(24 * 10);
const twistConj = new Uint16Array(2187 * 16);
const cpConj = new Uint16Array(40320 * 16);
const udepConj = new Uint16Array(40320 * 16);
const slepConj = new Uint8Array(24 * 16);
const twistDist = new Uint8Array(2187).fill(255);

const N_FS_SYM = 64430;
const fsRawToSym = new Int32Array(495 * 2048).fill(-1);
const fsSymMove = new Int32Array(N_FS_SYM * 18);
const fsSymDist = new Uint8Array(N_FS_SYM).fill(255);

// Zero-probe 3-bit word-local blooms (4KB/32KB/256KB/2MB) + 17.6MB 1-bit exact d<=8
const p1Bloom4 = new Int32Array(1 << 10);
const p1Bloom5 = new Int32Array(1 << 13);
const p1Bloom6 = new Int32Array(1 << 16);
const p1Bloom7 = new Int32Array(1 << 19);
const p1Le8 = new Int32Array((N_FS_SYM * 2187 + 31) >>> 5);

const p2CpSl = new Uint8Array(40320 * 24);
const p2EpSl = new Uint8Array(40320 * 24);
const p2CpMin = new Uint8Array(40320).fill(255);

// 16-sym exact 3x3x3 G1-restricted corner distance tables for maxD2 in {2,3,4} (2.89 MB each)
const N_CP_SYM = 2768;
const cpRawToSym = new Int32Array(40320).fill(-1);
const cornerG1 = Array.from({ length: 3 }, () => new Uint8Array((N_CP_SYM * 2187 + 1) >> 1));

const VALID_MOVES = new Uint8Array(7 * 18);
const VALID_LEN = new Uint8Array(7);
const NON_G1_VALID = new Uint8Array(7 * 8);
const NON_G1_LEN = new Uint8Array(7);
const MOVE_FACE = new Uint8Array(18);
const SYM_VAL_SM = new Uint8Array(16 * 7 * 18);
const SYM_NG1_SM = new Uint8Array(16 * 7 * 8);
for (let m = 0; m < 18; m++) MOVE_FACE[m] = (m / 3) | 0;
for (let lf = 0; lf < 7; lf++) {
  let n1 = 0, n2 = 0;
  for (let m = 0; m < 18; m++) {
    const f = MOVE_FACE[m];
    if (lf < 6 && (f === lf || f === lf - 3)) continue;
    VALID_MOVES[lf * 18 + n1++] = m;
    if (MOVE_TO_G1[m] < 0) NON_G1_VALID[lf * 8 + n2++] = m;
  }
  VALID_LEN[lf] = n1; NON_G1_LEN[lf] = n2;
  for (let s = 0; s < 16; s++) {
    for (let i = 0; i < n1; i++) SYM_VAL_SM[(s * 7 + lf) * 18 + i] = SYM_MOVE[s * 18 + VALID_MOVES[lf * 18 + i]];
    for (let i = 0; i < n2; i++) SYM_NG1_SM[(s * 7 + lf) * 8 + i] = SYM_MOVE[s * 18 + NON_G1_VALID[lf * 8 + i]];
  }
}

const G1_DEPTH = 7;
const G1_MASK = (1 << 17) - 1;
const g1Keys = new Float64Array(1 << 17);
const g1Vals = new Uint8Array(1 << 17);

function initTables() {
  const c = makeSolved(), d = new Uint8Array(40);
  for (let i = 0; i < 2048; i++) { setFlip(c, i); for (let m = 0; m < 18; m++) flipMove[i * 18 + m] = getFlip(mulCubie(c, MOVE_CUBE[m], d)); }
  c.set(makeSolved());
  for (let i = 0; i < 2187; i++) {
    setTwist(c, i);
    for (let m = 0; m < 18; m++) twistMove[i * 18 + m] = getTwist(mulCubie(c, MOVE_CUBE[m], d)) << 4;
    for (let s = 0; s < 16; s++) twistConj[(i << 4) | s] = getTwist(conjSym(s, c, d));
  }
  c.set(makeSolved());
  for (let i = 0; i < 495; i++) { setSlice(c, i); for (let m = 0; m < 18; m++) sliceMove[i * 18 + m] = getSlice(mulCubie(c, MOVE_CUBE[m], d)); }

  twistDist[0] = 0;
  {
    const q = new Uint16Array(2187);
    for (let h = 0, t = 1; h < t; ) {
      const u = q[h++], nd = twistDist[u] + 1, b = u * 18;
      for (let m = 0; m < 18; m++) { const v = twistMove[b + m] >> 4; if (twistDist[v] === 255) { twistDist[v] = nd; q[t++] = v; } }
    }
  }

  const sSrc = new Uint8Array(192), sIn = new Uint8Array(192), sOut = new Uint8Array(192);
  for (let s = 0; s < 16; s++) {
    const S = SYM_CUBE[s], Si = SYM_CUBE[SYM_INV[s]];
    for (let i = 0; i < 12; i++) {
      sSrc[s * 12 + i] = Si[16 + i];
      sOut[s * 12 + i] = S[28] ^ Si[28 + i];
      sIn[s * 12 + i] = S[36] ^ Si[28 + i];
    }
  }
  const slBits = new Uint16Array(495);
  c.set(makeSolved());
  for (let sl = 0; sl < 495; sl++) {
    setSlice(c, sl);
    let m = 0;
    for (let i = 0; i < 12; i++) if (c[16 + i] >= 8) m |= 1 << i;
    slBits[sl] = m; maskToSl[m] = sl;
  }
  const sliceConj16 = new Uint16Array(495 * 16), slFlipXor = new Uint16Array(495 * 16), flipPerm = new Uint16Array(2048 * 16);
  for (let sl = 0; sl < 495; sl++) {
    const bm = slBits[sl];
    for (let s = 0; s < 16; s++) {
      let nbm = 0, fx = 0; const b = s * 12;
      for (let i = 0; i < 12; i++) {
        const inSl = (bm >> sSrc[b + i]) & 1;
        if (inSl) nbm |= 1 << i;
        if (i < 11 && (inSl ? sIn[b + i] : sOut[b + i])) fx |= 1 << (10 - i);
      }
      sliceConj16[sl * 16 + s] = maskToSl[nbm];
      slFlipXor[sl * 16 + s] = fx;
    }
  }
  for (let fl = 0; fl < 2048; fl++) {
    let par = 0; for (let t = fl; t; t &= t - 1) par ^= 1;
    const eo12 = (fl << 1) | par;
    for (let s = 0; s < 16; s++) {
      let nfl = 0; const b = s * 12;
      for (let i = 0; i < 11; i++) nfl = (nfl << 1) | ((eo12 >> (11 - sSrc[b + i])) & 1);
      flipPerm[fl * 16 + s] = nfl;
    }
  }

  const fsSymToRaw = new Int32Array(N_FS_SYM), fsSymSelf = new Uint16Array(N_FS_SYM);
  let cls = 0;
  for (let raw = 0; raw < 495 * 2048; raw++) {
    if (fsRawToSym[raw] !== -1) continue;
    fsSymToRaw[cls] = raw;
    const sl = raw >> 11, fl = raw & 2047;
    let self = 0;
    for (let s = 0; s < 16; s++) {
      const nraw = (sliceConj16[sl * 16 + s] << 11) | (flipPerm[fl * 16 + s] ^ slFlipXor[sl * 16 + s]);
      if (nraw === raw) self |= 1 << s;
      if (fsRawToSym[nraw] === -1) fsRawToSym[nraw] = (cls << 4) | SYM_INV[s];
    }
    fsSymSelf[cls++] = self;
  }
  for (let i = 0; i < N_FS_SYM; i++) {
    const raw = fsSymToRaw[i], sl = raw >> 11, fl = raw & 2047, b = i * 18;
    for (let m = 0; m < 18; m++) fsSymMove[b + m] = fsRawToSym[(sliceMove[sl * 18 + m] << 11) | flipMove[fl * 18 + m]];
  }
  fsSymDist[0] = 0;
  {
    const q = new Uint16Array(N_FS_SYM);
    for (let h = 0, t = 1; h < t; ) {
      const u = q[h++], nd = fsSymDist[u] + 1, b = u * 18;
      for (let m = 0; m < 18; m++) { const v = fsSymMove[b + m] >> 4; if (fsSymDist[v] === 255) { fsSymDist[v] = nd; q[t++] = v; } }
    }
  }

  // Exact-B8 Phase-1 BFS
  const markP1 = (idx, dep) => {
    p1Le8[idx >>> 5] |= 1 << idx;
    if (dep <= 7) {
      const h = Math.imul(idx, 0x9e3779b1);
      const bm = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
      p1Bloom7[h >>> 13] |= bm;
      if (dep <= 6) {
        p1Bloom6[h >>> 16] |= bm;
        if (dep <= 5) {
          p1Bloom5[h >>> 19] |= bm;
          if (dep <= 4) p1Bloom4[h >>> 22] |= bm;
        }
      }
    }
  };
  markP1(0, 0);
  const bfsP1 = () => {
    let front = new Int32Array([0]);
    for (let dep = 0; dep < 7; dep++) {
      const nd = dep + 1;
      let cap = Math.min(front.length * 14 + 64, 1200000), nxt = new Int32Array(cap), nLen = 0;
      for (let fi = 0; fi < front.length; fi++) {
        const st = front[fi], fCls = st >>> 12, tw = st & 4095, fb = fCls * 18, tb = tw * 18;
        for (let m = 0; m < 18; m++) {
          const nFs = fsSymMove[fb + m], nCls = nFs >> 4, si = nFs & 15;
          const nTw = twistConj[twistMove[tb + m] | si], nBase = nCls * 2187, nIdx = nBase + nTw;
          if ((p1Le8[nIdx >>> 5] & (1 << nIdx)) === 0) {
            markP1(nIdx, nd);
            if (nLen === cap) { cap = (cap * 1.5) | 0; const t = new Int32Array(cap); t.set(nxt); nxt = t; }
            nxt[nLen++] = (nCls << 12) | nTw;
            const self = fsSymSelf[nCls];
            if (self !== 1) for (let k = 1; k < 16; k++) if (self & (1 << k)) {
              const sTw = twistConj[(nTw << 4) | k], sIdx = nBase + sTw;
              if ((p1Le8[sIdx >>> 5] & (1 << sIdx)) === 0) {
                markP1(sIdx, nd);
                if (nLen === cap) { cap = (cap * 1.5) | 0; const t = new Int32Array(cap); t.set(nxt); nxt = t; }
                nxt[nLen++] = (nCls << 12) | sTw;
              }
            }
          }
        }
      }
      front = nxt.subarray(0, nLen);
    }
    for (let fi = 0; fi < front.length; fi++) {
      const st = front[fi], fCls = st >>> 12, tw = st & 4095, fb = fCls * 18, tb = tw * 18;
      for (let m = 0; m < 18; m++) {
        const nFs = fsSymMove[fb + m], nCls = nFs >> 4, si = nFs & 15;
        const nTw = twistConj[twistMove[tb + m] | si], nBase = nCls * 2187, nIdx = nBase + nTw;
        const wi = nIdx >>> 5, bit = 1 << nIdx;
        if ((p1Le8[wi] & bit) === 0) {
          p1Le8[wi] |= bit;
          const self = fsSymSelf[nCls];
          if (self !== 1) for (let k = 1; k < 16; k++) if (self & (1 << k)) {
            const sIdx = nBase + twistConj[(nTw << 4) | k];
            p1Le8[sIdx >>> 5] |= 1 << sIdx;
          }
        }
      }
    }
  };
  bfsP1();

  // Phase-2 move & symmetry tables + cpMove18 + cpLeft18 (6-face & 3-gen composition)
  const p8 = new Uint8Array(8), q8 = new Uint8Array(8);
  const SYM_GENS = [1, 2, 8], UDEP_BASE = [0, 3, 4, 5, 8, 9];
  for (let i = 0; i < 40320; i++) {
    setPerm8(p8, 0, i);
    const m18 = i * 18, mb = i * 10, sb = i * 16;
    for (let f = 0; f < 6; f++) {
      const m = f * 3, M = MOVE_CUBE[m];
      for (let k = 0; k < 8; k++) q8[k] = p8[M[k]];
      cpMove18[m18 + m] = getPerm8(q8, 0);
      for (let k = 0; k < 8; k++) q8[k] = M[p8[k]];
      cpLeft18[m * 40320 + i] = getPerm8(q8, 0);
    }
    for (let gi = 0; gi < 6; gi++) {
      const j = UDEP_BASE[gi], M = MOVE_CUBE[G1_MOVES[j]];
      for (let k = 0; k < 8; k++) q8[k] = p8[M[16 + k]];
      udepMove[mb + j] = getPerm8(q8, 0);
    }
    cpConj[sb] = i; udepConj[sb] = i;
    for (let g = 0; g < 3; g++) {
      const s = SYM_GENS[g], S = SYM_CUBE[s], Si = SYM_CUBE[SYM_INV[s]];
      for (let k = 0; k < 8; k++) q8[k] = S[p8[Si[k]]];
      cpConj[sb + s] = getPerm8(q8, 0);
      for (let k = 0; k < 8; k++) q8[k] = S[16 + p8[Si[16 + k]]];
      udepConj[sb + s] = getPerm8(q8, 0);
    }
  }
  for (let i = 0; i < 40320; i++) {
    const m18 = i * 18, mb = i * 10;
    for (let f = 0; f < 6; f++) {
      const m = f * 3;
      const r1 = cpMove18[m18 + m], r2 = cpMove18[r1 * 18 + m];
      cpMove18[m18 + m + 1] = r2; cpMove18[m18 + m + 2] = cpMove18[r2 * 18 + m];
      const lBase = m * 40320, l1 = cpLeft18[lBase + i], l2 = cpLeft18[lBase + l1];
      cpLeft18[lBase + 40320 + i] = l2; cpLeft18[lBase + 80640 + i] = cpLeft18[lBase + l2];
    }
    for (let j = 0; j < 10; j++) cpMove[mb + j] = cpMove18[m18 + G1_MOVES[j]];
    const u1 = udepMove[mb], u2 = udepMove[u1 * 10];
    udepMove[mb + 1] = u2; udepMove[mb + 2] = udepMove[u2 * 10];
    const d1 = udepMove[mb + 5], d2 = udepMove[d1 * 10 + 5];
    udepMove[mb + 6] = d2; udepMove[mb + 7] = udepMove[d2 * 10 + 5];
  }
  for (let i = 0; i < 40320; i++) {
    const sb = i * 16;
    const c2 = cpConj[sb + 2], c4 = cpConj[c2 * 16 + 2], c6 = cpConj[c4 * 16 + 2];
    cpConj[sb + 4] = c4; cpConj[sb + 6] = c6;
    const e2 = udepConj[sb + 2], e4 = udepConj[e2 * 16 + 2], e6 = udepConj[e4 * 16 + 2];
    udepConj[sb + 4] = e4; udepConj[sb + 6] = e6;
  }
  for (let i = 0; i < 40320; i++) {
    const sb = i * 16;
    for (let u = 2; u < 8; u += 2) { cpConj[sb + 8 + u] = cpConj[cpConj[sb + u] * 16 + 8]; udepConj[sb + 8 + u] = udepConj[udepConj[sb + u] * 16 + 8]; }
  }
  for (let i = 0; i < 40320; i++) {
    const sb = i * 16, c1 = cpConj[sb + 1] * 16, e1 = udepConj[sb + 1] * 16;
    for (let s = 2; s < 16; s += 2) { cpConj[sb + s + 1] = cpConj[c1 + s]; udepConj[sb + s + 1] = udepConj[e1 + s]; }
  }
  c.set(makeSolved());
  for (let i = 0; i < 24; i++) {
    setSlEP(c, i);
    for (let j = 0; j < 10; j++) slepMove[i * 10 + j] = getSlEP(mulCubie(c, MOVE_CUBE[G1_MOVES[j]], d));
    for (let s = 0; s < 16; s++) slepConj[i * 16 + s] = getSlEP(conjSym(s, c, d));
  }

  const bfsP2 = (tbl, moveTbl) => {
    tbl.fill(255); tbl[0] = 0;
    const q = new Int32Array(40320 * 24);
    for (let h = 0, t = 1; h < t; ) {
      const st = q[h++], p = st >>> 5, sl = st & 31, dist = tbl[p * 24 + sl] + 1;
      const pb = p * 10, sb = sl * 10;
      for (let j = 0; j < 10; j++) {
        const np = moveTbl[pb + j], nsl = slepMove[sb + j], nst = np * 24 + nsl;
        if (tbl[nst] === 255) { tbl[nst] = dist; q[t++] = (np << 5) | nsl; }
      }
    }
  };
  bfsP2(p2CpSl, cpMove);
  bfsP2(p2EpSl, udepMove);
  for (let cp = 0; cp < 40320; cp++) {
    let mn = 255; const b = cp * 24;
    for (let sl = 0; sl < 24; sl++) if (p2CpSl[b + sl] < mn) mn = p2CpSl[b + sl];
    p2CpMin[cp] = mn;
  }

  // 16-sym G1-restricted cornerG1[2..4]: exact P1 moves to reach (tw=0, p2CpMin<=k) ending in a non-G1 move
  {
    const cpSymToRaw = new Uint16Array(N_CP_SYM), cpSymSelf = new Uint16Array(N_CP_SYM);
    let nCp = 0;
    for (let cp = 0; cp < 40320; cp++) {
      if (cpRawToSym[cp] !== -1) continue;
      cpSymToRaw[nCp] = cp;
      let self = 0; const b = cp * 16;
      for (let s = 0; s < 16; s++) {
        const ncp = cpConj[b + s];
        if (ncp === cp) self |= 1 << s;
        if (cpRawToSym[ncp] === -1) cpRawToSym[ncp] = (nCp << 4) | SYM_INV[s];
      }
      cpSymSelf[nCp++] = self;
    }
    const cpSymMove = new Int32Array(N_CP_SYM * 18);
    for (let i = 0; i < N_CP_SYM; i++) {
      const mb = cpSymToRaw[i] * 18, sb = i * 18;
      for (let m = 0; m < 18; m++) cpSymMove[sb + m] = cpRawToSym[cpMove18[mb + m]];
    }
    for (let i = 0; i < 40320; i++) cpRawToSym[i] = (((cpRawToSym[i] >> 4) * 2187) << 4) | (cpRawToSym[i] & 15);
    const NON_G1 = [3, 5, 6, 8, 12, 14, 15, 17];
    const ALL_18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17];
    const tmpG1 = new Uint8Array(N_CP_SYM * 2187);
    const bfsCg1 = (k) => {
      tmpG1.fill(9);
      const seed = [];
      for (let cCls = 0; cCls < N_CP_SYM; cCls++) if (p2CpMin[cpSymToRaw[cCls]] <= k) { tmpG1[cCls * 2187] = 0; seed.push(cCls << 12); }
      let gf = new Int32Array(seed);
      const maxR = k <= 3 ? 7 : 6;
      for (let dep = 0; dep < maxR; dep++) {
        const nd = dep + 1, store = dep < maxR - 1, mvs = dep === 0 ? NON_G1 : ALL_18, mLen = mvs.length;
        let cap = store ? Math.min(gf.length * 14 + 64, 600000) : 0;
        let nxt = store ? new Int32Array(cap) : null, nLen = 0;
        for (let fi = 0; fi < gf.length; fi++) {
          const st = gf[fi], cCls = st >>> 12, tw = st & 4095, cb = cCls * 18, tb = tw * 18;
          for (let mi = 0; mi < mLen; mi++) {
            const m = mvs[mi], nCp = cpSymMove[cb + m], nCls = nCp >> 4, si = nCp & 15;
            const nTw = twistConj[twistMove[tb + m] | si], nBase = nCls * 2187, nIdx = nBase + nTw;
            if (tmpG1[nIdx] === 9) {
              tmpG1[nIdx] = nd;
              if (store) {
                if (nLen === cap) { cap = (cap * 1.5) | 0; const t = new Int32Array(cap); t.set(nxt); nxt = t; }
                nxt[nLen++] = (nCls << 12) | nTw;
              }
              const self = cpSymSelf[nCls];
              if (self !== 1) for (let s = 1; s < 16; s++) if (self & (1 << s)) {
                const sTw = twistConj[(nTw << 4) | s], sIdx = nBase + sTw;
                if (tmpG1[sIdx] === 9) {
                  tmpG1[sIdx] = nd;
                  if (store) {
                    if (nLen === cap) { cap = (cap * 1.5) | 0; const t = new Int32Array(cap); t.set(nxt); nxt = t; }
                    nxt[nLen++] = (nCls << 12) | sTw;
                  }
                }
              }
            }
          }
        }
        if (store) gf = nxt.subarray(0, nLen);
      }
      const tbl = cornerG1[k - 2], n2 = tbl.length;
      for (let i = 0; i < n2; i++) tbl[i] = tmpG1[i << 1] | (tmpG1[(i << 1) | 1] << 4);
    };
    for (let k = 2; k <= 4; k++) bfsCg1(k);
  }

  // 16-sym G1-MITM(7)
  g1Insert(g1CanonKey(0, 0, 0) + 1, 0);
  let fCp = new Uint16Array([0]), fEp = new Uint16Array([0]), fSl = new Uint8Array([0]);
  for (let dep = 0; dep < G1_DEPTH; dep++) {
    const nd = dep + 1, store = dep < G1_DEPTH - 1;
    let cap = store ? Math.min(fCp.length * 8 + 64, 1 << 16) : 0;
    let nCp = store ? new Uint16Array(cap) : null;
    let nEp = store ? new Uint16Array(cap) : null;
    let nSl = store ? new Uint8Array(cap) : null;
    let nLen = 0;
    for (let i = 0; i < fCp.length; i++) {
      const cb = fCp[i] * 10, eb = fEp[i] * 10, sb = fSl[i] * 10;
      for (let j = 0; j < 10; j++) {
        const cp = cpMove[cb + j], ep = udepMove[eb + j], sl = slepMove[sb + j];
        if (g1Insert(g1CanonKey(cp, ep, sl) + 1, nd) && store) {
          if (nLen === cap) {
            cap = (cap * 1.5) | 0;
            const t1 = new Uint16Array(cap); t1.set(nCp); nCp = t1;
            const t2 = new Uint16Array(cap); t2.set(nEp); nEp = t2;
            const t3 = new Uint8Array(cap); t3.set(nSl); nSl = t3;
          }
          nCp[nLen] = cp; nEp[nLen] = ep; nSl[nLen] = sl; nLen++;
        }
      }
    }
    if (store) { fCp = nCp.subarray(0, nLen); fEp = nEp.subarray(0, nLen); fSl = nSl.subarray(0, nLen); }
  }
}

function g1CanonKey(cp, ep, sl) {
  const cb = cp * 16;
  let minCp = cpConj[cb];
  for (let s = 1; s < 16; s++) { const v = cpConj[cb + s]; if (v < minCp) minCp = v; }
  const eb = ep * 16, sb = sl * 16;
  let best = 1e15;
  for (let s = 0; s < 16; s++) if (cpConj[cb + s] === minCp) {
    const k = (minCp * 40320 + udepConj[eb + s]) * 24 + slepConj[sb + s];
    if (k < best) best = k;
  }
  return best;
}

function hashKey(k) {
  const lo = k % 4294967296, hi = (k / 4294967296) | 0;
  let h = (Math.imul(lo ^ hi, 0x9e3779b1) ^ Math.imul(lo >>> 16, 0x85ebca77)) >>> 0;
  h ^= h >>> 15;
  h = Math.imul(h, 0x2c1b3c6d) >>> 0;
  return (h ^ (h >>> 12)) & G1_MASK;
}

function g1Lookup(cp, ep, sl) {
  const k = g1CanonKey(cp, ep, sl) + 1;
  let i = hashKey(k);
  while (true) {
    const cur = g1Keys[i];
    if (cur === k) return g1Vals[i];
    if (cur === 0) return -1;
    i = (i + 1) & G1_MASK;
  }
}

function g1Insert(k, dep) {
  let i = hashKey(k);
  while (true) {
    const cur = g1Keys[i];
    if (cur === k) return false;
    if (cur === 0) { g1Keys[i] = k; g1Vals[i] = dep; return true; }
    i = (i + 1) & G1_MASK;
  }
}

function getP1Idx(idx) {
  if (idx === 0) return 0;
  if ((p1Le8[idx >>> 5] & (1 << idx)) === 0) return 9;
  const h = Math.imul(idx, 0x9e3779b1);
  const bm = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
  if ((p1Bloom7[h >>> 13] & bm) !== bm) return 8;
  if ((p1Bloom6[h >>> 16] & bm) !== bm) return 7;
  if ((p1Bloom5[h >>> 19] & bm) !== bm) return 6;
  if ((p1Bloom4[h >>> 22] & bm) !== bm) return 5;
  return 1;
}

function g1Reconstruct(cp, ep, sl, dep) {
  const moves = [];
  for (let curD = dep; curD > 0; curD--) {
    for (let j = 0; j < 10; j++) {
      const ncp = cpMove[cp * 10 + j], nep = udepMove[ep * 10 + j], nsl = slepMove[sl * 10 + j];
      if (g1Lookup(ncp, nep, nsl) === curD - 1) {
        moves.push(G1_MOVES[j]);
        cp = ncp; ep = nep; sl = nsl;
        break;
      }
    }
  }
  return moves;
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => (m - (m % 3)) + (2 - (m % 3));

function simplifyMoves(moves) {
  const st = [];
  for (const m of moves) {
    let cur = m;
    while (st.length > 0) {
      const prev = st[st.length - 1], f1 = (prev / 3) | 0, f2 = (cur / 3) | 0;
      if (f1 === f2) {
        const p = ((prev % 3) + 1 + (cur % 3) + 1) & 3;
        st.pop();
        if (p === 0) { cur = -1; break; }
        cur = f1 * 3 + (p - 1);
      } else if (st.length >= 2 && (f1 - f2 === 3 || f2 - f1 === 3) && ((st[st.length - 2] / 3) | 0) === f2) {
        const mid = st.pop(), pp = st.pop();
        const p = ((pp % 3) + 1 + (cur % 3) + 1) & 3;
        if (p !== 0) st.push(f2 * 3 + (p - 1));
        cur = mid;
      } else break;
    }
    if (cur >= 0) st.push(cur);
  }
  return st;
}

const p2Path = new Uint8Array(24);
let p2Nodes = 0;

function p2Dfs(cp, ep, sl, rem, lf, depth, maxNodes) {
  if (rem <= G1_DEPTH) {
    const d = g1Lookup(cp, ep, sl);
    if (d >= 0 && d <= rem) {
      const out = [];
      for (let i = 0; i < depth; i++) out.push(p2Path[i]);
      const tail = g1Reconstruct(cp, ep, sl, d);
      for (let i = 0; i < tail.length; i++) out.push(tail[i]);
      return out;
    }
    return null;
  }
  if (++p2Nodes > maxNodes) return null;
  if (p2CpSl[cp * 24 + sl] > rem || p2EpSl[ep * 24 + sl] > rem) return null;
  const cb = cp * 10, eb = ep * 10, sb = sl * 10;
  for (let j = 0; j < 10; j++) {
    const m = G1_MOVES[j], f = (m / 3) | 0;
    if (f === lf || (lf >= 0 && f === lf - 3)) continue;
    p2Path[depth] = m;
    const res = p2Dfs(cpMove[cb + j], udepMove[eb + j], slepMove[sb + j], rem - 1, f, depth + 1, maxNodes);
    if (res !== null || p2Nodes > maxNodes) return res;
  }
  return null;
}

function solveP2Bounded(cp, ep, sl, maxD2, lf, maxNodes) {
  if (maxD2 < 0) return null;
  const h1 = p2CpSl[cp * 24 + sl];
  if (h1 > maxD2) return null;
  const h2 = p2EpSl[ep * 24 + sl];
  if (h2 > maxD2) return null;
  const d0 = g1Lookup(cp, ep, sl);
  if (d0 >= 0) return d0 <= maxD2 ? g1Reconstruct(cp, ep, sl, d0) : null;
  if (maxD2 <= G1_DEPTH) return null;
  p2Nodes = 0;
  for (let lim = Math.max(G1_DEPTH + 1, h1 > h2 ? h1 : h2); lim <= maxD2; lim++) {
    const res = p2Dfs(cp, ep, sl, lim, lf, 0, maxNodes);
    if (res !== null || p2Nodes > maxNodes) return res;
  }
  return null;
}

function unmapViewSol(p1, p1Len, p2, bRev, bLen, ax, inv) {
  const axOff = (ax === 0 ? 0 : 3 - ax) * 18, raw = [];
  for (let i = 0; i < p1Len; i++) raw.push(AXIS_MOVE[axOff + p1[i]]);
  for (let i = 0; i < p2.length; i++) raw.push(AXIS_MOVE[axOff + p2[i]]);
  for (let i = bLen - 1; i >= 0; i--) raw.push(AXIS_MOVE[axOff + bRev[i]]);
  if (inv === 1) { raw.reverse(); for (let i = 0; i < raw.length; i++) raw[i] = invMove(raw[i]); }
  return simplifyMoves(raw);
}

let curSt, curV, curAx = 0, curInv = 0, curBLen = 0, curBIdx = 0, curForcePly = -1;
let curMaxD1 = 24, curD1Min = 0, curD1Max = 8, curBTarget = 0;
let gNodes = 0, gNodeLimit = 0, gNextChk = 131072, gAbort = false;

function checkEmergency() {
  gNextChk = gNodes + 131072;
  if (performance.now() - T_START >= EMERGENCY_MS) { gAbort = true; gNodeLimit = 0; return true; }
  return false;
}

function recordCandidate(st, sol) {
  if (sol.length >= st.bestLen) return;
  let c = new Uint8Array(st.orig), t = new Uint8Array(40);
  for (let i = 0; i < sol.length; i++) { mulCubie(c, MOVE_CUBE[sol[i]], t); const sw = c; c = t; t = sw; }
  if (!isSolvedCubie(c)) throw new Error('Invalid candidate');
  st.best = sol; st.bestLen = sol.length; curMaxD1 = st.bestLen - 1 - curBLen;
}

const g1TmpA = new Uint8Array(40), g1TmpB = new Uint8Array(40), g1TmpM2 = new Uint8Array(40);
const p1Path = new Uint8Array(16), bRevStack = new Uint8Array(8), bCubieStack = new Uint8Array(320);

function checkG1Leaf(len, cp1, lf, tm) {
  const bLen = curBLen, tot = bLen + len;
  const autoPly = curForcePly >= 0 ? curForcePly : (tot <= 8 ? 3 : tot === 9 ? 2 : tot === 10 ? 1 : 0);
  let maxD2 = Math.min(curSt.bestLen - 1 - tot, G1_DEPTH + autoPly);
  if (maxD2 < 0) return;

  const ok1 = (tm & 1) !== 0 && p2CpMin[cp1] <= maxD2;
  const cp2 = (tm & 2) !== 0 ? curLeftM2[cp1] : 0;
  const ok2 = (tm & 2) !== 0 && p2CpMin[cp2] <= maxD2;
  if (!ok1 && !ok2) return;

  let eSrc = curV, eDst = g1TmpA;
  for (let k = 0; k < len; k++) {
    const M = MOVE_CUBE[p1Path[k]];
    for (let i = 16; i < 28; i++) eDst[i] = eSrc[16 + M[i]];
    eSrc = eDst; eDst = eSrc === g1TmpA ? g1TmpB : g1TmpA;
  }

  const p2Lim = autoPly === 0 ? 0 : autoPly === 1 ? 12 : autoPly === 2 ? 120 : 600;
  if (ok1) {
    const sl1 = getSlEP(eSrc);
    if (p2CpSl[cp1 * 24 + sl1] <= maxD2) {
      const ep1 = getPerm8(eSrc, 16);
      if (p2EpSl[ep1 * 24 + sl1] <= maxD2) {
        const p2 = solveP2Bounded(cp1, ep1, sl1, maxD2, len > 0 ? lf : -1, p2Lim);
        if (p2 !== null) {
          recordCandidate(curSt, unmapViewSol(p1Path, len, p2, bRevStack, bLen, curAx, curInv));
          maxD2 = Math.min(curSt.bestLen - 1 - tot, G1_DEPTH + autoPly);
        }
      }
    }
  }
  if (ok2 && maxD2 >= 0) {
    const b0 = bRevStack[bLen - 1], M2 = MOVE_CUBE[b0 + 1];
    for (let i = 16; i < 28; i++) g1TmpM2[i] = M2[16 + eSrc[i]];
    const sl2 = getSlEP(g1TmpM2);
    if (p2CpSl[cp2 * 24 + sl2] <= maxD2) {
      const ep2 = getPerm8(g1TmpM2, 16);
      if (p2EpSl[ep2 * 24 + sl2] <= maxD2) {
        const p2 = solveP2Bounded(cp2, ep2, sl2, maxD2, len > 0 ? lf : -1, p2Lim);
        if (p2 !== null) {
          bRevStack[bLen - 1] = b0 + 2;
          recordCandidate(curSt, unmapViewSol(p1Path, len, p2, bRevStack, bLen, curAx, curInv));
          bRevStack[bLen - 1] = b0;
        }
      }
    }
  }
}

function p1Root(cls, si, twSym, cp, d1, tm) {
  const maxD2 = curMaxD1 - d1;
  if (maxD2 < 0) return;
  if (maxD2 <= 4 && d1 >= 1 && d1 <= (maxD2 <= 3 ? 7 : 6)) {
    const tbl = cornerG1[maxD2 < 2 ? 0 : maxD2 - 2], twB = twSym << 4, relB = si << 4;
    if (tm & 1) {
      const pk1 = cpRawToSym[cp], i1 = (pk1 >> 4) + twistConj[twB | SYM_CONJ_REL[relB | (pk1 & 15)]];
      if (((tbl[i1 >> 1] >> ((i1 & 1) << 2)) & 15) > d1) { tm &= 2; if (tm === 0) return; }
    }
    if (tm === 2) {
      const pk2 = cpRawToSym[curLeftM2[cp]], i2 = (pk2 >> 4) + twistConj[twB | SYM_CONJ_REL[relB | (pk2 & 15)]];
      if (((tbl[i2 >> 1] >> ((i2 & 1) << 2)) & 15) > d1) return;
    }
  }
  p1Dfs(cls, si, twSym, cp, d1, 6, 0, tm);
}

function p1Dfs(fCls, fSym, twSym, cp, rem, lf, depth, tm) {
  if (rem === 0) {
    if (fCls === 0 && twSym === 0) checkG1Leaf(depth, cp, lf < 6 ? lf : -1, tm);
    return;
  }

  let maxD2 = curMaxD1 - depth - rem;
  if (maxD2 < 0) return;

  const fBase = fCls * 18, twBase = twSym * 18, rem1 = rem - 1;
  if (rem1 === 0) {
    gNodes++;
    const cpBase = cp * 18, vOff = lf * 8, smOff = (fSym * 7 + lf) * 8, vLen = NON_G1_LEN[lf];
    for (let i = 0; i < vLen; i++) {
      const sm = SYM_NG1_SM[smOff + i];
      if (twistMove[twBase + sm] !== 0) continue;
      if ((fsSymMove[fBase + sm] >> 4) !== 0) continue;
      const m = NON_G1_VALID[vOff + i];
      p1Path[depth] = m;
      checkG1Leaf(depth + 1, cpMove18[cpBase + m], MOVE_FACE[m], tm);
      if (depth + 1 > curMaxD1) return;
    }
    return;
  }

  if ((gNodes += 2) > gNodeLimit || (gNodes >= gNextChk && checkEmergency())) return;
  const cpBase = cp * 18, vOff = lf * 18, smOff = (fSym * 7 + lf) * 18, vLen = VALID_LEN[lf];

  if (rem1 <= 5) {
    let savedMax = curMaxD1, cgTbl = maxD2 <= 4 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null;
    const relB = fSym << 4;
    for (let i = 0; i < vLen; i++) {
      const sm = SYM_VAL_SM[smOff + i], nTw0 = twistMove[twBase + sm];
      if (twistDist[nTw0 >> 4] > rem1) continue;
      const nFs = fsSymMove[fBase + sm], nCls = nFs >> 4;
      if (fsSymDist[nCls] > rem1) continue;
      const ds = nFs & 15, nTw = twistConj[nTw0 | ds];
      if (rem1 >= 4) {
        const h = Math.imul(nCls * 2187 + nTw, 0x9e3779b1);
        const bm = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
        if (rem1 === 4 ? (p1Bloom4[h >>> 22] & bm) !== bm : (p1Bloom5[h >>> 19] & bm) !== bm) continue;
      }
      if (nCls === 0 && nTw === 0) continue;
      const m = VALID_MOVES[vOff + i], ncp = cpMove18[cpBase + m];
      let ctm = tm;
      if (cgTbl !== null) {
        if (ctm & 1) {
          const pk1 = cpRawToSym[ncp], i1 = (pk1 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk1 & 15)]];
          if (((cgTbl[i1 >> 1] >> ((i1 & 1) << 2)) & 15) > rem1) { ctm &= 2; if (ctm === 0) continue; }
        }
        if (ctm === 2) {
          const pk2 = cpRawToSym[curLeftM2[ncp]], i2 = (pk2 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk2 & 15)]];
          if (((cgTbl[i2 >> 1] >> ((i2 & 1) << 2)) & 15) > rem1) continue;
        }
      }
      p1Path[depth] = m;
      p1Dfs(nCls, SYM_MUL[(ds << 4) | fSym], nTw, ncp, rem1, MOVE_FACE[m], depth + 1, ctm);
      if (gNodes > gNodeLimit || depth + rem > curMaxD1) return;
      if (curMaxD1 !== savedMax) { savedMax = curMaxD1; maxD2 = savedMax - depth - rem; cgTbl = maxD2 <= 4 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null; }
    }
    return;
  }

  if (rem1 === 6) {
    let savedMax = curMaxD1, cgTbl = maxD2 <= 4 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null;
    const relB = fSym << 4;
    for (let i = 0; i < vLen; i++) {
      const sm = SYM_VAL_SM[smOff + i], nFs = fsSymMove[fBase + sm], nCls = nFs >> 4;
      if (fsSymDist[nCls] > 6) continue;
      const ds = nFs & 15, nTw0 = twistMove[twBase + sm], nTw = twistConj[nTw0 | ds];
      const h = Math.imul(nCls * 2187 + nTw, 0x9e3779b1);
      const bm = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
      if ((p1Bloom6[h >>> 16] & bm) !== bm) continue;
      if (nCls === 0 && nTw === 0) continue;
      const m = VALID_MOVES[vOff + i], ncp = cpMove18[cpBase + m];
      let ctm = tm;
      if (cgTbl !== null) {
        if (ctm & 1) {
          const pk1 = cpRawToSym[ncp], i1 = (pk1 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk1 & 15)]];
          if (((cgTbl[i1 >> 1] >> ((i1 & 1) << 2)) & 15) > 6) { ctm &= 2; if (ctm === 0) continue; }
        }
        if (ctm === 2) {
          const pk2 = cpRawToSym[curLeftM2[ncp]], i2 = (pk2 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk2 & 15)]];
          if (((cgTbl[i2 >> 1] >> ((i2 & 1) << 2)) & 15) > 6) continue;
        }
      }
      p1Path[depth] = m;
      p1Dfs(nCls, SYM_MUL[(ds << 4) | fSym], nTw, ncp, 6, MOVE_FACE[m], depth + 1, ctm);
      if (gNodes > gNodeLimit || depth + 7 > curMaxD1) return;
      if (curMaxD1 !== savedMax) { savedMax = curMaxD1; maxD2 = savedMax - depth - 7; cgTbl = maxD2 <= 4 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null; }
    }
    return;
  }

  if (rem1 === 7) {
    let savedMax = curMaxD1, cgTbl = maxD2 <= 3 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null;
    const relB = fSym << 4;
    for (let i = 0; i < vLen; i++) {
      const sm = SYM_VAL_SM[smOff + i], nFs = fsSymMove[fBase + sm], nCls = nFs >> 4;
      const ds = nFs & 15, nTw0 = twistMove[twBase + sm], nTw = twistConj[nTw0 | ds];
      const h = Math.imul(nCls * 2187 + nTw, 0x9e3779b1);
      const bm = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
      if ((p1Bloom7[h >>> 13] & bm) !== bm) continue;
      if (nCls === 0 && nTw === 0) continue;
      const m = VALID_MOVES[vOff + i], ncp = cpMove18[cpBase + m];
      let ctm = tm;
      if (cgTbl !== null) {
        if (ctm & 1) {
          const pk1 = cpRawToSym[ncp], i1 = (pk1 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk1 & 15)]];
          if (((cgTbl[i1 >> 1] >> ((i1 & 1) << 2)) & 15) > 7) { ctm &= 2; if (ctm === 0) continue; }
        }
        if (ctm === 2) {
          const pk2 = cpRawToSym[curLeftM2[ncp]], i2 = (pk2 >> 4) + twistConj[nTw0 | SYM_CONJ_REL[relB | (pk2 & 15)]];
          if (((cgTbl[i2 >> 1] >> ((i2 & 1) << 2)) & 15) > 7) continue;
        }
      }
      p1Path[depth] = m;
      p1Dfs(nCls, SYM_MUL[(ds << 4) | fSym], nTw, ncp, 7, MOVE_FACE[m], depth + 1, ctm);
      if (gNodes > gNodeLimit || depth + 8 > curMaxD1) return;
      if (curMaxD1 !== savedMax) { savedMax = curMaxD1; maxD2 = savedMax - depth - 8; cgTbl = maxD2 <= 3 ? cornerG1[maxD2 < 2 ? 0 : maxD2 - 2] : null; }
    }
    return;
  }

  if (rem1 === 8) {
    for (let i = 0; i < vLen; i++) {
      const sm = SYM_VAL_SM[smOff + i], nFs = fsSymMove[fBase + sm], nCls = nFs >> 4;
      const ds = nFs & 15, nTw = twistConj[twistMove[twBase + sm] | ds];
      const idx = nCls * 2187 + nTw;
      if ((p1Le8[idx >>> 5] & (1 << idx)) === 0) continue;
      if (nCls === 0 && nTw === 0) continue;
      const m = VALID_MOVES[vOff + i];
      p1Path[depth] = m;
      p1Dfs(nCls, SYM_MUL[(ds << 4) | fSym], nTw, cpMove18[cpBase + m], 8, MOVE_FACE[m], depth + 1, tm);
      if (gNodes > gNodeLimit || depth + 9 > curMaxD1) return;
    }
    return;
  }

  for (let i = 0; i < vLen; i++) {
    const sm = SYM_VAL_SM[smOff + i], nFs = fsSymMove[fBase + sm], nCls = nFs >> 4;
    const ds = nFs & 15, nTw = twistConj[twistMove[twBase + sm] | ds];
    if (nCls === 0 && nTw === 0) continue;
    const m = VALID_MOVES[vOff + i];
    p1Path[depth] = m;
    p1Dfs(nCls, SYM_MUL[(ds << 4) | fSym], nTw, cpMove18[cpBase + m], rem1, MOVE_FACE[m], depth + 1, tm);
    if (gNodes > gNodeLimit || depth + rem > curMaxD1) return;
  }
}

function solveFallback(st) {
  if (isSolvedCubie(st.orig)) { st.best = []; st.bestLen = 0; return; }
  const saved = gNodeLimit;
  gNodeLimit = gNodes + 300000;
  curSt = st; curBLen = 0; curBIdx = 0; curForcePly = 12; curMaxD1 = st.bestLen - 1;
  for (let d1 = 0; d1 <= 12 && st.best === null; d1++) {
    for (let v = 0; v < 6 && st.best === null; v++) {
      const V = st.views[v];
      curV = V; curAx = v % 3; curInv = (v / 3) | 0;
      const pk = fsRawToSym[(getSlice(V) << 11) | getFlip(V)], cls = pk >> 4, si = pk & 15, tw = getTwist(V);
      const twSym = twistConj[(tw << 4) | si];
      if (getP1Idx(cls * 2187 + twSym) > d1) continue;
      p1Root(cls, si, twSym, getPerm8(V, 0), d1, 1);
    }
  }
  gNodeLimit = saved;
}

function leftMulMove(m, src, dst) {
  const M = MOVE_CUBE[m];
  for (let i = 0; i < 8; i++) {
    const f = bCubieStack[src + i], o = M[8 + f] + bCubieStack[src + 8 + i];
    bCubieStack[dst + i] = M[f];
    bCubieStack[dst + 8 + i] = o >= 3 ? o - 3 : o;
  }
  for (let i = 0; i < 12; i++) {
    const f = bCubieStack[src + 16 + i];
    bCubieStack[dst + 16 + i] = M[16 + f];
    bCubieStack[dst + 28 + i] = M[28 + f] ^ bCubieStack[src + 28 + i];
  }
}

// 4 CW non-G1 moves at B[0]: m' = m2 * m shares identical P1 and is checked as twin in checkG1Leaf.
const NON_G1_CW = [3, 6, 12, 15];
const bViews = Array.from({ length: 8 }, (_, i) => bCubieStack.subarray(i * 40, i * 40 + 40));
const ePos = new Uint8Array(12), cPos = new Uint8Array(8);
const FBIT = new Uint16Array([1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1, 0]);
const POW3 = [729, 243, 81, 27, 9, 3, 1, 0];
const TW_DEL = new Int16Array(48);
for (let d = 1; d <= 2; d++) for (let s = 0; s < 8; s++) for (let o = 0; o < 3; o++) {
  TW_DEL[(d - 1) * 24 + s * 3 + o] = (((o + d) % 3) - o) * POW3[s];
}
const B_EDGES = [0, 4, 8, 11, 1, 5, 8, 9, 2, 6, 9, 10, 3, 7, 10, 11];
const B_CORNS = [0, 3, 4, 7, 0, 1, 4, 5, 1, 2, 5, 6, 2, 3, 6, 7];
const B_CDEL = [24, 0, 0, 24, 0, 24, 24, 0, 0, 24, 24, 0, 0, 24, 24, 0];

function dfsB(bCur, lf, cp) {
  if (gNodes > gNodeLimit || curD1Min > curMaxD1) return;
  const src = bCur * 40, dst = src + 40;
  if (bCur + 1 === curBTarget) {
    let bm0 = 0, fl0 = 0;
    for (let i = 0; i < 12; i++) {
      const p = bCubieStack[src + 16 + i];
      ePos[p] = i;
      if (p >= 8) bm0 |= 1 << i;
      if (i < 11) fl0 = (fl0 << 1) | bCubieStack[src + 28 + i];
    }
    let tw0 = 0;
    for (let i = 0; i < 8; i++) {
      cPos[bCubieStack[src + i]] = i;
      if (i < 7) tw0 = tw0 * 3 + bCubieStack[src + 8 + i];
    }
    for (let idx = 0; idx < 4; idx++) {
      const m = NON_G1_CW[idx], f = MOVE_FACE[m];
      if (lf < 6 && (f === lf || f === lf - 3)) continue;
      gNodes += curD1Max === 7 ? 1 : 2;
      if (gNodes >= gNextChk && checkEmergency()) return;
      const o4 = idx << 2;
      const e0 = ePos[B_EDGES[o4]], e1 = ePos[B_EDGES[o4 + 1]], e2 = ePos[B_EDGES[o4 + 2]], e3 = ePos[B_EDGES[o4 + 3]];
      const bm = bm0 ^ (1 << e0) ^ (1 << e1) ^ (1 << e2) ^ (1 << e3);
      const fl = (idx & 1) ? (fl0 ^ FBIT[e0] ^ FBIT[e1] ^ FBIT[e2] ^ FBIT[e3]) : fl0;
      const pk = fsRawToSym[(maskToSl[bm] << 11) | fl], cls = pk >> 4, si = pk & 15;
      const c0 = cPos[B_CORNS[o4]], c1 = cPos[B_CORNS[o4 + 1]], c2 = cPos[B_CORNS[o4 + 2]], c3 = cPos[B_CORNS[o4 + 3]];
      const tw = tw0
        + TW_DEL[B_CDEL[o4] + c0 * 3 + bCubieStack[src + 8 + c0]]
        + TW_DEL[B_CDEL[o4 + 1] + c1 * 3 + bCubieStack[src + 8 + c1]]
        + TW_DEL[B_CDEL[o4 + 2] + c2 * 3 + bCubieStack[src + 8 + c2]]
        + TW_DEL[B_CDEL[o4 + 3] + c3 * 3 + bCubieStack[src + 8 + c3]];
      const twSym = twistConj[(tw << 4) | si];
      let startD = curD1Min;
      if (curD1Max === 7) {
        const h = Math.imul(cls * 2187 + twSym, 0x9e3779b1);
        const bmask = (1 << h) | (1 << (h >>> 5)) | (1 << (h >>> 10));
        if ((p1Bloom7[h >>> 13] & bmask) !== bmask) continue;
        if ((p1Bloom6[h >>> 16] & bmask) !== bmask && startD < 7) startD = 7;
      } else if (curD1Min <= 8) {
        const h = getP1Idx(cls * 2187 + twSym);
        if (h > curD1Max) continue;
        if (h > startD) startD = h;
      }
      const endD = curD1Max < curMaxD1 ? curD1Max : curMaxD1;
      if (startD > endD) continue;
      const M = MOVE_CUBE[m];
      for (let i = 0; i < 12; i++) bCubieStack[dst + 16 + i] = M[16 + bCubieStack[src + 16 + i]];
      bRevStack[bCur] = m;
      curV = bViews[bCur + 1];
      curBIdx = idx; curLeftM2 = CP_LEFT_M2[idx];
      const cp0 = cpLeft18[m * 40320 + cp];
      for (let d1 = startD; d1 <= endD; d1++) {
        if (d1 > curMaxD1) break;
        p1Root(cls, si, twSym, cp0, d1, 3);
        if (gNodes > gNodeLimit) return;
      }
    }
    return;
  }
  const vOff = lf * 18, vLen = VALID_LEN[lf];
  for (let i = 0; i < vLen; i++) {
    const m = VALID_MOVES[vOff + i];
    leftMulMove(m, src, dst);
    bRevStack[bCur] = m;
    dfsB(bCur + 1, MOVE_FACE[m], cpLeft18[m * 40320 + cp]);
    if (gNodes > gNodeLimit) return;
  }
}

function runViewShell(st, v, bTarget, d1Min, d1Max) {
  curSt = st; curAx = v % 3; curInv = (v / 3) | 0;
  curBLen = bTarget; curBTarget = bTarget; curD1Min = d1Min; curD1Max = d1Max;
  curForcePly = -1; curMaxD1 = st.bestLen - 1 - bTarget;
  if (d1Min > curMaxD1) return;
  if (bTarget === 0) {
    const V = st.views[v];
    curV = V; curBIdx = 0;
    const pk = fsRawToSym[(getSlice(V) << 11) | getFlip(V)], cls = pk >> 4, si = pk & 15, twSym = twistConj[(getTwist(V) << 4) | si];
    const h = getP1Idx(cls * 2187 + twSym);
    if (h > d1Max) return;
    const cp0 = getPerm8(V, 0), startD = h > d1Min ? h : d1Min, endD = d1Max < curMaxD1 ? d1Max : curMaxD1;
    for (let d1 = startD; d1 <= endD; d1++) {
      if (d1 > curMaxD1) break;
      p1Root(cls, si, twSym, cp0, d1, 1);
      if (gNodes > gNodeLimit) return;
    }
    return;
  }
  bCubieStack.set(st.views[v], 0);
  dfsB(0, 6, getPerm8(st.views[v], 0));
}

// [b, d1Min, d1Max, perViewCap] ordered by increasing (b + d1) and measured yield/ms
const SHELLS = [
  [0,0,8,2e6],[0,9,9,2e6],[1,1,8,2e6],[2,2,8,2e6],[0,10,10,2e6],[1,9,9,2e6],[3,3,8,2e6],[0,11,11,4e6],[1,10,10,4e6],[2,9,9,4e6],
  [1,11,11,4e6],[2,10,10,4e6],[3,9,9,4e6],[4,4,8,4e6],[0,12,12,4e6],
  [1,12,12,20e6],[4,9,9,20e6],[3,10,10,20e6],[2,11,11,20e6],[5,5,8,20e6],[0,13,13,20e6],
  [1,13,13,60e6],[2,12,12,60e6],[6,6,7,24e6],[3,11,11,60e6],[4,10,10,60e6],[5,9,9,60e6],[0,14,14,60e6],[6,8,8,60e6],
  [1,14,14,60e6],[2,13,13,60e6],[3,12,12,60e6],[4,11,11,60e6],[5,10,10,60e6],
];

function execView(st, si, v, globalMax) {
  const [b, d1Min, d1Max, cap] = SHELLS[si];
  gNodeLimit = Math.min(globalMax, gNodes + cap);
  runViewShell(st, v, b, d1Min, d1Max);
}

function solveAll(cubes) {
  gNodes = 0;
  const states = cubes.map((orig) => {
    const inv = invCubie(orig);
    return { orig, views: [orig, conjAxis(1, orig), conjAxis(2, orig), inv, conjAxis(1, inv), conjAxis(2, inv)], best: null, bestLen: 25 };
  });

  // 0. Anytime guarantee: fast valid solution on every cube before any deep search
  gNextChk = 0x3fffffff;
  for (const st of states) solveFallback(st);

  // 1. Rounds A & B (b + d1 <= 12) shell-major so anytime quality improves evenly across all cubes
  gNextChk = 131072;
  for (let si = 0; si < 15 && !gAbort; si++) {
    if (si === 10 && performance.now() - T_START >= COARSE_MS) return states.map((s) => s.best ?? []);
    for (const st of states) {
      if (gAbort || st.bestLen <= (si < 10 ? 14 : 15)) continue;
      for (let v = 0; v < 6 && !gAbort; v++) execView(st, si, v, 0x3fffffff);
    }
  }

  // 2. Deterministic weighted node budget over Rounds C, D, E (coarse round-boundary guard + 55s last-resort node guard)
  const BUDGET = 136_000_000;
  const COARSE_STEP = (BUDGET / 6) | 0;
  gNodes = 0; gNextChk = 131072;
  const totalSteps = SHELLS.length * 6;
  const nextStep = new Int32Array(states.length).fill(15 * 6);
  let nextCoarse = COARSE_STEP;
  while (gNodes < BUDGET && !gAbort) {
    if (gNodes >= nextCoarse) {
      while (gNodes >= nextCoarse) nextCoarse += COARSE_STEP;
      if (performance.now() - T_START >= COARSE_MS) break;
    }
    let pick = -1, bestPrio = -1e9;
    for (let i = 0; i < states.length; i++) {
      const ns = nextStep[i], len = states[i].bestLen;
      if (ns >= totalSteps || len <= 15) continue;
      const si = (ns / 6) | 0;
      if (si >= 29 && len <= 17) continue;
      const tier = si <= 20 ? (len >= 19 ? 12000 : len === 18 ? 11000 : len === 17 ? 9000 : 6000)
        : si <= 23 ? (len >= 19 ? 10500 : len === 18 ? 9500 : len === 17 ? 6000 : 3500)
        : si <= 26 ? (len >= 19 ? 9500 : len === 18 ? 8500 : len === 17 ? 5200 : 2500)
        : si <= 28 ? (len >= 19 ? 9200 : len === 18 ? 7800 : len === 17 ? 4500 : 2000)
        : (len >= 19 ? 6500 : 3500);
      const prio = tier - ns;
      if (prio > bestPrio) { bestPrio = prio; pick = i; }
    }
    if (pick === -1) break;
    const step = nextStep[pick]++;
    execView(states[pick], (step / 6) | 0, step % 6, BUDGET);
  }
  return states.map((s) => s.best ?? []);
}

const I = process.env.MAKEFUN_INPUT_DIR || '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR || '/output';
initTables();
const ids = readdirSync(I).sort();
const sols = solveAll(ids.map((id) => parseFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim())));
for (let i = 0; i < ids.length; i++) {
  mkdirSync(join(O, ids[i]), { recursive: true });
  writeFileSync(join(O, ids[i], 'solution.txt'), sols[i].map(moveName).join(' ') + '\n');
}
