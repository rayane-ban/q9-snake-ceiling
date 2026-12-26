// Independent exact check of the 239-edge certificate (no snake in Q9 with s = 241 vertices).
// Written separately from lp240.py / farkas.py: it rebuilds the profile set and every constraint row from the
// written specification (see PROOF239.md) and checks the Farkas multipliers in exact BigInt arithmetic.
// Usage: node check.js farkas.json spec.json   (spec: star rules [k, profile, cap] and host-capacity rules {k, P, caps})
'use strict';
const fs = require('fs');
const cert = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const spec = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const s = cert.s, N = 9, EMAX = s % 2 === 0 ? 1 : 2;   // even s: endpoints of opposite parity, so e <= 1
const C2 = (m) => (m * (m - 1)) / 2;
// Profiles removed from the column set; each is proved impossible by a SAT lemma (certs/lemmas/prof_*).
const EXCLUDED = new Set(['0||2|8|0', '1|1|0|4|0', '1|1|2|3|0', '2|1,1|0|0|0', '2|1,2|1|0|0', '2|2,2|0|0|1']);
// Star rules: a T vertex of T-degree k has at most cap T-neighbours of profile (r,K,e,q,t) (certs/k*_j*.cnf, j = cap+1).
const STAR = spec.star;
const HOST = spec.host;
const CORNER = spec.corner || [];   // owners (r=2, t=1) counted at their corner; uncomputed corner cap = min(t, n2+n3+n4)
function* multisets(r, lo) { if (r === 0) { yield []; return; } for (let k = lo; k <= N; k++) for (const rest of multisets(r - 1, k)) yield [k, ...rest]; }
const profiles = [];
for (let r = 0; r <= N; r++) for (const K of multisets(r, 1)) {
  const cnt = Array(N + 1).fill(0); K.forEach(k => cnt[k]++);
  const h = r - cnt[1];
  let slo = 0, shi = 0, ok = true;
  for (const k of K) { const lo = Math.max(0, r + k - 10), hi = k > 1 ? Math.min(h - 1, k - 1) : 0; if (lo > hi) ok = false; slo += lo; shi += hi; }
  if (!ok) continue;
  const sumK = K.reduce((a, b) => a + b, 0);
  for (let e = 0; e <= EMAX; e++) for (let q = 0; q <= (r <= 8 ? 8 - r : 0); q++) {
    const tt = 2 * (9 - r) - e - r * (10 - r) + sumK - 2 * q;     // = 2t by the local identity
    if (tt % 2 !== 0 || tt < 0 || tt > 2 * C2(h) || tt < slo || tt > shi) continue;
    const t = tt / 2, key = `${r}|${K.join(',')}|${e}|${q}|${t}`;
    if (EXCLUDED.has(key)) continue;
    profiles.push({ r, K, cnt, e, q, t, key });
  }
}
function rowsOf(p) {
  const d = {}; const add = (k, v) => { if (v) d[k] = (d[k] || 0) + v; };
  add('eq:count', 1); add('eq:r', p.r); add('eq:e', p.e); add('eq:q', p.q); add('eq:M', (p.r - 2) * (p.r - 3) - p.t);
  for (const k of p.K) if (k !== p.r) { const a = Math.min(p.r, k), b = Math.max(p.r, k); add(`eq:bal${a},${b}`, p.r === a ? 1 : -1); }
  const ret = `${p.r},${p.e},${p.q},${p.t}`;
  add('le:A2', ret === '2,0,1,0' ? 1 : 0);
  const u = ret === '2,0,1,1' ? 1 : 0, z = ret === '2,1,0,1' ? 1 : 0;
  add('le:G3', 2 * u + z - (p.r >= 7 ? Math.min(2 * p.t, p.cnt[2] + p.cnt[3] + p.cnt[4]) : 0));
  STAR.forEach(([k, prof, cap], i) => { const nk = prof.split('|')[1].split(',').filter(x => +x === k).length; add(`le:X${i}`, (p.key === prof ? nk : 0) - (p.r === k ? cap : 0)); });
  HOST.forEach((hr, i) => {
    const P = new Set(hr.P), degs = new Set(hr.P.map(x => +x.split('|')[0]));
    let v = P.has(p.key) ? p.K.filter(x => x === hr.k).length : 0;
    if (p.r === hr.k) v -= (p.key in hr.caps) ? hr.caps[p.key] : p.K.filter(x => degs.has(x)).length;
    add(`le:X${STAR.length + i}`, v);
  });
  CORNER.forEach((cr, i) => {
    let v = cr.P.includes(p.key) ? 1 : 0;
    if (p.r >= 7) v -= (p.key in cr.caps) ? cr.caps[p.key] : Math.min(p.t, p.cnt[2] + p.cnt[3] + p.cnt[4]);
    add(`le:X${STAR.length + HOST.length + i}`, v);
  });
  return d;
}
const rhs = { 'eq:count': 512 - s, 'eq:r': 4606 - 16 * s, 'eq:e': 16, 'eq:q': s - 2, 'eq:M': 3076 - 12 * s, 'le:A2': 2 };
// the certificate's rule names must be exactly our STAR list, in order
// the certificate's rules must be the spec's star rules followed by its host rules, in that order
const names = STAR.map(([k, prof]) => `${k}|${prof}`).concat(HOST.map(h => `host${h.k}:` + h.P.join(';'))).concat(CORNER.map(c => 'corner:' + c.P.join(';')));
const certNames = cert.rules.slice(); const kind = x => x.startsWith('corner') ? 2 : x.startsWith('host') ? 1 : 0; const starFirst = certNames.slice().sort((a, b) => kind(a) - kind(b));
if (JSON.stringify(starFirst) !== JSON.stringify(cert.rules)) throw new Error('certificate must list star, then host, then corner rules');
if (JSON.stringify(names) !== JSON.stringify(cert.rules)) throw new Error('rule list differs from the certificate');
const y = {}; cert.rows.forEach((k, i) => { y[k] = BigInt(cert.y[i]); });
for (const k of Object.keys(y)) if (k.startsWith('le:') && y[k] < 0n) throw new Error('negative multiplier on inequality ' + k);
const known = new Set(); let minCol = null, neg = 0;
for (const p of profiles) {
  const d = rowsOf(p); let col = 0n;
  for (const [k, v] of Object.entries(d)) { known.add(k); if (!(k in y)) { if (v !== 0) { /* row absent from certificate: multiplier 0 */ } continue; } col += y[k] * BigInt(v); }
  if (minCol === null || col < minCol) minCol = col; if (col < 0n) neg++;
}
let yb = 0n; for (const [k, v] of Object.entries(y)) { if (!known.has(k) && v !== 0n) throw new Error('multiplier on a row this checker does not know: ' + k); yb += v * BigInt(rhs[k] || 0); }
console.log(`profiles ${profiles.length}; smallest column y.A = ${minCol}; negative columns ${neg}; y.b = ${yb}`);
console.log(neg === 0 && yb < 0n ? `VALID: the constraints have no solution, so no snake in Q9 has ${s} vertices` : 'INVALID');
