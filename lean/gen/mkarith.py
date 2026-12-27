#!/usr/bin/env python3
"""Lean files for the exact certificate of the 238 bound: Q9/Arith238.lean (the local gap) and Q9/Batch/*.lean
(the kernel checks that the gap is >= 0 for every admissible profile). Also checks in Python that the Lean gap
equals the certificate's column sums on every profile."""
import json, sys, math
from collections import Counter
sys.path.insert(0, '../../upper')
import lp240
lp240.EMAX = 1
far = json.load(open('../../upper/farkas_240.json')); y = dict(zip(far['rows'], far['y']))
R = json.load(open('../rules_238.json'))
assert far['rules'] == [r['name'] for r in R]
spec = json.load(open('../../upper/bounds/s240_238edges/spec238.json'))
def parse(s):
    r, K, e, q, t = s.split('|'); return (int(r), tuple(int(x) for x in K.split(',')) if K else (), int(e), int(q), int(t))

# ---- rules as data ----
rules = []
for i, r in enumerate(R):
    nm = r['name']
    if nm.startswith('host'):
        k = int(nm[4]); P = [parse(p) for p in nm.split(':', 1)[1].split(';')]
        h = [h for h in spec['host'] if h['k'] == k and sorted(h['P']) == sorted(p for p in nm.split(':', 1)[1].split(';'))][0]
        C = {parse(a): c for a, c in h['caps'].items()}
        D = sorted(set(p[0] for p in P))
        rules.append(('host', k, P, C, D))
    else:
        k, rest = nm.split('|', 1); k = int(k); p = parse(rest)
        cap = [c for kk, pp, c in spec['star'] if kk == k and pp == rest][0]
        n = p[1].count(k)
        rules.append(('star', k, p, n, cap))
def rule_val(rule, prof):
    r, K, e, q, t = prof
    if rule[0] == 'star':
        _, k, p, n, cap = rule
        return (n if prof == p else 0) - (cap if r == k else 0)
    _, k, P, C, D = rule
    cnt = K.count(k) if prof in P else 0
    cap = C.get(prof, sum(K.count(d) for d in D))
    return cnt - (cap if r == k else 0)
for i, r in enumerate(R):          # the rule functions match the JSON ones
    f = eval(r['f'])
    for p in lp240.profiles(): assert f(*p) == rule_val(rules[i], p), (i, p)

def gap_py(prof):
    r, K, e, q, t = prof; n = Counter(K)
    A = int((r, e, q, t) == (2, 0, 1, 0)); u = int((r, e, q, t) == (2, 0, 1, 1)); z = int((r, e, q, t) == (2, 1, 0, 1))
    b = u * int(K == (3, 3))
    G1 = b - (min(t, n[3] // 2) if r >= 7 else 0)
    G5 = (u + z) * int(n[2] > 0) - int(r == 2 and t == 1 and n[2] > 0 and max(K) >= 7)
    h = r - n[1]
    def lower(rr, k):
        nk = n[k]; o = h - nk
        if nk == 0 or k == 1: return 0
        return max(max(0, t - o * (o - 1) // 2), max(2 * t - o * (h - 1), nk * max(0, rr + k - 10)))
    def upper(rr, k):
        nk = n[k]
        if nk == 0 or k == 1: return 0
        return min(min(2 * t, nk * (h - 1)), min(nk * (k - 1), t + nk * (nk - 1) // 2))
    def cut(a, bb): return (lower(r, bb) if r == a else 0) - (upper(r, a) if r == bb else 0)
    edge = sum((y[f'eq:bal{min(r,k)},{max(r,k)}'] * (1 if r < k else -1)) for k in K if k != r)
    g = (y['eq:count'] + y['eq:r'] * r + y['eq:e'] * e + y['eq:q'] * q + y['eq:M'] * ((r - 2) * (r - 3) - t) + edge
         + y['le:A2'] * A + y['le:G1'] * G1 + y['le:G5'] * G5 + y['le:J2,6'] * cut(2, 6) + y['le:J3,9'] * cut(3, 9)
         + sum(y[f'le:X{i}'] * rule_val(rules[i], prof) for i in range(len(rules))))
    return g
for nm in ['le:G2', 'le:G3', 'le:G4', 'le:J3,2', 'le:J7,5', 'le:J8,3', 'le:pure2']: assert y[nm] == 0, nm
P = lp240.profiles(); RW = [lp240.rows(p) for p in P]
for i, rr in enumerate(R):
    f = eval(rr['f'])
    for d, p in zip(RW, P):
        v = f(*p)
        if v: d[f'le:X{i}'] = v
mn = None
for d, p in zip(RW, P):
    cs = sum(y.get(k, 0) * v for k, v in d.items())
    g = gap_py(p); assert g == cs, (p, g, cs); mn = g if mn is None else min(mn, g)
print('gap matches the certificate on', len(P), 'profiles; min', mn)
yb = (y['eq:count'] * 272 + y['eq:r'] * 766 + y['eq:e'] * 16 + y['eq:q'] * 238 + y['eq:M'] * 196 + y['le:A2'] * 2)
assert yb == far['yb'] < 0, (yb, far['yb'])

# ---- Lean ----
def L(xs): return '[' + ','.join(map(str, xs)) + ']'
def lprof(p): return f'({p[0]}, {L(p[1])}, {p[2]}, {p[3]}, {p[4]})'
out = []
out.append('''module

public import Snake240Arithmetic

@[expose] public section

/-!
# The exact certificate for 238 edges

`gap238 r K e q t` is the certificate's weighted sum of all rows at one vertex outside the snake with profile
`(r, K, e, q, t)`: the moments, the edge balance, the counts A, G1, G5, two interval cuts and our nine local rules.
`gap238_of_root_batch` turns the kernel checks of `Q9.Batch` into `0 ≤ gap238` for every admissible profile.
The numbers come from `upper/farkas_240.json` (`gen/mkarith.py`).
-/
namespace Q9.A238
open Snake240

abbrev Pf := Nat × List Nat × Int × Int × Int

def profEq (r : Nat) (K : List Nat) (e q t : Int) (p : Pf) : Bool :=
  r == p.1 && K == p.2.1 && e == p.2.2.1 && q == p.2.2.2.1 && t == p.2.2.2.2

/-- A star rule: at most `c` outside neighbours with profile `p` around a vertex with `k` outside neighbours;
`n` is the number of `k` in `p`'s list. -/
def starT (k : Nat) (p : Pf) (n c : Int) (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  (if profEq r K e q t p then n else 0) - (if r == k then c else 0)

/-- A host rule: around a vertex with `k` outside neighbours, at most `cap` outside neighbours have a profile in
`P`; `cap` is the proved capacity from `C`, or else the number of outside neighbours whose degree is in `D`. -/
def hostT (k : Nat) (P : List Pf) (C : List (Pf × Int)) (D : List Nat) (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  (if P.any (profEq r K e q t) then count K k else 0) -
    (if r == k then (match C.find? (fun c => profEq r K e q t c.1) with
      | some c => c.2
      | none => (D.map (count K)).sum) else 0)
''')
# edge weights
cases = []
for a in range(1, 10):
    for b in range(a + 1, 10):
        w = y.get(f'eq:bal{a},{b}', 0)
        if w: cases.append(f'    | {a},{b} => {w}')
out.append('def edgeW (r k : Nat) : Int :=\n  let a := min r k\n  let b := max r k\n  let w : Int := match a, b with\n'
           + '\n'.join(cases) + '\n    | _, _ => 0\n  if r < k then w else if k < r then -w else 0\n')
for i, rule in enumerate(rules):
    if rule[0] == 'star':
        _, k, p, n, cap = rule
        out.append(f'def X{i} : Nat → List Nat → Int → Int → Int → Int := starT {k} {lprof(p)} {n} {cap}\n')
    else:
        _, k, Pl, C, D = rule
        out.append(f'def P{i} : List Pf := [{", ".join(lprof(p) for p in Pl)}]\n')
        out.append(f'def C{i} : List (Pf × Int) := [{", ".join(f"({lprof(p)}, {c})" for p, c in C.items())}]\n')
        out.append(f'def D{i} : List Nat := {L(D)}\n')
        out.append(f'def X{i} : Nat → List Nat → Int → Int → Int → Int := hostT {k} P{i} C{i} D{i}\n')
terms = ' +\n    '.join(f'({y[f"le:X{i}"]}) * X{i} r K e q t' for i in range(len(rules)))
out.append(f'''def gap238 (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  let R := Int.ofNat r
  let A := flag (r == 2 && e == 0 && q == 1 && t == 0)
  let u := flag (r == 2 && e == 0 && q == 1 && t == 1)
  let z := flag (r == 2 && e == 1 && q == 0 && t == 1)
  let b := u * flag (K == [3,3])
  let n2 := count K 2
  let n3 := count K 3
  let G1 := b - (if r ≥ 7 then min t (n3/2) else 0)
  let G5 := (u+z)*flag (decide (n2 > 0)) - flag (r == 2 && t == 1 && decide (n2 > 0) && K.any (fun k => decide (k ≥ 7)))
  ({y['eq:count']}) + ({y['eq:r']})*R + ({y['eq:e']})*e + ({y['eq:q']})*q + ({y['eq:M']})*((R-2)*(R-3)-t) +
    (K.map (edgeW r)).sum + ({y['le:A2']})*A + ({y['le:G1']})*G1 + ({y['le:G5']})*G5 +
    ({y['le:J2,6']})*cut r 2 6 K t + ({y['le:J3,9']})*cut r 3 9 K t +
    {terms}
''')
out.append(open('arith_tail.lean.in').read())
open('../Q9/Arith238.lean', 'w').write('\n'.join(out))

# ---- batches ----
def nms(m, low): return math.comb(m + 9 - low, m)
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 40
leaves, steps = [], []
def nm(r, pre, rem, low): return f'b{r}_' + ('_'.join(map(str, pre)) if pre else 'root')
def plan(r, pre, rem, low):
    if rem == 0 or nms(rem, low) <= LIMIT:
        leaves.append((r, pre, rem, low)); return
    for i in range(10 - low): plan(r, pre + [low + i], rem - 1, low + i)
    steps.append((r, pre, rem, low))
for r in range(1, 10): plan(r, [], r, 1)
files = {}
for (r, pre, rem, low) in leaves:
    files.setdefault(r, []).append(f'theorem {nm(r, pre, rem, low)} : batchOK238 {r} {L(pre)} {rem} {low} = true := by decide +kernel\n')
for (r, pre, rem, low) in steps:
    kids = '\n'.join(f'  · exact {nm(r, pre + [low + i], rem - 1, low + i)}' for i in range(10 - low))
    alts = ' ∨ '.join(f'i = {i}' for i in range(10 - low))
    pats = ' | '.join('rfl' for _ in range(10 - low))
    files.setdefault(r, []).append(f'''theorem {nm(r, pre, rem, low)} : batchOK238 {r} {L(pre)} {rem} {low} = true := by
  apply batchStep238
  intro i hi
  have hib := List.mem_range.mp hi
  have hc : {alts} := by omega
  rcases hc with {pats}
{kids}
''')
for r, ths in files.items():
    with open(f'../Q9/Batch/D{r}.lean', 'w') as f:
        f.write('module\n\npublic import Q9.Arith238\n\n@[expose] public section\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace Q9.A238\nopen Snake240\n\n')
        f.write('\n'.join(ths)); f.write('\nend Q9.A238\n')
print('leaves', len(leaves), 'steps', len(steps))
