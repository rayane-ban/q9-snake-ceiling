#!/usr/bin/env python3
"""Exact infeasibility certificate (Farkas) for the profile LP at s vertices with the rules in a JSON file.
Finds multipliers y (free on equalities, >= 0 on inequalities) with y.A >= 0 on every profile column and y.b < 0,
rounds them to integers, and re-checks both conditions in exact integer arithmetic over all profiles.
Writes farkas_<s>.json. Usage: farkas.py s rules.json"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, os
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, vstack, hstack, identity
sys.path.insert(0, HERE)
import lp240
s = int(sys.argv[1]); extra = json.load(open(sys.argv[2]))
lp240.EMAX = 1 if s % 2 == 0 else 2
P = lp240.profiles(); R = [lp240.rows(p) for p in P]
target = {'eq:count': 512-s, 'eq:r': 4606-16*s, 'eq:e': 16, 'eq:q': s-2, 'eq:M': 3076-12*s}
rhs_le = {'le:A2': 2, 'le:pure2': 2}
keys = sorted(set(k for d in R for k in d))
for i, rule in enumerate(extra):
    f = eval(rule['f']); key = f'le:X{i}'; keys.append(key); rhs_le[key] = rule.get('rhs', 0)
    for d, p in zip(R, P):
        v = f(*p)
        if v: d[key] = v
eq = [k for k in keys if k.startswith('eq:')]; le = [k for k in keys if k.startswith('le:')]
rowsk = eq + le; ri = {k: i for i, k in enumerate(rowsk)}
A = lil_matrix((len(rowsk), len(P)))
for j, d in enumerate(R):
    for k, v in d.items():
        if v: A[ri[k], j] = v
A = A.tocsr(); b = np.array([target.get(k, 0) if k in target else rhs_le.get(k, 0) for k in rowsk], dtype=float)
m = len(rowsk); ne = len(eq)
# variables y (m). constraints: -(A^T y) <= -eps  ; objective: minimize b.y ; bounds: eq free in [-1e4,1e4], le in [0,1e4]
eps = 1e-3
res = linprog(b, A_ub=-A.T, b_ub=-eps*np.ones(len(P)), bounds=[(-1e4, 1e4)]*ne + [(0, 1e4)]*(m-ne), method='highs')
print('dual LP:', res.message, 'objective b.y =', res.fun)
assert res.status == 0 and res.fun < 0
Aint = A.tocoo()
for scale in (10**4, 10**6, 10**8, 10**10):   # round the multipliers; retry with finer scale if rounding breaks a column
    yint = [int(round(v*scale)) for v in res.x]
    for i in range(ne, m): yint[i] = max(0, yint[i])
    colsum = [0]*len(P)
    for i, j, v in zip(Aint.row, Aint.col, Aint.data):
        assert float(v).is_integer(); colsum[j] += yint[i]*int(v)
    by = sum(yint[i]*int(b[i]) for i in range(m))
    neg = [j for j in range(len(P)) if colsum[j] < 0]
    print(f'exact (scale {scale}): profiles {len(P)}, min y.A over profiles = {min(colsum)}, y.b = {by}, columns negative: {len(neg)}')
    ok = not neg and by < 0
    if ok: break
print(f'CERTIFICATE VALID: no snake with {s} vertices' if ok else 'CERTIFICATE INVALID (rounding failed or LP feasible)')
json.dump(dict(s=s, rows=rowsk, y=yint, yb=by, min_col=min(colsum), rules=[r['name'] for r in extra]), open(os.path.join(HERE, f'farkas_{s}.json'), 'w'))
