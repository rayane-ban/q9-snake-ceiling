#!/usr/bin/env python3
"""Generic-n version of the local-profile LP, for calibration in Q7 and Q8 where the true maximum is known.
Families: 'base' = counting identities, local square identity, port bounds, q forest cap, t cap, no isolated
exterior vertex or exterior edge of two leaves, endpoint parity (e<=1 when s is even);
'owners' = degree-two traps and owner classes, endpoint-owner cap A<=2, owner cuts G1-G5 (thresholds n-2, n-1),
all derived in the 240 proof by arguments that do not use n=9. The Q9-only families (pure-source cap, transport
rows) are left out. Prints the largest s that the LP allows. Usage: lpgen.py n family [smin smax]"""
import sys
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def build(n, s, fam):
    owners = fam in ('owners',)
    emax = 1 if s % 2 == 0 else 2
    P, R = [], []
    for r in range(1, n+1):
        for K in combinations_with_replacement(range(1, n+1), r):
            if r == 1 and K == (1,): continue
            m = Counter(K); h = r - m[1]
            bounds = [(max(0, r+k-(n+1)), min(h-1, k-1) if k > 1 else 0) for k in K]
            if any(a > b for a, b in bounds): continue
            for e in range(emax+1):
                for q in range(max(0, n-1-r)+1):
                    tt = 2*(n-r) - e - r*(n+1-r) + sum(K) - 2*q
                    if tt % 2 or not 0 <= tt <= 2*comb(h, 2): continue
                    if not sum(a for a, b in bounds) <= tt <= sum(b for a, b in bounds): continue
                    t = tt // 2
                    if e > n - r: continue
                    d = {'count': 1, 'r': r, 'e': e, 'q': q, 'M': (r-2)*(r-3)-t}
                    for k in K:
                        if r != k:
                            a, b = min(r, k), max(r, k); key = f'bal{a},{b}'
                            d[key] = d.get(key, 0) + (1 if r == a else -1)
                    if owners:
                        if (r == 2 and e == q == 0) or (r == 2 and e == 1 and q == t == 0): continue
                        u = int((r, e, q, t) == (2, 0, 1, 1)); z = int((r, e, q, t) == (2, 1, 0, 1))
                        if (u and K not in ((2, 4), (3, 3))) or (z and K != (2, 3)): continue
                        A = int((r, e, q, t) == (2, 0, 1, 0)); b33 = u*int(K == (3, 3))
                        hi, top = n-2, n-1
                        d['G1'] = b33 - (min(t, m[3]//2) if r >= hi else 0)
                        d['G2'] = z - (min(t, m[2], 2*m[3]) if r >= top else 0)
                        d['G3'] = 2*u + z - (min(2*t, m[2]+m[3]+m[4]) if r >= hi else 0)
                        d['G4'] = 4*b33 + z - (2*m[3] if r >= hi else 0)
                        d['A2'] = A
                        c = int(r == 2 and t == 1 and m[2] > 0 and max(K) >= hi)
                        d['G5'] = (u+z)*int(m[2] > 0) - c
                    P.append((r, K, e, q, t)); R.append(d)
    C = comb(n, 2); Ntot = C * 2**(n-2); T = 2**n - s
    F3 = s-2; F2a = (s-1)*(n-1) - 2*(s-2)
    # sum r^2 via sum binom(n-r,2) = F3 + 2 F2o, F2o = F + sC - F2a - 2F3 - Ntot, and sum t = 4F; F cancels in M
    sr = n*2**n - (2*n-2)*s - 2
    sb0 = F3 + 2*(s*C - F2a - 2*F3 - Ntot)       # sum binom(n-r,2) without its 2F term
    sr2_0 = 2*sb0 + (2*n-1)*sr - n*(n-1)*T       # sum r^2 without its 4F term
    sM = sr2_0 - 5*sr + 6*T                      # sum (r-2)(r-3) - t ; the 4F terms cancel
    tgt = {'count': T, 'r': sr, 'e': 2*(n-1), 'q': s-2, 'M': sM}
    le_rhs = {'A2': 2}
    keys = sorted(set(k for d in R for k in d))
    eqk = [k for k in keys if k in tgt or k.startswith('bal')]; lek = [k for k in keys if k not in eqk]
    Ae = lil_matrix((len(eqk), len(P))); Al = lil_matrix((max(1, len(lek)), len(P)))
    ie = {k: i for i, k in enumerate(eqk)}; il = {k: i for i, k in enumerate(lek)}
    for j, d in enumerate(R):
        for k, v in d.items():
            if v:
                (Ae if k in ie else Al)[(ie if k in ie else il)[k], j] = v
    be = np.array([tgt.get(k, 0) for k in eqk]); bl = np.array([le_rhs.get(k, 0) for k in lek] or [0])
    return Ae.tocsr(), be, Al.tocsr(), bl, P

def feasible(n, s, fam):
    Ae, be, Al, bl, P = build(n, s, fam)
    res = linprog(np.zeros(len(P)), A_ub=Al, b_ub=bl, A_eq=Ae, b_eq=be, bounds=(0, None), method='highs')
    return res.status == 0

if __name__ == '__main__':
    n = int(sys.argv[1]); fam = sys.argv[2]
    lo = int(sys.argv[3]) if len(sys.argv) > 3 else 2**(n-2); hi = int(sys.argv[4]) if len(sys.argv) > 4 else 2**(n-1)+1
    best = None
    for s in range(lo, hi+1):
        if feasible(n, s, fam): best = s
    print(f'n={n} family={fam}: LP allows up to s={best} vertices, i.e. bound {best-1 if best else None} edges')
