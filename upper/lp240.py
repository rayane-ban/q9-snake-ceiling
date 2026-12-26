#!/usr/bin/env python3
"""Primal rebuild of the Fairfax-Ball S009 bound (s(9) <= 240 edges). Variables: mass x_p >= 0 of each local profile
p = (r, K, e, q, t) of an exterior vertex (T = complement of the snake S, s = |S| vertices). Profiles and every
constraint family are transcribed from their S009 verifier (verify_s009.py): profile filters, moments, directed
degree balance, owner cuts G1-G4, companion cut G5, endpoint-owner cap A <= 2, pure-source cap, transport rows J.
If the LP is infeasible at s, no snake has s vertices. Usage: lp240.py s [extra_rules.json]"""
import sys, json
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

J = {(2,6):408,(3,2):160,(3,9):86,(7,5):33,(8,3):370}
EMAX = 1
import os
NOPURE = bool(os.environ.get('NOPURE'))
NOHAND = bool(os.environ.get('NOHAND'))
EXCL = set(eval(x) for x in os.environ.get('EXCL','').split(';') if x)   # with NOHAND: profiles to exclude (each proved impossible by SAT)   # keep the profiles that the 240 team removed by hand lemmas
DROP = set(x for x in os.environ.get('DROP','').split(';') if x)   # families to leave out, e.g. DROP=A2,G1
def profiles():
    out = []
    for r in range(0 if NOHAND else 1,10):
        for K in combinations_with_replacement(range(1,10),r):
            if r == 1 and K == (1,) and not NOHAND: continue
            n = Counter(K); h = r-n[1]
            bounds = [(max(0,r+k-10),min(h-1,k-1) if k>1 else 0) for k in K]
            if any(a>b for a,b in bounds): continue
            for e in range(EMAX+1):
                for q in range(max(0,8-r)+1):
                    tt = 2*(9-r)-e-r*(10-r)+sum(K)-2*q
                    if tt%2 or not 0<=tt<=2*comb(h,2): continue
                    if not sum(a for a,b in bounds)<=tt<=sum(b for a,b in bounds): continue
                    t = tt//2
                    if not NOHAND and ((r==2 and e==q==0) or (r==2 and e==1 and q==t==0)): continue
                    u = int((r,e,q,t)==(2,0,1,1)); z = int((r,e,q,t)==(2,1,0,1))
                    if not NOHAND and ((u and K not in ((2,4),(3,3))) or (z and K!=(2,3))): continue
                    if (r,K,e,q,t) in EXCL: continue
                    out.append((r,K,e,q,t))
    return out

def rows(p):
    """Return dict of linear-constraint coefficients for profile p."""
    r,K,e,q,t = p; n = Counter(K); h = r-n[1]
    A = int((r,e,q,t)==(2,0,1,0)); u = int((r,e,q,t)==(2,0,1,1)); z = int((r,e,q,t)==(2,1,0,1))
    b33 = u*int(K==(3,3)); pure = int((r,e,q,t)==(3,0,0,0))
    iso = 9-r if q==0 else max(0,8-r-q)
    cap = {3:1,4:2,5:5}.get(iso,0) if 4<=r<=6 else 0
    d = {}
    d['eq:count'] = 1; d['eq:r'] = r; d['eq:e'] = e; d['eq:q'] = q; d['eq:M'] = (r-2)*(r-3)-t
    for k in K:                      # directed degree balance: edges a->b counted from both ends
        if r != k:
            a,b = min(r,k),max(r,k); d[f'eq:bal{a},{b}'] = d.get(f'eq:bal{a},{b}',0) + (1 if r==a else -1)
    d['le:G1'] = b33-(min(t,n[3]//2) if r>=7 else 0)
    d['le:G2'] = z-(min(t,n[2],2*n[3]) if r>=8 else 0)
    d['le:G3'] = 2*u+z-(min(2*t,n[2]+n[3]+n[4]) if r>=7 else 0)
    d['le:G4'] = 4*b33+z-(2*n[3] if r>=7 else 0)
    d['le:A2'] = A                                   # sum A <= 2
    c = int(r==2 and t==1 and n[2]>0 and max(K)>=7)
    d['le:G5'] = (u+z)*int(n[2]>0)-c
    if not NOPURE: d['le:pure2'] = pure-cap           # sum (pure - cap) <= 2 (its proof assumes opposite-parity endpoints)
    for (a,b),_ in J.items():
        key = f'le:J{a},{b}'
        if r==a and n[b]:
            other = h-n[b]; d[key] = d.get(key,0) + max(0,t-comb(other,2),2*t-other*(h-1),n[b]*max(0,r+b-10))
        if r==b and n[a]:
            d[key] = d.get(key,0) - min(2*t,n[a]*(h-1),n[a]*(a-1),t+comb(n[a],2))
    for k in [k for k in d if k.split(':')[1] in DROP]: del d[k]
    return d

def solve(s, extra=None):
    global EMAX
    EMAX = 1 if s % 2 == 0 else 2   # odd s: both endpoints have the same parity, so a T vertex can touch both
    P = profiles(); R = [rows(p) for p in P]
    target = {'eq:count':512-s,'eq:r':4606-16*s,'eq:e':16,'eq:q':s-2,'eq:M':3076-12*s}
    rhs_le = {'le:A2':2,'le:pure2':2}
    keys = sorted(set(k for d in R for k in d))
    if extra:   # extra rules: {"name": str, "le": rhs, "coef": {profile-string: coef}} or a python lambda string
        for i,rule in enumerate(extra):
            f = eval(rule['f']); key = f'le:X{i}'; keys.append(key); rhs_le[key] = rule.get('rhs',0)
            for d,p in zip(R,P):
                v = f(*p)
                if v: d[key] = v
    eq = [k for k in keys if k.startswith('eq:')]; le = [k for k in keys if k.startswith('le:')]
    Aeq = lil_matrix((len(eq),len(P))); Ale = lil_matrix((len(le),len(P)))
    ie = {k:i for i,k in enumerate(eq)}; il = {k:i for i,k in enumerate(le)}
    for j,d in enumerate(R):
        for k,v in d.items():
            if v == 0: continue
            if k in ie: Aeq[ie[k],j] = v
            else: Ale[il[k],j] = v
    beq = np.array([target.get(k,0) for k in eq]); ble = np.array([rhs_le.get(k,0) for k in le])
    res = linprog(np.zeros(len(P)),A_ub=Ale.tocsr(),b_ub=ble,A_eq=Aeq.tocsr(),b_eq=beq,bounds=(0,None),method='highs')
    return res, P

if __name__ == '__main__':
    s = int(sys.argv[1]); a2 = [x for x in sys.argv[2:] if not x.startswith('--')]; extra = json.load(open(a2[0])) if a2 else None
    res, P = solve(s, extra)
    print(f's={s} vertices ({s-1} edges): {"FEASIBLE" if res.status==0 else "INFEASIBLE"} ({res.message.split(".")[0]}), profiles={len(P)}')
    if res.status == 0 and '--show' in sys.argv:
        top = sorted([(x,p) for x,p in zip(res.x,P) if x>1e-7], reverse=True)[:15]
        for x,p in top: print(f'  {x:8.2f}  r={p[0]} K={p[1]} e={p[2]} q={p[3]} t={p[4]}')
