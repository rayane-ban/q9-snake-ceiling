#!/usr/bin/env python3
"""Independent second encoding of the star test (written separately from pairsat.py; one-hot degree variables with
conditional exact-cardinality constraints instead of totalizers). Solver: Glucose 4 with a DRUP proof.
Question: can a vertex 0 of T-degree k (T-directions 0..k-1) have j T-neighbours e_0..e_{j-1} with profile
p = (r, K, e, q, t), inside the radius-4 ball of Q9, under induced-path rules? On UNSAT writes the CNF (with cycle
cuts) and the DRUP proof under certs/. Usage: star2.py k j r K e q t"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, itertools, json, os
from collections import Counter
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n = 9; R = 4
POP = lambda v: bin(v).count('1'); NB = lambda v: [v ^ (1 << i) for i in range(n)]
k, j = int(sys.argv[1]), int(sys.argv[2]); r = int(sys.argv[3]); K = tuple(int(c) for c in sys.argv[4].split(',')); e, q, t = map(int, sys.argv[5:8])
B = [v for v in range(1 << n) if POP(v) <= R]; Bs = set(B)
pool = IDPool(); s = {v: pool.id(('s', v)) for v in B}; F = []
def cond_card(sel, lits, bound, kind):
    enc = {'eq': CardEnc.equals, 'le': CardEnc.atmost}[kind](lits=lits, bound=bound, vpool=pool, encoding=EncType.seqcounter)
    for c in enc.clauses: F.append([-sel] + c)
def exactly_one(lits):
    F.append(list(lits))
    for a, b in itertools.combinations(lits, 2): F.append([-a, -b])
END = {}
for v in B:
    nbs = [w for w in NB(v) if w in Bs]
    if POP(v) <= R - 1:
        SD = [pool.id(('sd', v, d)) for d in range(n + 1)]; exactly_one(SD)
        for d in range(n + 1): cond_card(SD[d], [s[w] for w in nbs], d, 'eq')
        F.append([-s[v], SD[1], SD[2]])
        END[v] = pool.id(('end', v)); F += [[-END[v], s[v]], [-END[v], SD[1]], [END[v], -s[v], -SD[1]]]
    else:
        cond_card(s[v], [s[w] for w in nbs], 2, 'le')
F += CardEnc.atmost(lits=list(END.values()), bound=2, vpool=pool, encoding=EncType.seqcounter).clauses
F.append([-s[0]])
for i in range(n): F.append([(-1 if i < k else 1) * s[1 << i]])
TD = {}
def tdeg(w):
    if w in TD: return TD[w]
    assert POP(w) <= R - 1
    D = [pool.id(('td', w, d)) for d in range(n + 1)]; exactly_one(D)
    for d in range(n + 1): cond_card(D[d], [-s[u] for u in NB(w)], d, 'eq')
    TD[w] = D; return D
cnt = Counter(K)
for i in range(j):
    v = 1 << i
    F.append([-s[v]]); F.append([tdeg(v)[r]])
    for d in range(n + 1):
        Ms = []
        for w in NB(v):
            m = pool.id(('m', v, w, d)); D = tdeg(w)
            F += [[-m, -s[w]], [-m, D[d]], [m, s[w], -D[d]]]; Ms.append(m)
        F += CardEnc.equals(lits=Ms, bound=cnt[d], vpool=pool, encoding=EncType.seqcounter).clauses
    Ql, Tl = [], []
    for a, b in itertools.combinations(range(n), 2):
        x1, x2, x3 = v ^ (1 << a), v ^ (1 << b), v ^ (1 << a) ^ (1 << b)
        zq = pool.id(('q', v, a, b)); zt = pool.id(('t', v, a, b))
        F += [[-zq, s[x1]], [-zq, s[x2]], [-zq, s[x3]], [zq, -s[x1], -s[x2], -s[x3]]]
        F += [[-zt, -s[x1]], [-zt, -s[x2]], [-zt, -s[x3]], [zt, s[x1], s[x2], s[x3]]]
        Ql.append(zq); Tl.append(zt)
    F += CardEnc.equals(lits=Ql, bound=q, vpool=pool, encoding=EncType.seqcounter).clauses
    F += CardEnc.equals(lits=Tl, bound=t, vpool=pool, encoding=EncType.seqcounter).clauses
    F += CardEnc.equals(lits=[END[w] for w in NB(v)], bound=e, vpool=pool, encoding=EncType.seqcounter).clauses
cuts = []
sv = Solver(name='g4', bootstrap_with=F, with_proof=True)
while True:
    if not sv.solve():
        tag = f'k{k}_j{j}_r{r}_K{"-".join(map(str,K))}_e{e}q{q}t{t}'; os.makedirs(os.path.join(HERE, 'certs'), exist_ok=True)
        base = os.path.join(HERE, f'certs/{tag}')
        CNF(from_clauses=F + [c for c, _ in cuts]).to_file(base + '.cnf')
        with open(base + '.drup', 'w') as f: f.write('\n'.join(sv.get_proof()) + '\n')
        json.dump([c if isinstance(c, dict) else sorted(c) for _, c in cuts], open(base + '.cuts.json', 'w'))
        print(json.dumps(dict(k=k, j=j, profile=[r, list(K), e, q, t], result='UNSAT', cuts=len(cuts), cert=base))); break
    m = set(l for l in sv.get_model() if l > 0); S = set(v for v in B if s[v] in m)
    seen = set(); bad = None
    for u in S:
        if u in seen: continue
        comp = []; st = [u]
        while st:
            z = st.pop()
            if z in seen: continue
            seen.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen]
        if sum(1 for z in comp for w in NB(z) if w in S) // 2 >= len(comp): bad = comp; break
    if bad is None:
        # long-snake cut (valid because the snake has 241 > 130 vertices): no whole S component inside distance 3
        seen2 = set(); closed = None
        for u in S:
            if u in seen2: continue
            comp = []; st = [u]
            while st:
                z = st.pop()
                if z in seen2: continue
                seen2.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen2]
            if all(POP(z) <= R - 1 for z in comp): closed = comp; break
        if closed is None: print(json.dumps(dict(k=k, j=j, profile=[r, list(K), e, q, t], result='SAT', cuts=len(cuts)))); break
        cs = set(closed); bnd = sorted(set(w for z in closed for w in NB(z)) - cs)
        cl = [-s[v] for v in closed] + [s[w] for w in bnd]; sv.add_clause(cl); cuts.append((cl, {'closed': sorted(closed), 'boundary': bnd})); continue
    cl = [-s[v] for v in bad]; sv.add_clause(cl); cuts.append((cl, bad))
