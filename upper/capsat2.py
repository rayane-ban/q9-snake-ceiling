#!/usr/bin/env python3
"""Second, separately written encoder for the host-capacity claim of capsat.py (built on pairsat.Model: S-degree by
forbidden triples instead of cardinality, T-degrees by totalizers instead of one-hot, guarded profiles by direct
clause prefixes). Claim checked: host h at 0 cannot have j T-neighbours with profile in P. Prints UNSAT/SAT/TIMEOUT.
Usage: capsat2.py '<h json>' '<P json>' j [timeout]"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, itertools
from collections import Counter
from pysat.card import CardEnc, EncType
sys.path.insert(0, HERE)
from pairsat import Model, NB, n
def guarded(m, g, v, p):
    r, K, e, q, t = p; X = m.X; cls = []
    cls.append([-g, -X[v]])
    def eq(lits, b):
        for c in CardEnc.equals(lits=lits, bound=b, vpool=m.pool, encoding=EncType.seqcounter).clauses: cls.append([-g] + c)
    eq([-X[w] for w in NB(v)], r)
    cnt = Counter(K)
    for d in range(1, n + 1): eq([m.rlit(w, d) for w in NB(v)], cnt[d])
    ql, tl = [], []
    for i, j in itertools.combinations(range(n), 2):
        a, b, c = v ^ (1 << i), v ^ (1 << j), v ^ (1 << i) ^ (1 << j)
        zq = m.pool.id(('gq', v, i, j)); zt = m.pool.id(('gt', v, i, j))   # shared per (v,i,j): same square, same meaning
        for u in (a, b, c): cls += [[-zq, X[u]], [-zt, -X[u]]]
        cls += [[zq, -X[a], -X[b], -X[c]], [zt, X[a], X[b], X[c]]]; ql.append(zq); tl.append(zt)
    eq(ql, q); eq(tl, t); eq([m.endv[w] for w in NB(v)], e)
    m.cls += cls
def check(h, P, j, tl=600):
    m = Model(4); k, Kh = h[0], h[1]
    m.cls += [[(-1 if i < k else 1) * m.X[1 << i]] for i in range(n)]
    m.profile(0, *h)
    for i, d in enumerate(Kh): m.cls.append([m.rlit(1 << i, d)])
    ins = []
    for i in range(k):
        gs = []
        for pi, p in enumerate(P):
            if p[0] != Kh[i]: continue
            g = m.pool.id(('g', i, pi)); guarded(m, g, 1 << i, p); gs.append(g)
        if gs:
            y = m.pool.id(('in', i)); m.cls.append([-y] + gs); ins.append(y)
    if len(ins) < j: return 'UNSAT'
    m.cls += CardEnc.atleast(lits=ins, bound=j, vpool=m.pool, encoding=EncType.seqcounter).clauses
    return m.solve(tlimit=tl)[0]
if __name__ == '__main__':
    h = json.loads(sys.argv[1]); P = json.loads(sys.argv[2]); j = int(sys.argv[3])
    h = (h[0], tuple(h[1]), *h[2:]); P = [(p[0], tuple(p[1]), *p[2:]) for p in P]
    print(check(h, P, j, float(sys.argv[4]) if len(sys.argv) > 4 else 600))

def check_corner(h, P, j, tl=600):
    """second encoder for corner capacity: corner h at 0 cannot have j owners x = e_a + e_b (T-neighbours exactly
    x+e_a, x+e_b) with profile in P."""
    m = Model(4); k, Kh = h[0], h[1]
    m.cls += [[(-1 if i < k else 1) * m.X[1 << i]] for i in range(n)]
    m.profile(0, *h)
    for i, d in enumerate(Kh): m.cls.append([m.rlit(1 << i, d)])
    ins = []
    for a, c in itertools.combinations(range(k), 2):
        x = (1 << a) | (1 << c); y = m.pool.id(('own', a, c))
        m.cls += [[-y, (-1 if i in (a, c) else 1) * m.X[x ^ (1 << i)]] for i in range(n)]
        gs = []
        for pi, p in enumerate(P):
            g = m.pool.id(('go', a, c, pi)); guarded(m, g, x, p); gs.append(g)
        m.cls.append([-y] + gs); ins.append(y)
    if len(ins) < j: return 'UNSAT'
    m.cls += CardEnc.atleast(lits=ins, bound=j, vpool=m.pool, encoding=EncType.seqcounter).clauses
    return m.solve(tlimit=tl)[0]
