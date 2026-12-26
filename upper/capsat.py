#!/usr/bin/env python3
"""Host-capacity SAT test (new rule family for the push below 239).
Question: a T vertex with full profile h = (k, K_h, e, q, t) (its T-directions 0..k-1 carry the T-degrees K_h in
sorted order, which is no loss by symmetry); how many of its T-neighbours can have a profile in the set P?
Answer c(h) gives the valid LP row  sum_{p in P} n_k(p) x_p  <=  sum_{h: r=k} c(h) x_h  (double count of edges between
a degree-k host and a P-neighbour). Uses the ball encoding of lemmas.py (radius 4, induced-path rules, lazy cycle and
long-snake cuts). On UNSAT at c+1 the CNF + cuts + DRUP proof go to certs/hostcap/."""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, os, json, itertools, threading, hashlib
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver
sys.path.insert(0, HERE)
from lemmas import Ball, NB, POP, n
OUT = os.path.join(HERE, 'certs/hostcap')

def kprof(b, v, p, tag):
    """literal g with g -> (v in T has profile p = (r, K, e, q, t)); one direction is enough here."""
    r, K, e, q, t = p; g = b.new('kp', tag, v, p); D = b.tdeg(v)
    b.F += [[-g, -b.s[v]], [-g, D[r]]]
    from collections import Counter
    cnt = Counter(K)
    for d in range(1, n + 1):
        ms = []
        for w in NB(v):
            m = b.new('m', v, w, d); Dw = b.tdeg(w)
            b.F += [[-m, -b.s[w]], [-m, Dw[d]], [m, b.s[w], -Dw[d]]]; ms.append(m)
        b.cond_card(g, ms, cnt[d], 'eq')
    pairs = list(itertools.combinations(range(n), 2))
    b.cond_card(g, [b.sq(v, a, c, 'q') for a, c in pairs], q, 'eq')
    b.cond_card(g, [b.sq(v, a, c, 't') for a, c in pairs], t, 'eq')
    b.cond_card(g, [b.END[w] for w in NB(v)], e, 'eq')
    return g

def build(h, P, j):
    """CNF: host h at 0 and at least j of its T-neighbours have a profile in P."""
    k, Kh, eh, qh, th = h; b = Ball()
    b.F.append([-b.s[0]]); b.F += [[(-1 if i < k else 1) * b.s[1 << i]] for i in range(n)]
    hg = kprof(b, 0, h, 'host'); b.F.append([hg])
    for i, d in enumerate(Kh): b.F.append([b.tdeg(1 << i)[d]])
    ins = []
    for i in range(k):
        opts = [p for p in P if p[0] == Kh[i]]
        if not opts: continue
        y = b.new('inP', i); gs = [kprof(b, 1 << i, p, f'n{pi}') for pi, p in enumerate(P) if p[0] == Kh[i]]
        b.F.append([-y] + gs); ins.append(y)
    if len(ins) < j: return None
    b.F += CardEnc.atleast(lits=ins, bound=j, vpool=b.pool, encoding=EncType.seqcounter).clauses
    return b

def run(b, tl, save=None):
    sv = Solver(name='g4', bootstrap_with=b.F, with_proof=bool(save)); cuts = []
    timer = threading.Timer(tl, lambda: sv.interrupt()); timer.start()
    try:
        while True:
            r = sv.solve_limited(expect_interrupt=True)
            if r is None: return 'TIMEOUT'
            if not r:
                if save:
                    os.makedirs(OUT, exist_ok=True)
                    CNF(from_clauses=b.F + [c for c, _ in cuts]).to_file(save + '.cnf')
                    open(save + '.g4.drup', 'w').write('\n'.join(sv.get_proof()) + '\n')
                    json.dump([c for _, c in cuts], open(save + '.cuts.json', 'w'))
                return 'UNSAT'
            m = set(l for l in sv.get_model() if l > 0); S = set(v for v in b.B if b.s[v] in m)
            cut = None; seen = set()
            for u in S:
                if u in seen: continue
                comp = []; st = [u]
                while st:
                    z = st.pop()
                    if z in seen: continue
                    seen.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen]
                if sum(1 for z in comp for w in NB(z) if w in S) // 2 >= len(comp):
                    cut = ([-b.s[v] for v in comp], sorted(comp)); break
                if all(POP(z) <= 3 for z in comp):
                    cs = set(comp); bnd = sorted(set(w for z in comp for w in NB(z)) - cs)
                    cut = ([-b.s[v] for v in comp] + [b.s[w] for w in bnd], {'closed': sorted(comp), 'boundary': bnd}); break
            if cut is None: return 'SAT'
            sv.add_clause(cut[0]); cuts.append(cut)
    finally:
        timer.cancel(); sv.delete()

def tag_of(h, P, j):
    return 'h' + hashlib.sha1(json.dumps([h, sorted(P), j], default=list).encode()).hexdigest()[:16]

def host_cap(h, P, tl=120, save=False):
    """largest j for which 'host h has j P-neighbours' is not refuted; returns (cap, exact?)"""
    k, Kh = h[0], h[1]; top = sum(1 for d in Kh if any(p[0] == d for p in P))
    j = top
    while j >= 1:
        b = build(h, P, j)
        if b is None: j -= 1; continue
        res = run(b, tl, save=(f'{OUT}/{tag_of(h, P, j)}' if save else None))
        if res == 'UNSAT': j -= 1; continue
        return j, res == 'SAT'
    return 0, True

if __name__ == '__main__':
    h = json.loads(sys.argv[1]); P = json.loads(sys.argv[2])
    h = (h[0], tuple(h[1]), *h[2:]); P = [(p[0], tuple(p[1]), *p[2:]) for p in P]
    print(host_cap(h, P, tl=float(sys.argv[3]) if len(sys.argv) > 3 else 120))

# ---- corner-capacity rules: owners x (T-degree 2, one all-T square x, x+a, x+b, c=x+a+b) counted at their corner c ----
def build_corner(h, P, j):
    """CNF: corner vertex with full profile h at 0 (T-directions 0..k-1 with T-degrees K_h in order) and at least j
    vertices x = e_a + e_b (a < b < k) with T-neighbours exactly x+e_a, x+e_b and profile in P."""
    k, Kh = h[0], h[1]; b = Ball()
    b.F.append([-b.s[0]]); b.F += [[(-1 if i < k else 1) * b.s[1 << i]] for i in range(n)]
    hg = kprof(b, 0, h, 'host'); b.F.append([hg])
    for i, d in enumerate(Kh): b.F.append([b.tdeg(1 << i)[d]])
    ins = []
    for a, c in itertools.combinations(range(k), 2):
        x = (1 << a) | (1 << c); y = b.new('own', a, c)
        b.F += [[-y, (-1 if i in (a, c) else 1) * b.s[x ^ (1 << i)]] for i in range(n)]
        gs = [kprof(b, x, p, f'o{pi}') for pi, p in enumerate(P)]
        b.F.append([-y] + gs); ins.append(y)
    if len(ins) < j: return None
    b.F += CardEnc.atleast(lits=ins, bound=j, vpool=b.pool, encoding=EncType.seqcounter).clauses
    return b
def corner_cap(h, P, tl=120, save=False):
    """largest j not refuted (start from the trivial bound min(t(h), C(k,2)))"""
    j = min(h[4], h[0] * (h[0] - 1) // 2)
    while j >= 1:
        b = build_corner(h, P, j)
        if b is None: j -= 1; continue
        res = run(b, tl, save=(f'{OUT}/c{tag_of(h, P, j)}' if save else None))
        if res == 'UNSAT': j -= 1; continue
        return j, res == 'SAT'
    return 0, True
