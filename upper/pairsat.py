#!/usr/bin/env python3
"""Joint local realizability: profile of x = 0 plus the profile of one of its T-neighbours, inside the radius-R ball
of Q9, under the same induced-path rules as localsat.py. Profiles are (r, K, e, q, t) as in the 240 proof.
Vertex profiles are encoded with totalizers so that K (the multiset of T-degrees of T-neighbours) is exact."""
import itertools, time
from collections import Counter
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.solvers import Solver
n = 9
NB = lambda v: [v ^ (1 << i) for i in range(n)]
POP = lambda v: bin(v).count('1')

class Model:
    def __init__(self, R):
        self.R = R; self.B = [v for v in range(1 << n) if POP(v) <= R]; self.Bs = set(self.B)
        self.pool = IDPool(); self.X = {v: self.pool.id(v) for v in self.B}; self.cls = []
        self.rdeg = {}
        self.endv = {}
        for v in self.B:
            lits = [self.X[w] for w in NB(v) if w in self.Bs]
            if POP(v) <= self.R - 1:
                for c in itertools.combinations(lits, 3): self.cls.append([-self.X[v]] + [-l for l in c])
                self.cls.append([-self.X[v]] + lits)
                en = self.pool.id(('end', v)); self.endv[v] = en; self.cls.append([-en, self.X[v]])
                for k in range(len(lits)): self.cls.append([-self.X[v], en] + lits[:k] + lits[k+1:])
                for k in range(len(lits)):      # an endpoint has exactly one S neighbour
                    for l in range(k+1, len(lits)): self.cls.append([-en, -lits[k], -lits[l]])
            else:
                for c in itertools.combinations(lits, 3): self.cls.append([-self.X[v]] + [-l for l in c])
        self.cls += CardEnc.atmost(lits=list(self.endv.values()), bound=2, vpool=self.pool, encoding=EncType.seqcounter).clauses
    def rlit(self, w, d):
        """literal: w in T and r(w) == d (needs all neighbours of w in the ball)."""
        key = ('rd', w, d)
        if key in self.rdeg: return self.rdeg[key]
        if ('tot', w) not in self.rdeg:
            tot = ITotalizer(lits=[-self.X[u] for u in NB(w)], ubound=n, top_id=self.pool.top)
            self.pool.occupy(self.pool.top + 1, tot.top_id); self.pool.top = tot.top_id
            self.cls += tot.cnf.clauses; self.rdeg[('tot', w)] = tot.rhs
        rhs = self.rdeg[('tot', w)]                       # rhs[k] true iff count >= k+1
        ge = lambda k: None if k <= 0 else (rhs[k-1] if k <= n else False)
        z = self.pool.id(key); a, b = ge(d), ge(d + 1)
        # z <-> (w in T) & (count >= d) & not (count >= d+1)
        conds = [-self.X[w]] + ([a] if a else []) + ([-b] if b else [])
        for c in conds: self.cls.append([-z, c])
        self.cls.append([z] + [-c for c in conds])
        self.rdeg[key] = z; return z
    def profile(self, v, r, K, e, q, t):
        X = self.X; nbv = NB(v); assert POP(v) + 2 <= self.R
        self.cls.append([-X[v]])
        self.cls += CardEnc.equals(lits=[-X[w] for w in nbv], bound=r, vpool=self.pool, encoding=EncType.seqcounter).clauses
        cnt = Counter(K)
        for d in range(1, n + 1):
            lits = [self.rlit(w, d) for w in nbv]
            self.cls += CardEnc.equals(lits=lits, bound=cnt[d], vpool=self.pool, encoding=EncType.seqcounter).clauses
        ql, tl = [], []
        for i, j in itertools.combinations(range(n), 2):
            a, b, c = v ^ (1 << i), v ^ (1 << j), v ^ (1 << i) ^ (1 << j)
            zq = self.pool.id(('q', v, i, j)); zt = self.pool.id(('t', v, i, j))
            for u in (a, b, c): self.cls += [[-zq, X[u]], [-zt, -X[u]]]
            self.cls += [[zq, -X[a], -X[b], -X[c]], [zt, X[a], X[b], X[c]]]
            ql.append(zq); tl.append(zt)
        self.cls += CardEnc.equals(lits=ql, bound=q, vpool=self.pool, encoding=EncType.seqcounter).clauses
        self.cls += CardEnc.equals(lits=tl, bound=t, vpool=self.pool, encoding=EncType.seqcounter).clauses
        el = [self.endv[w] for w in nbv if w in self.endv]
        self.cls += CardEnc.equals(lits=el, bound=e, vpool=self.pool, encoding=EncType.seqcounter).clauses
    def solve(self, tlimit=600, long_snake=True):
        # long_snake: the snake has more vertices (here 241) than the radius-(R-1) ball (130 for R=4), so a whole S
        # component lying inside distance R-1 (closed in Q9, since all its neighbours are in the ball) is impossible.
        sv = Solver(name='g4', bootstrap_with=self.cls); cuts = 0; t0 = time.time()
        while True:
            left = tlimit - (time.time() - t0)
            if left <= 0: return 'TIMEOUT', cuts
            import threading
            timer = threading.Timer(left, lambda: sv.interrupt()); timer.start()
            st = sv.solve_limited(expect_interrupt=True); timer.cancel(); sv.clear_interrupt()
            if st is None: return 'TIMEOUT', cuts
            if not st: return 'UNSAT', cuts
            m = set(l for l in sv.get_model() if l > 0); S = set(v for v in self.B if self.X[v] in m)
            seen = set(); bad = None
            for u in S:
                if u in seen: continue
                comp = []; st = [u]
                while st:
                    z = st.pop()
                    if z in seen: continue
                    seen.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen]
                if sum(1 for z in comp for w in NB(z) if w in S) // 2 >= len(comp): bad = comp; break
            if bad is None and long_snake:
                seen2 = set()
                for u in S:
                    if u in seen2: continue
                    comp = []; st = [u]
                    while st:
                        z = st.pop()
                        if z in seen2: continue
                        seen2.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen2]
                    if all(POP(z) <= self.R - 1 for z in comp):
                        cs = set(comp); bnd = set(w for z in comp for w in NB(z)) - cs
                        sv.add_clause([-self.X[v] for v in comp] + [self.X[w] for w in bnd]); cuts += 1; bad = 'closed'; break
                if bad == 'closed': continue
            if bad is None: return 'SAT', cuts
            sv.add_clause([-self.X[v] for v in bad]); cuts += 1
