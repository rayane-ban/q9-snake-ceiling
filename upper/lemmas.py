#!/usr/bin/env python3
"""SAT re-proofs of the 240 team's hand rules that the 239 certificate still uses. Same ball encoding as star2.py
(radius-4 ball around vertex 0 of Q9, one-hot S-degree with exact cardinality, at most 2 endpoints, lazy cycle cuts
and long-snake cuts: no whole S component inside distance 3, valid since the snake has more than 130 vertices).
Each lemma is a claim "this configuration is impossible"; UNSAT writes CNF + cuts + DRUP under certs/lemmas/.
Usage: lemmas.py NAME [args]  (see LEMMAS at the bottom)"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, itertools, json, os
from pysat.formula import IDPool, CNF
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
n = 9; R = 4
POP = lambda v: bin(v).count('1'); NB = lambda v: [v ^ (1 << i) for i in range(n)]
OUT = os.path.join(HERE, 'certs/lemmas')

class Ball:
    def __init__(self):
        self.B = [v for v in range(1 << n) if POP(v) <= R]; self.Bs = set(self.B)
        self.pool = IDPool(); self.s = {v: self.pool.id(('s', v)) for v in self.B}; self.F = []; self.END = {}; self.TD = {}
        for v in self.B:
            nbs = [w for w in NB(v) if w in self.Bs]
            if POP(v) <= R - 1:
                SD = [self.pool.id(('sd', v, d)) for d in range(n + 1)]; self.exactly_one(SD)
                for d in range(n + 1): self.cond_card(SD[d], [self.s[w] for w in nbs], d, 'eq')
                self.F.append([-self.s[v], SD[1], SD[2]])
                E = self.END[v] = self.pool.id(('end', v)); self.F += [[-E, self.s[v]], [-E, SD[1]], [E, -self.s[v], -SD[1]]]
            else:
                self.cond_card(self.s[v], [self.s[w] for w in nbs], 2, 'le')
        self.F += CardEnc.atmost(lits=list(self.END.values()), bound=2, vpool=self.pool, encoding=EncType.seqcounter).clauses
    def new(self, *tag): return self.pool.id(tag)
    def cond_card(self, sel, lits, bound, kind):
        enc = {'eq': CardEnc.equals, 'le': CardEnc.atmost, 'ge': CardEnc.atleast}[kind](lits=lits, bound=bound, vpool=self.pool, encoding=EncType.seqcounter)
        for c in enc.clauses: self.F.append(([-sel] if sel else []) + c)
    def exactly_one(self, lits):
        self.F.append(list(lits))
        for a, b in itertools.combinations(lits, 2): self.F.append([-a, -b])
    def tdeg(self, w):              # one-hot T-degree of w (POP(w) <= 3)
        if w in self.TD: return self.TD[w]
        assert POP(w) <= R - 1
        D = [self.new('td', w, d) for d in range(n + 1)]; self.exactly_one(D)
        for d in range(n + 1): self.cond_card(D[d], [-self.s[u] for u in NB(w)], d, 'eq')
        self.TD[w] = D; return D
    def sq(self, v, a, b, kind):   # literal: square v, v+a, v+b, v+a+b with v's three other corners all S (kind q) or all T (kind t)
        x1, x2, x3 = v ^ (1 << a), v ^ (1 << b), v ^ (1 << a) ^ (1 << b); z = self.new(kind, v, a, b)
        sg = 1 if kind == 'q' else -1; L = [sg * self.s[x1], sg * self.s[x2], sg * self.s[x3]]
        self.F += [[-z, l] for l in L] + [[z] + [-l for l in L]]; return z
    def count_eq(self, sel, lits, val):   # sel -> sum(lits) == val
        self.cond_card(sel, lits, val, 'eq')
    def flag(self, v, r, e, q, t, tdirs=None):
        """literal true iff v in T with T-degree r, e adjacent endpoints, q three-S squares, t all-T squares
        (and, if tdirs given, its T-neighbours are exactly v+tdirs). Needs POP(v) <= 2."""
        assert POP(v) <= R - 2
        f = self.new('flag', v, r, e, q, t, tuple(tdirs) if tdirs else None); D = self.tdeg(v)
        conds = [-self.s[v], D[r]]
        if tdirs is not None: conds += [(-1 if i in tdirs else 1) * self.s[v ^ (1 << i)] for i in range(n)]
        for c in conds: self.F.append([-f, c])
        pairs = list(itertools.combinations(range(n), 2))
        Q = [self.sq(v, a, b, 'q') for a, b in pairs]; T = [self.sq(v, a, b, 't') for a, b in pairs]
        Ev = [self.END[w] for w in NB(v)]
        # f <-> conds and counts: encode both directions with selector literals per count
        for lits, val, tag in ((Q, q, 'Q'), (T, t, 'T'), (Ev, e, 'E')):
            g = self.new('cnt', v, tag, val); self.count_eq(g, lits, val)
            ng = self.new('ncnt', v, tag, val)   # ng -> sum != val, via sum<=val-1 or sum>=val+1
            lo = self.new('lo', v, tag, val); hi = self.new('hi', v, tag, val)
            self.F.append([-ng, lo, hi])
            if val >= 1: self.cond_card(lo, lits, val - 1, 'le')
            else: self.F.append([-lo])
            if val + 1 <= len(lits): self.cond_card(hi, lits, val + 1, 'ge')
            else: self.F.append([-hi])
            self.F.append([-f, g]); self.F.append([g, ng])     # f -> count ok ; count either ok or not ok
            setattr(self, f'_last_{tag}', (g, ng))
        # reverse direction: if all conditions hold and all counts ok then f
        gs = [self.new('cnt', v, tag, val) for tag, val in (('Q', q), ('T', t), ('E', e))]
        self.F.append([f] + [-c for c in conds] + [-g for g in gs])
        # g and ng exclusive
        for tag, val in (('Q', q), ('T', t), ('E', e)): self.F.append([-self.new('cnt', v, tag, val), -self.new('ncnt', v, tag, val)])
        return f
    def solve(self, tag, extra=()):
        os.makedirs(OUT, exist_ok=True); cuts = []; F = self.F + [list(c) for c in extra]
        sv = Solver(name='g4', bootstrap_with=F, with_proof=True)
        while True:
            if not sv.solve():
                base = f'{OUT}/{tag}'
                CNF(from_clauses=F + [c for c, _ in cuts]).to_file(base + '.cnf')
                open(base + '.g4.drup', 'w').write('\n'.join(sv.get_proof()) + '\n')
                json.dump([c for _, c in cuts], open(base + '.cuts.json', 'w'))
                return dict(lemma=tag, result='UNSAT', cuts=len(cuts), cert=base)
            m = set(l for l in sv.get_model() if l > 0); S = set(v for v in self.B if self.s[v] in m)
            cut = None; seen = set()
            for u in S:
                if u in seen: continue
                comp = []; st = [u]
                while st:
                    z = st.pop()
                    if z in seen: continue
                    seen.add(z); comp.append(z); st += [w for w in NB(z) if w in S and w not in seen]
                if sum(1 for z in comp for w in NB(z) if w in S) // 2 >= len(comp):
                    cut = ([-self.s[v] for v in comp], sorted(comp)); break
                if all(POP(z) <= R - 1 for z in comp):
                    cs = set(comp); bnd = sorted(set(w for z in comp for w in NB(z)) - cs)
                    cut = ([-self.s[v] for v in comp] + [self.s[w] for w in bnd], {'closed': sorted(comp), 'boundary': bnd}); break
            if cut is None: return dict(lemma=tag, result='SAT', cuts=len(cuts), S=sorted(S))
            sv.add_clause(cut[0]); cuts.append(cut)
            if len(cuts) % 20000 == 0: print(tag, len(cuts), 'cuts', flush=True)

def L_r0():                 # no T vertex with all 9 neighbours in S
    b = Ball(); x = 0; b.F.append([-b.s[0]]); b.F += [[b.s[1 << i]] for i in range(n)]; return b.solve('r0')
def L_leafpair():           # no two adjacent T vertices that are both T-leaves
    b = Ball(); b.F += [[-b.s[0]], [-b.s[1]]] + [[b.s[1 << i]] for i in range(1, n)] + [[b.s[1 ^ (1 << i)]] for i in range(1, n)]
    return b.solve('leafpair')
def L_r2(K, e, q, t):       # degree-2 profile impossible: center 0 in T with T-neighbours e0, e1 of T-degrees K
    b = Ball(); f = b.flag(0, 2, e, q, t, tdirs=(0, 1)); b.F.append([f])
    D0, D1 = b.tdeg(1), b.tdeg(2); b.F += [[D0[K[0]]], [D1[K[1]]]]
    return b.solve(f'r2_K{K[0]}-{K[1]}_e{e}q{q}t{t}')
def L_prof(r, K, e, q, t):  # profile (r, K, e, q, t) impossible at center 0 (T-directions 0..r-1); K as 'a,b,..' or '-'
    K = () if K in ('-', '') else tuple(int(c) for c in str(K).split(','))
    b = Ball(); f = b.flag(0, r, e, q, t, tdirs=tuple(range(r))); b.F.append([f])
    for i, k in enumerate(K): b.F.append([b.tdeg(1 << i)[k]])
    return b.solve(f'prof_r{r}_K{"-".join(map(str,K)) or "none"}_e{e}q{q}t{t}')
def L_A_corner():           # an A vertex (r,e,q,t)=(2,0,1,0) has its opposite corner c = x+a+b an S endpoint
    b = Ball(); f = b.flag(0, 2, 0, 1, 0, tdirs=(0, 1)); b.F.append([f]); c = 3
    b.F.append([b.s[c]]) if False else None
    b.F.append([-b.s[c], -b.END[c]])     # c is T or c is S but not an endpoint (claim: impossible)
    return b.solve('A_corner')
def L_A_unique():           # an endpoint u is the opposite corner of at most one A vertex
    b = Ball(); u = 0; b.F.append([b.END[u]])
    b.F.append([b.s[1 << 8]])            # wlog the snake leaves u in direction 8; T-directions of u are 0..7
    fl = [b.flag((1 << a) | (1 << c), 2, 0, 1, 0, tdirs=(a, c)) for a, c in itertools.combinations(range(8), 2)]
    b.F += CardEnc.atleast(lits=fl, bound=2, vpool=b.pool, encoding=EncType.seqcounter).clauses
    return b.solve('A_unique')
def L_G3(r, m=None):        # at a T corner c of T-degree r: owners x=c+a+b of type u (2,0,1,1) / z (2,1,0,1) with T-dirs {a,b}
    b = Ball(); c = 0; b.F.append([-b.s[0]]); b.F += [[(-1 if i < r else 1) * b.s[1 << i]] for i in range(n)]
    U = []; Z = []
    for a, d in itertools.combinations(range(r), 2):
        x = (1 << a) | (1 << d)
        U.append(b.flag(x, 2, 0, 1, 1, tdirs=(a, d))); Z.append(b.flag(x, 2, 1, 0, 1, tdirs=(a, d)))
    if m is None:            # r <= 6: no owner at all
        b.F.append(U + Z); return b.solve(f'G3_r{r}_none')
    # m = number of T-neighbours of c with T-degree in {2,3,4}; claim 2U + Z <= m
    lowdeg = []
    for i in range(r):
        D = b.tdeg(1 << i); y = b.new('low', i); b.F += [[-y, D[2], D[3], D[4]]] + [[y, -D[k]] for k in (2, 3, 4)]; lowdeg.append(y)
    b.F += CardEnc.equals(lits=lowdeg, bound=m, vpool=b.pool, encoding=EncType.seqcounter).clauses
    U2 = []
    for u in U:
        w = b.new('dup', u); b.F += [[-w, u], [w, -u]]; U2 += [u, w]
    b.F += CardEnc.atleast(lits=U2 + Z, bound=m + 1, vpool=b.pool, encoding=EncType.seqcounter).clauses
    return b.solve(f'G3_r{r}_m{m}')

def _corner(r):
    b = Ball(); b.F.append([-b.s[0]]); b.F += [[(-1 if i < r else 1) * b.s[1 << i]] for i in range(n)]; return b
def _deg_count(b, r, d, m):    # exactly m T-neighbours of the corner have T-degree d
    b.F += CardEnc.equals(lits=[b.tdeg(1 << i)[d] for i in range(r)], bound=m, vpool=b.pool, encoding=EncType.seqcounter).clauses
def _owners(b, r):
    A33, Z = [], []
    for a, d in itertools.combinations(range(r), 2):
        x = (1 << a) | (1 << d); u = b.flag(x, 2, 0, 1, 1, tdirs=(a, d)); z = b.flag(x, 2, 1, 0, 1, tdirs=(a, d))
        y = b.new('a33', a, d); Da, Dd = b.tdeg(1 << a), b.tdeg(1 << d)
        b.F += [[-y, u], [-y, Da[3]], [-y, Dd[3]], [y, -u, -Da[3], -Dd[3]]]; A33.append(y); Z.append(z)
    return A33, Z
def _atleast(b, lits, k): b.F += CardEnc.atleast(lits=lits, bound=k, vpool=b.pool, encoding=EncType.seqcounter).clauses
def _dup(b, lits, times):
    out = []
    for l in lits:
        out.append(l)
        for c in range(times - 1):
            w = b.new('dup', l, c); b.F += [[-w, l], [w, -l]]; out.append(w)
    return out
def L_G1(r, m3):            # corner of T-degree r >= 7 with m3 degree-3 T-neighbours: unmarked (3,3) owners <= floor(m3/2)
    b = _corner(r); _deg_count(b, r, 3, m3); A33, Z = _owners(b, r); _atleast(b, A33, m3 // 2 + 1)
    return b.solve(f'G1_r{r}_m{m3}')
def L_G4(r, m3):            # 4 a33 + Z <= 2 m3
    b = _corner(r); _deg_count(b, r, 3, m3); A33, Z = _owners(b, r); _atleast(b, _dup(b, A33, 4) + Z, 2 * m3 + 1)
    return b.solve(f'G4_r{r}_m{m3}')
def L_G2n2(r, m2):          # marked owners Z <= n2 (r >= 8); for r = 7 call with m2 = -1: no marked owner at all
    b = _corner(r); A33, Z = _owners(b, r)
    if m2 < 0: _atleast(b, Z, 1); return b.solve(f'G2_r{r}_none')
    _deg_count(b, r, 2, m2); _atleast(b, Z, m2 + 1); return b.solve(f'G2_r{r}_n2_{m2}')
def L_G2n3(r, m3):          # Z <= 2 n3 (r >= 8)
    b = _corner(r); _deg_count(b, r, 3, m3); A33, Z = _owners(b, r); _atleast(b, Z, 2 * m3 + 1)
    return b.solve(f'G2_r{r}_n3_{m3}')

if __name__ == '__main__':
    name = sys.argv[1]; args = [int(a) if a.lstrip('-').isdigit() else a for a in sys.argv[2:]]
    if name == 'r2': res = L_r2((args[0], args[1]), *args[2:5])
    else: res = globals()['L_' + name](*args)
    if 'S' in res: res['S'] = len(res['S'])
    print(json.dumps(res), flush=True)
