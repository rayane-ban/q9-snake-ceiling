#!/usr/bin/env python3
"""Lean-mirrored CNF encoder for the local rules of the 238 bound.

Every variable has a fixed number (enc) and every clause comes from a named family with parameters (tag); the Lean
side (Q9/Enc.lean) has the same numbering and the same clause generators, and proves each family sound.
Lean variable v <-> DIMACS variable v+1. Lean literal 2v (positive) / 2v+1 (negative).
"""
import itertools, json, sys

N = 9
POP = lambda u: bin(u).count('1')
BALL4 = [u for u in range(512) if POP(u) <= 4]
L3 = [u for u in range(512) if POP(u) <= 3]           # 130 vertices, ascending
PAIRS = [(a, b) for a in range(9) for b in range(a + 1, 9)]   # 36

# ---------------- variable numbering ----------------
SIZES = [('b', 512), ('ctT', 512 * 10 * 11), ('deg', 512 * 10), ('ep', 512), ('ctD', 10 * 10 * 10 * 11),
         ('ctE', 10 * 10 * 11), ('q3', 10 * 36), ('q0', 10 * 36), ('ctQ3', 10 * 37 * 38), ('ctQ0', 10 * 37 * 38),
         ('ctEP', 131 * 4), ('prof', 10 * 16), ('pos', 9), ('ctPos', 10 * 11)]
OFF = {}; _o = 0
for name, size in SIZES: OFF[name] = _o; _o += size
NVARS = _o

def ci(y):
    """Index of a profile centre: 0 for the vertex 0, a+1 for its neighbour 2^a."""
    if y == 0: return 0
    assert y & (y - 1) == 0 and y < 512, y
    return y.bit_length()

def V(name, *f):
    if name == 'b': (u,) = f; return OFF['b'] + u
    if name == 'ctT': w, i, j = f; return OFF['ctT'] + (w * 10 + i) * 11 + j
    if name == 'deg': w, d = f; return OFF['deg'] + w * 10 + d
    if name == 'ctD': y, d, i, j = f; return OFF['ctD'] + ((ci(y) * 10 + d) * 10 + i) * 11 + j
    if name == 'ep': (z,) = f; return OFF['ep'] + z
    if name == 'ctE': y, i, j = f; return OFF['ctE'] + (ci(y) * 10 + i) * 11 + j
    if name == 'q3': y, k = f; return OFF['q3'] + ci(y) * 36 + k
    if name == 'q0': y, k = f; return OFF['q0'] + ci(y) * 36 + k
    if name == 'ctQ3': y, i, j = f; return OFF['ctQ3'] + (ci(y) * 37 + i) * 38 + j
    if name == 'ctQ0': y, i, j = f; return OFF['ctQ0'] + (ci(y) * 37 + i) * 38 + j
    if name == 'ctEP': i, j = f; return OFF['ctEP'] + i * 4 + j
    if name == 'prof': y, p = f; return OFF['prof'] + ci(y) * 16 + p
    if name == 'pos': (a,) = f; return OFF['pos'] + a
    if name == 'ctPos': i, j = f; return OFF['ctPos'] + i * 11 + j
    raise KeyError(name)

P = lambda v: 2 * v          # positive literal
Ng = lambda v: 2 * v + 1     # negative literal

# ---------------- counters ----------------
# kind -> (n, Mmax, var(key,i,j), lit(key,i))
def ctr_var(kind, key, i, j):
    if kind == 'T': return V('ctT', key, i, j)
    if kind == 'D': y, d = key; return V('ctD', y, d, i, j)
    if kind == 'E': return V('ctE', key, i, j)
    if kind == 'Q3': return V('ctQ3', key, i, j)
    if kind == 'Q0': return V('ctQ0', key, i, j)
    if kind == 'EP': return V('ctEP', i, j)
    if kind == 'Pos': return V('ctPos', i, j)
def ctr_lit(kind, key, i):
    if kind == 'T': return Ng(V('b', key ^ (1 << i)))
    if kind == 'D': y, d = key; return P(V('deg', y ^ (1 << i), d))
    if kind == 'E': return P(V('ep', key ^ (1 << i)))
    if kind == 'Q3': return P(V('q3', key, i))
    if kind == 'Q0': return P(V('q0', key, i))
    if kind == 'EP': return P(V('ep', L3[i]))
    if kind == 'Pos': return P(V('pos', i))
CTR_N = {'T': 9, 'D': 9, 'E': 9, 'Q3': 36, 'Q0': 36, 'EP': 130, 'Pos': 9}
CTR_M = {'T': 10, 'D': 10, 'E': 10, 'Q3': 37, 'Q0': 37, 'EP': 3, 'Pos': 10}

def ctr_clause(kind, key, i, j, w):
    """w=0: unit s(i,0); w=5: unit -s(0,j); w=1..4: step clauses for s(i+1,j)."""
    s = lambda a, b: ctr_var(kind, key, a, b)
    if w == 0: return [P(s(i, 0))]
    if w == 5: return [Ng(s(0, j))]
    l = ctr_lit(kind, key, i)
    if w == 1: return [Ng(s(i + 1, j)), P(s(i, j)), l]
    if w == 2: return [Ng(s(i + 1, j)), P(s(i, j)), P(s(i, j - 1))]
    if w == 3: return [P(s(i + 1, j)), Ng(s(i, j))]
    if w == 4: return [P(s(i + 1, j)), Ng(s(i, j - 1)), l ^ 1]

# ---------------- definitional families ----------------
def deg_clause(w, d, c):
    D = V('deg', w, d); a = V('ctT', w, 9, d); b = V('ctT', w, 9, d + 1); x = V('b', w)
    return [[Ng(D), Ng(x)], [Ng(D), P(a)], [Ng(D), Ng(b)], [P(D), P(x), Ng(a), P(b)]][c]
def ep_clause(z, c):
    E = V('ep', z); a = V('ctT', z, 9, 8); b = V('ctT', z, 9, 9); x = V('b', z)
    return [[Ng(E), P(x)], [Ng(E), P(a)], [Ng(E), Ng(b)], [P(E), Ng(x), Ng(a), P(b)]][c]
def sq_clause(kind, y, k, c):
    a, b = PAIRS[k]; Q = V(kind, y, k)
    vs = [V('b', y ^ (1 << a)), V('b', y ^ (1 << b)), V('b', y ^ (1 << a) ^ (1 << b))]
    lit = P if kind == 'q3' else Ng
    if c < 3: return [Ng(Q), lit(vs[c])]
    return [P(Q)] + [lit(v) ^ 1 for v in vs]
def prof_conj(y, prof):
    r, K, e, q, t = prof
    L = [Ng(V('b', y)), P(V('ctT', y, 9, r)), Ng(V('ctT', y, 9, r + 1))]
    for d in range(1, 10):
        m = K.count(d); L += [P(V('ctD', y, d, 9, m)), Ng(V('ctD', y, d, 9, m + 1))]
    L += [P(V('ctE', y, 9, e)), Ng(V('ctE', y, 9, e + 1)), P(V('ctQ3', y, 36, q)), Ng(V('ctQ3', y, 36, q + 1)),
          P(V('ctQ0', y, 36, t)), Ng(V('ctQ0', y, 36, t + 1))]
    return L                                                     # 29 literals
def prof_clause(y, pid, prof, c):
    L = prof_conj(y, prof); Pv = V('prof', y, pid)
    if c < len(L): return [Ng(Pv), L[c]]
    return [P(Pv)] + [l ^ 1 for l in L]
def pos_clause(a, pset, c):
    A = V('pos', a); y = 1 << a
    if c == 0: return [Ng(A), Ng(V('b', y))]
    if c == 1: return [Ng(A)] + [P(V('prof', y, p)) for p in pset]
    return [P(A), P(V('b', y)), Ng(V('prof', y, pset[c - 2]))]

# ---------------- semantic families ----------------
def nbr(u): return [u ^ (1 << i) for i in range(9)]
def edges_in(Vs):
    S = set(Vs); return sum(1 for v in Vs for w in nbr(v) if w in S) // 2
def two_core(C):
    C = set(C)
    while True:
        bad = [v for v in C if sum(1 for w in nbr(v) if w in C) < 2]
        if not bad: return sorted(C)
        for v in bad: C.discard(v)
def boundary(C):
    S = set(C); return sorted(set(w for v in C for w in nbr(v)) - S)

class Enc:
    def __init__(self, rule, profs):
        """rule: ('star', k, pid, c) or ('cap', hid, pset, c); profs: list of (r, K tuple, e, q, t)."""
        self.rule, self.profs = rule, profs
        self.F = []; self.tags = {}
        self.build()
    def add(self, cl, tag):
        cl = list(cl); key = tuple(cl)
        if key not in self.tags: self.tags[key] = tag; self.F.append(cl)
    def counter(self, kind, key, M=None):
        n = CTR_N[kind]; M = M if M is not None else CTR_M[kind]
        for i in range(n + 1): self.add(ctr_clause(kind, key, i, 0, 0), ['ctr', kind, key, i, 0, 0])
        for j in range(1, M + 1): self.add(ctr_clause(kind, key, 0, j, 5), ['ctr', kind, key, 0, j, 5])
        for i in range(n):
            for j in range(1, M + 1):
                for w in (1, 2, 3, 4): self.add(ctr_clause(kind, key, i, j, w), ['ctr', kind, key, i, j, w])
    def build(self):
        rule, profs = self.rule, self.profs
        R3 = [u for u in range(512) if POP(u) <= 3]
        R2 = [u for u in range(512) if POP(u) <= 2]
        R1 = [u for u in range(512) if POP(u) <= 1]
        # semantic
        self.add([Ng(V('b', 0))], ['center'])
        for u in R3:
            for a, b, c in itertools.combinations(range(9), 3):
                self.add([Ng(V('b', u)), Ng(V('b', u ^ (1 << a))), Ng(V('b', u ^ (1 << b))), Ng(V('b', u ^ (1 << c)))], ['deg2', u, a, b, c])
            self.add([Ng(V('b', u))] + [P(V('b', w)) for w in nbr(u)], ['nonisol', u])
        for u in BALL4:
            if POP(u) != 4: continue
            dirs = [i for i in range(9) if (u >> i) & 1]          # in-ball neighbours (popcount 3)
            for a, b, c in itertools.combinations(dirs, 3):
                self.add([Ng(V('b', u)), Ng(V('b', u ^ (1 << a))), Ng(V('b', u ^ (1 << b))), Ng(V('b', u ^ (1 << c)))], ['deg2', u, a, b, c])
        # T counters and degree / endpoint flags on the radius-3 ball
        for w in R3:
            self.counter('T', w)
            for d in range(10):
                for c in range(4): self.add(deg_clause(w, d, c), ['deg', w, d, c])
            for c in range(4): self.add(ep_clause(w, c), ['ep', w, c])
        self.counter('EP', 0)
        self.add([Ng(V('ctEP', 130, 3))], ['ep2'])
        # profile machinery for centres at radius <= 1
        if rule[0] == 'star': centres = R1[1:]; ys_prof = {y: [rule[2]] for y in centres}
        elif rule[0] == 'excl': centres = [0]; ys_prof = {0: [rule[1]]}
        else: centres = R1; ys_prof = {y: list(rule[2]) for y in R1[1:]}; ys_prof[0] = [rule[1]]
        mq = max(p[3] for p in profs) + 1; mt = max(p[4] for p in profs) + 1
        for y in centres:
            for d in range(1, 10): self.counter('D', (y, d))
            self.counter('E', y)
            for k in range(36):
                for c in range(4):
                    self.add(sq_clause('q3', y, k, c), ['q3', y, k, c]); self.add(sq_clause('q0', y, k, c), ['q0', y, k, c])
            self.counter('Q3', y, mq); self.counter('Q0', y, mt)
            for pid in ys_prof[y]:
                for c in range(30): self.add(prof_clause(y, pid, profs[pid], c), ['prof', y, pid, c])
        pset = [rule[2]] if rule[0] == 'star' else [] if rule[0] == 'excl' else list(rule[2])
        for a in range(9 if pset else 0):
            for c in range(2 + len(pset)): self.add(pos_clause(a, pset, c), ['pos', a, c])
        if pset: self.counter('Pos', 0)
        # assertions
        if rule[0] == 'star':
            k = rule[1]
            self.add([P(V('ctT', 0, 9, k))], ['aT', k]); self.add([Ng(V('ctT', 0, 9, k + 1))], ['aT1', k])
        else:
            self.add([P(V('prof', 0, rule[1]))], ['aH'])
        if rule[0] != 'excl': self.add([P(V('ctPos', 9, rule[3] + 1))], ['aV'])
        # symmetry breaking (justified in Lean by a coordinate permutation): centre T-directions 0..k-1, the
        # counted neighbours in directions 0..c
        k = rule[1] if rule[0] == 'star' else profs[rule[1]][0]
        for i in range(9): self.add([Ng(V('b', 1 << i))] if i < k else [P(V('b', 1 << i))], ['symT', k, i])
        if rule[0] != 'excl':
            for a in range(rule[3] + 1): self.add([P(V('pos', a))], ['symP', a])
    def cut_for(self, S):
        seen = set()
        for u in sorted(S):
            if u in seen: continue
            comp = []; st = [u]
            while st:
                z = st.pop()
                if z in seen: continue
                seen.add(z); comp.append(z); st += [w for w in nbr(z) if w in S and w not in seen]
            comp.sort()
            if edges_in(comp) >= len(comp):
                core = two_core(comp)
                assert core and len(core) < 240
                return [Ng(V('b', v)) for v in core], ['core', core]
            if all(POP(z) <= 3 for z in comp):
                return [Ng(V('b', v)) for v in comp] + [P(V('b', w)) for w in boundary(comp)], ['long', comp]
        return None

def dimacs(cl): return [(l >> 1) + 1 if l % 2 == 0 else -((l >> 1) + 1) for l in cl]
def undimacs(cl): return [2 * (abs(x) - 1) + (0 if x > 0 else 1) for x in cl]

def solve(enc, solver='cd19', save=None, tl=None):
    from pysat.solvers import Solver
    sv = Solver(name=solver, bootstrap_with=[dimacs(c) for c in enc.F], with_proof=bool(save))
    ncut = 0
    while True:
        if not sv.solve():
            if save:
                with open(save + '.cnf', 'w') as f:
                    f.write(f'p cnf {NVARS} {len(enc.F)}\n')
                    for c in enc.F: f.write(' '.join(map(str, dimacs(c))) + ' 0\n')
                open(save + '.drup', 'w').write('\n'.join(sv.get_proof()) + '\n')
                json.dump([[list(k), v] for k, v in enc.tags.items()], open(save + '.tags.json', 'w'))
            return 'UNSAT', ncut
        m = sv.get_model(); S = set(u for u in BALL4 if m[V('b', u)] > 0)
        cut = enc.cut_for(S)
        if cut is None: return 'SAT', S
        enc.add(cut[0], cut[1]); sv.add_clause(dimacs(cut[0])); ncut += 1
