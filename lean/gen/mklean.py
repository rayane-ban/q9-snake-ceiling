#!/usr/bin/env python3
"""Turn one solved job (cnf + tags + lrat from runall.py) into a Lean file that the kernel checks.

The file holds the rule (Spec), the tags of the clauses the proof uses, and the RUP lemmas with their hints.
Before writing, every used clause is regenerated from its tag by a Python copy of Lean's `gen` and compared with
the clause that the SAT solver saw, so the Lean check cannot fail on a mismatch.
Usage: mklean.py CERTDIR TAG LEANNAME OUT.lean
"""
import json, sys
from collections import Counter
sys.set_int_max_str_digits(0)
sys.path.insert(0, '.')
import enc as E

def L(xs): return '[' + ','.join(map(str, xs)) + ']'
def pk(xs):
    n = 0
    for x in xs:
        assert 0 <= x < 262144; n = n * 262144 + x
    return f'({len(xs)}, {n})'

def spec_of(rule, profs):
    if rule[0] == 'star':
        return dict(kind=0, k=rule[1], c=rule[3], hid=0, profs=profs, pset=[0])
    if rule[0] == 'cap':
        return dict(kind=1, k=profs[0][0], c=rule[3], hid=0, profs=profs, pset=list(rule[2]))
    return dict(kind=2, k=profs[0][0], c=0, hid=0, profs=profs, pset=[])

def lean_prof(p):
    r, K, e, q, t = p
    return f'⟨{r}, {L(K)}, {e}, {q}, {t}⟩'

def lean_spec(s):
    return (f"{{ kind := {s['kind']}, k := {s['k']}, c := {s['c']}, hid := {s['hid']}, "
            f"profs := [{', '.join(lean_prof(p) for p in s['profs'])}], pset := {L(s['pset'])} }}")

CKMAP = {'T': 'T', 'D': 'D', 'E': 'E', 'Q3': 'Q3', 'Q0': 'Q0', 'EP': 'EP', 'Pos': 'Pos'}

def to_lean_tag(tag):
    """Returns (lean text, tag tuple for the Python gen mirror)."""
    k = tag[0]
    if k == 'ctr':
        _, kind, key, i, j, w = tag
        if kind == 'D': a, b = key
        elif kind in ('EP', 'Pos'): a, b = 0, 0
        else: a, b = key, 0
        return f'.ctr .{CKMAP[kind]} {a} {b} {i} {j} {w}', ('ctr', kind, a, b, i, j, w)
    if k == 'deg': return f'.deg {tag[1]} {tag[2]} {tag[3]}', tuple(tag)
    if k == 'ep': return f'.ep {tag[1]} {tag[2]}', tuple(tag)
    if k == 'q3': return f'.sq3 {tag[1]} {tag[2]} {tag[3]}', tuple(tag)
    if k == 'q0': return f'.sq0 {tag[1]} {tag[2]} {tag[3]}', tuple(tag)
    if k == 'prof': return f'.prof {tag[1]} {tag[2]} {tag[3]}', tuple(tag)
    if k == 'pos': return f'.pos {tag[1]} {tag[2]}', tuple(tag)
    if k == 'center': return '.center', ('center',)
    if k == 'deg2': return f'.deg2 {tag[1]} {tag[2]} {tag[3]} {tag[4]}', tuple(tag)
    if k == 'nonisol': return f'.nonisol {tag[1]}', tuple(tag)
    if k == 'ep2': return '.ep2', ('ep2',)
    if k == 'core': return f'.core {L(tag[1])}', ('core', tuple(tag[1]))
    if k == 'long':
        B = E.boundary(tag[1]); return f'.long {L(tag[1])} {L(B)}', ('long', tuple(tag[1]), tuple(B))
    if k == 'aT': return '.aT', ('aT',)
    if k == 'aT1': return '.aT1', ('aT1',)
    if k == 'aH': return '.aH', ('aH',)
    if k == 'aV': return '.aV', ('aV',)
    if k == 'symT': return f'.symT {tag[2]}', ('symT', tag[2])
    if k == 'symP': return f'.symP {tag[1]}', ('symP', tag[1])
    raise KeyError(k)

# ---- Python mirror of Lean's gen ----
P, Ng, V = E.P, E.Ng, E.V
def neg(l): return l + 1 if l % 2 == 0 else l - 1
def nb(u, i): return u ^ (1 << i)
def ck_var(kind, a, b, i, j):
    return {'T': lambda: V('ctT', a, i, j), 'D': lambda: V('ctD', a, b, i, j), 'E': lambda: V('ctE', a, i, j),
            'Q3': lambda: V('ctQ3', a, i, j), 'Q0': lambda: V('ctQ0', a, i, j), 'EP': lambda: V('ctEP', i, j),
            'Pos': lambda: V('ctPos', i, j)}[kind]()
def ck_lit(kind, a, b, i):
    return {'T': lambda: Ng(V('b', nb(a, i))), 'D': lambda: P(V('deg', nb(a, i), b)), 'E': lambda: P(V('ep', nb(a, i))),
            'Q3': lambda: P(V('q3', a, i)), 'Q0': lambda: P(V('q0', a, i)), 'EP': lambda: P(V('ep', E.L3[i])),
            'Pos': lambda: P(V('pos', i))}[kind]()
def prof_conj(y, p):
    r, K, e, q, t = p
    L_ = [Ng(V('b', y)), P(V('ctT', y, 9, r)), Ng(V('ctT', y, 9, r + 1))]
    for d in range(1, 10):
        m = list(K).count(d); L_ += [P(V('ctD', y, d, 9, m)), Ng(V('ctD', y, d, 9, m + 1))]
    L_ += [P(V('ctE', y, 9, e)), Ng(V('ctE', y, 9, e + 1)), P(V('ctQ3', y, 36, q)), Ng(V('ctQ3', y, 36, q + 1)),
           P(V('ctQ0', y, 36, t)), Ng(V('ctQ0', y, 36, t + 1))]
    return L_
def gen(s, t):
    k = t[0]
    if k == 'ctr':
        _, kind, a, b, i, j, w = t
        sv = lambda i, j: ck_var(kind, a, b, i, j); l = lambda i: ck_lit(kind, a, b, i)
        if w == 0: return [P(sv(i, 0))]
        if w == 1: return [Ng(sv(i + 1, j)), P(sv(i, j)), l(i)]
        if w == 2: return [Ng(sv(i + 1, j)), P(sv(i, j)), P(sv(i, j - 1))]
        if w == 3: return [P(sv(i + 1, j)), Ng(sv(i, j))]
        if w == 4: return [P(sv(i + 1, j)), Ng(sv(i, j - 1)), neg(l(i))]
        return [Ng(sv(0, j))]
    if k == 'deg': return E.deg_clause(t[1], t[2], t[3])
    if k == 'ep': return E.ep_clause(t[1], t[2])
    if k in ('q3', 'q0'): return E.sq_clause(k, t[1], t[2], t[3])
    if k == 'prof':
        y, p, c = t[1:]; L_ = prof_conj(y, s['profs'][p]); Pv = V('prof', y, p)
        return [Ng(Pv), L_[c]] if c < 27 else [P(Pv)] + [neg(l) for l in L_]
    if k == 'pos':
        a, c = t[1:]; y = 1 << a; A = V('pos', a)
        if c == 0: return [Ng(A), Ng(V('b', y))]
        if c == 1: return [Ng(A)] + [P(V('prof', y, p)) for p in s['pset']]
        return [P(A), P(V('b', y)), Ng(V('prof', y, s['pset'][c - 2]))]
    if k == 'center': return [Ng(V('b', 0))]
    if k == 'deg2': u, a, b, c = t[1:]; return [Ng(u), Ng(nb(u, a)), Ng(nb(u, b)), Ng(nb(u, c))]
    if k == 'nonisol': u = t[1]; return [Ng(u)] + [P(nb(u, i)) for i in range(9)]
    if k == 'ep2': return [Ng(V('ctEP', 130, 3))]
    if k == 'core': return [Ng(v) for v in t[1]]
    if k == 'long': return [Ng(v) for v in t[1]] + [P(w) for w in t[2]]
    if k == 'aT': return [P(V('ctT', 0, 9, s['k']))]
    if k == 'aT1': return [Ng(V('ctT', 0, 9, s['k'] + 1))]
    if k == 'aH': return [P(V('prof', 0, s['hid']))]
    if k == 'aV': return [P(V('ctPos', 9, s['c'] + 1))]
    if k == 'symT': i = t[1]; return [Ng(V('b', 1 << i))] if i < s['k'] else [P(V('b', 1 << i))]
    if k == 'symP': return [P(V('pos', t[1]))]
    raise KeyError(k)

def build(certdir, tag, rule, profs):
    tags = json.load(open(f'{certdir}/{tag}.tags.json'))
    F = [c for c, _ in tags]
    steps = []
    for line in open(f'{certdir}/{tag}.lrat'):
        t = line.split()
        if not t or t[1] == 'd': continue
        z = t.index('0', 1); steps.append((int(t[0]), [int(x) for x in t[1:z]], [int(x) for x in t[z + 1:-1]]))
        if z == 1: break
    m0 = len(F)
    freq = Counter(h for _, _, hs in steps for h in hs if h <= m0)
    used = sorted(freq, key=lambda c: (-freq[c], c)); pos = {c: k for k, c in enumerate(used)}   # often used first
    lit = lambda l: 2 * (abs(l) - 1) + (0 if l > 0 else 1)

    lem, hin = [], []; nxt = len(used)
    for i, ls, hs in steps:
        assert all(h > 0 for h in hs)
        hin.append([pos[h] for h in hs]); lem.append([lit(l) for l in ls]); pos[i] = nxt; nxt += 1
    assert lem and lem[-1] == []
    s = spec_of(rule, [tuple(p) if not isinstance(p, tuple) else p for p in profs])
    s['profs'] = [(p[0], tuple(p[1]), p[2], p[3], p[4]) for p in s['profs']]
    ltags, gens = [], []
    for c in used:
        clause, ptag = tags[c - 1]
        txt, mt = to_lean_tag(ptag)
        g = gen(s, mt)
        assert sorted(set(g)) == sorted(set(clause)) and len(set(g)) == len(g), (ptag, g, clause)
        ltags.append(txt); gens.append(g)
    # compact numbering: variables of the used clauses, most often seen in hinted clauses first
    w = Counter()
    for _, _, hs in steps:
        for h in hs:
            if h <= m0:
                for l in gens[pos[h]]: w[l >> 1] += 1
    for g in gens:
        for l in g: w[l >> 1] += 0
    order = sorted(w, key=lambda v: (-w[v], v)); dense = {v: k for k, v in enumerate(order)}
    dl = lambda l: 2 * dense[l >> 1] + (l & 1)
    core = [[dl(l) for l in g] for g in gens]
    lemd = [[dl(lit_back(l)) for l in c] for c in lem]
    return s, ltags, order, core, lemd, hin
def lit_back(l): return l

def chunks(xs, k=64): return [xs[i:i + k] for i in range(0, len(xs), k)]

def write(path, name, s, ltags, order, core, lem, hin):
    with open(path, 'w') as f:
        f.write('module\n\npublic import Q9.EncSound\n\n@[expose] public section\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n')
        f.write(f'namespace Q9.Cert.{name}\nopen Q9.Enc\n\n')
        f.write(f'def spec : Spec := {lean_spec(s)}\n\n')
        f.write('noncomputable def tags : List Tag := [\n  ' + ',\n  '.join(ltags) + ']\n\n')
        f.write('noncomputable def vmap : List (Nat × Nat) := [\n  ' + ',\n  '.join(pk(x) for x in chunks(order)) + ']\n\n')
        f.write('noncomputable def core : List (Nat × Nat) := [\n  ' + ',\n  '.join(pk(x) for x in core) + ']\n\n')
        f.write('noncomputable def lem : List (Nat × Nat) := [\n  ' + ',\n  '.join(pk(x) for x in lem) + ']\n\n')
        f.write('noncomputable def hin : List (Nat × Nat) := [\n  ' + ',\n  '.join(pk(x) for x in hin) + ']\n\n')
        f.write('theorem ok : certOKD spec tags vmap core lem hin = true := by decide +kernel\n\n')
        f.write('theorem sound (inS : Nat → Bool) (h : Hyp spec inS) : False :=\n  refuteD spec inS h tags vmap core lem hin ok\n\n')
        f.write(f'end Q9.Cert.{name}\n')

if __name__ == '__main__':
    certdir, tag, name, out = sys.argv[1:5]
    man = {m['tag']: m for m in json.load(open(f'{certdir}/manifest.json'))}
    m = man[tag]
    s, ltags, order, core, lem, hin = build(certdir, tag, m['rule'], m['profs'])
    write(out, name, s, ltags, order, core, lem, hin)
    print(name, 'core', len(ltags), 'vars', len(order), 'lemmas', len(lem), 'hints', sum(map(len, hin)))
