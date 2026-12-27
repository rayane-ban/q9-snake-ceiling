#!/usr/bin/env python3
"""Chunked Lean certificate for one solved job (see Q9/RupC.lean).
Usage: mklean2.py CERTDIR TAG LEANNAME OUT.lean [HMAX]"""
import json, sys
sys.set_int_max_str_digits(0)
sys.path.insert(0, '.')
import mklean as M

def pk(xs): return M.pk(xs)
def chunks(xs, k=64): return [xs[i:i + k] for i in range(0, len(xs), k)] or [[]]

def build(certdir, tag, rule, profs, hmax):
    tags = json.load(open(f'{certdir}/{tag}.tags.json'))
    F = [c for c, _ in tags]; m0 = len(F)
    steps = []
    for line in open(f'{certdir}/{tag}.lrat'):
        t = line.split()
        if not t or t[1] == 'd': continue
        z = t.index('0', 1); steps.append((int(t[0]), [int(x) for x in t[1:z]], [int(x) for x in t[z + 1:-1]]))
        if z == 1: break
    lit = lambda l: 2 * (abs(l) - 1) + (0 if l > 0 else 1)
    used = sorted({h for _, _, hs in steps for h in hs if h <= m0})
    cpos = {c: k for k, c in enumerate(used)}
    lpos = {}
    lem, refs = [], []
    for j, (i, ls, hs) in enumerate(steps):
        refs.append([('T', cpos[h]) if h <= m0 else ('L', lpos[h]) for h in hs]); lem.append([lit(l) for l in ls]); lpos[i] = j
    assert lem[-1] == []
    s = M.spec_of(rule, profs)
    s['profs'] = [(p[0], tuple(p[1]), p[2], p[3], p[4]) for p in s['profs']]
    ltags = []
    for c in used:
        clause, ptag = tags[c - 1]
        txt, mt = M.to_lean_tag(ptag)
        g = M.gen(s, mt)
        assert sorted(set(g)) == sorted(set(clause)) and len(set(g)) == len(g), (ptag, g, clause)
        ltags.append(txt)
    # chunks by hint count
    chs = []; st = 0
    while st < len(lem):
        en = st; n = 0
        while en < len(lem) and (en == st or n + len(refs[en]) <= hmax):
            n += len(refs[en]); en += 1
        T = sorted({p for j in range(st, en) for k, p in refs[j] if k == 'T'})
        Lc = sorted({p for j in range(st, en) for k, p in refs[j] if k == 'L' and p < st})
        loc = {('T', p): q for q, p in enumerate(T)}
        loc.update({('L', p): len(T) + q for q, p in enumerate(Lc)})
        for j in range(st, en): loc[('L', j)] = len(T) + len(Lc) + (j - st)
        hints = [[loc[r] for r in refs[j]] for j in range(st, en)]
        chs.append((T, Lc, st, en, hints)); st = en
    return s, ltags, lem, chs

def write(path, name, s, ltags, lem, chs):
    with open(path, 'w') as f:
        f.write('module\n\npublic import Q9.EncSound\n\n@[expose] public section\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n')
        f.write(f'namespace Q9.Cert.{name}\nopen Q9.Enc Q9.Rup\n\n')
        f.write(f'def spec : Spec := {M.lean_spec(s)}\n\n')
        f.write('noncomputable def tags : List Tag := [\n  ' + ',\n  '.join(ltags) + ']\n\n')
        f.write('noncomputable def lem : List (Nat × Nat) := [\n  ' + ',\n  '.join(pk(x) for x in lem) + ']\n\n')
        for k, (T, Lc, st, en, hints) in enumerate(chs):
            f.write(f'noncomputable def ch{k} : Chunk := ⟨[{", ".join(pk(x) for x in chunks(T))}],\n  '
                    f'[{", ".join(pk(x) for x in chunks(Lc))}], {st}, {en},\n  [' + ',\n  '.join(pk(x) for x in hints) + ']⟩\n\n')
            f.write(f'theorem c{k} : chunkOK (validTag spec) (gen spec) tags lem ch{k} = true := by decide +kernel\n\n')
        f.write('theorem specok : specOK spec = true := by decide +kernel\n\n')
        f.write('theorem hlast : lemAt lem (lem.length - 1) = [] := by decide +kernel\n\n')
        f.write('theorem hpos : 0 < lem.length := by decide +kernel\n\n')
        f.write(f'theorem hend : ch{len(chs) - 1}.en = lem.length := by decide +kernel\n\n')
        chain = 'chain_nil hend'
        for k in reversed(range(len(chs))): chain = f'chain_cons rfl c{k} ({chain})'
        f.write(f'theorem sound (inS : Nat → Bool) (h : Hyp spec inS) : False :=\n  refuteC spec inS h tags lem '
                f'[{", ".join(f"ch{k}" for k in range(len(chs)))}] specok\n    ({chain}) hlast hpos\n\n')
        f.write(f'end Q9.Cert.{name}\n')

if __name__ == '__main__':
    certdir, tag, name, out = sys.argv[1:5]
    hmax = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    man = {m['tag']: m for m in json.load(open(f'{certdir}/manifest.json'))}
    m = man[tag]
    s, ltags, lem, chs = build(certdir, tag, m['rule'], m['profs'], hmax)
    write(out, name, s, ltags, lem, chs)
    print(name, 'core', len(ltags), 'lemmas', len(lem), 'hints', sum(len(h) for c in chs for h in c[4]), 'chunks', len(chs))
