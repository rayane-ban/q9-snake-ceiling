#!/usr/bin/env python3
"""Check a star-test certificate written by star2.py: (1) every cycle cut is sound: its vertex set spans at least as
many hypercube edges as vertices, so selecting all of it would put a cycle inside the snake; (2) the DRUP proof
derives the empty clause from the CNF by reverse unit propagation, lemma by lemma. Usage: checkcert.py base"""
import sys, json
base = sys.argv[1]
cnf = []
for line in open(base + '.cnf'):
    if line.startswith(('c', 'p')) or not line.strip(): continue
    cnf.append([int(x) for x in line.split()[:-1]])
cuts = json.load(open(base + '.cuts.json'))
for comp in cuts:
    if isinstance(comp, dict):   # long-snake cut: a whole S component within distance 3 (130 vertices < 241)
        cs = set(comp['closed']); assert all(bin(v).count('1') <= 3 for v in cs), 'closed cut leaves distance 3'
        assert set(comp['boundary']) == set(v ^ (1 << i) for v in cs for i in range(9)) - cs, 'boundary wrong'
        continue
    cs = set(comp); edges = sum(1 for v in comp for i in range(9) if (v ^ (1 << i)) in cs) // 2
    assert edges >= len(comp), 'unsound cut'
# RUP check with a simple watched-literal-free propagator (fine for these sizes)
from collections import defaultdict
db = {}; occ = defaultdict(set); cid = 0
def add(c):
    global cid
    cid += 1; db[cid] = c
    for l in c: occ[l].add(cid)
    return cid
def delete(c):
    key = sorted(c)
    for i in list(occ[c[0]] if c else []):
        if sorted(db[i]) == key:
            for l in db[i]: occ[l].discard(i)
            del db[i]; return
def propagate(assign):
    # assign: set of true literals; returns True on conflict
    queue = list(assign)
    while queue:
        l = queue.pop()
        for i in list(occ[-l]):
            c = db[i]; unassigned = None; sat = False; nun = 0
            for x in c:
                if x in assign: sat = True; break
                if -x not in assign: nun += 1; unassigned = x
            if sat: continue
            if nun == 0: return True
            if nun == 1: assign.add(unassigned); queue.append(unassigned)
    return False
def units():
    a = set()
    for c in db.values():
        if len(c) == 1: a.add(c[0])
    return a
for c in cnf: add(c)
n_lem = 0
PROOF = sys.argv[2] if len(sys.argv) > 2 else base + '.drup'
for line in open(PROOF):
    tok = line.split()
    if not tok: continue
    if tok[0] == 'd':
        delete([int(x) for x in tok[1:-1]]); continue
    lem = [int(x) for x in tok[:-1]]
    a = units() | set(-x for x in lem)
    if any(-x in a for x in a): ok = True
    else: ok = propagate(a)
    assert ok, f'lemma {n_lem} not RUP: {lem}'
    n_lem += 1
    if not lem: print(f'{base.split("/")[-1]}: {len(cuts)} cuts sound, {n_lem} lemmas RUP, empty clause derived: VERIFIED'); break
    add(lem)
else:
    print('proof ended without the empty clause: NOT VERIFIED')
