#!/usr/bin/env python3
"""Check that every cut clause in a certificate is sound and appears in its CNF. Two kinds:
 cycle cut: vertex set V with at least |V| hypercube edges inside -> not all of V in S (clause: OR of -s[v]);
 long-snake cut: S component C inside distance 3 (<= 130 vertices) with boundary N(C)\\C -> some boundary vertex in S.
Variable numbers of s[v] are read from the CNF header comment-free convention used by the encoders: s[v] = index of v
in the ball order + 1 (ball = vertices of weight <= 4 in increasing order). Usage: cutcheck.py base"""
import sys, json
n = 9; B = [v for v in range(1 << n) if bin(v).count('1') <= 4]; S = {v: i + 1 for i, v in enumerate(B)}
base = sys.argv[1]; cuts = json.load(open(base + '.cuts.json'))
clauses = set()
for line in open(base + '.cnf'):
    if line.startswith(('c', 'p')) or not line.strip(): continue
    clauses.add(tuple(sorted(int(x) for x in line.split()[:-1])))
for c in cuts:
    if isinstance(c, dict):
        cs = set(c['closed']); assert all(bin(v).count('1') <= 3 for v in cs)
        bnd = set(v ^ (1 << i) for v in cs for i in range(n)) - cs; assert bnd == set(c['boundary'])
        # C must be connected for the argument (a whole component); check it
        st = [next(iter(cs))]; seen = set()
        while st:
            z = st.pop()
            if z in seen: continue
            seen.add(z); st += [z ^ (1 << i) for i in range(n) if (z ^ (1 << i)) in cs]
        assert seen == cs, 'closed set not connected'
        cl = tuple(sorted([-S[v] for v in cs] + [S[w] for w in bnd]))
    else:
        cs = set(c); assert sum(1 for v in cs for i in range(n) if (v ^ (1 << i)) in cs) // 2 >= len(cs), 'unsound cycle cut'
        cl = tuple(sorted(-S[v] for v in cs))
    assert cl in clauses, 'cut clause missing from CNF'
print(f'{base.split("/")[-1]}: {len(cuts)} cuts sound and present')
