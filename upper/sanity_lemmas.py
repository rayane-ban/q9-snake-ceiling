#!/usr/bin/env python3
"""Sanity tests for lemmas.py: configurations that real snakes contain must come out SAT."""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, itertools
sys.path.insert(0, HERE)
import lemmas
from lemmas import Ball, n
from pysat.card import CardEnc, EncType
out = {}
for p in [(2, '3,3', 0, 2, 0), (3, '2,3,4', 0, 0, 0), (2, '2,4', 0, 1, 1), (2, '2,3', 1, 0, 1), (2, '2,3', 0, 1, 0)]:
    out[str(p)] = lemmas.L_prof(*p)['result']
# an owner exists at some degree-7..9 corner (no bound on m)
for r in (7, 8, 9):
    b = Ball(); b.F.append([-b.s[0]]); b.F += [[(-1 if i < r else 1) * b.s[1 << i]] for i in range(n)]
    fl = []
    for a, d in itertools.combinations(range(r), 2):
        x = (1 << a) | (1 << d); fl += [b.flag(x, 2, 0, 1, 1, tdirs=(a, d)), b.flag(x, 2, 1, 0, 1, tdirs=(a, d))]
    b.F.append(fl); out[f'owner at r={r}'] = b.solve(f'sanity_owner_r{r}')['result']
# an A vertex exists with an endpoint corner
b = Ball(); u = 0; b.F.append([b.END[u]]); b.F.append([b.s[1 << 8]])
fl = [b.flag((1 << a) | (1 << c), 2, 0, 1, 0, tdirs=(a, c)) for a, c in itertools.combinations(range(8), 2)]
b.F.append(fl); out['one A at an endpoint'] = b.solve('sanity_A1')['result']
print(json.dumps(out, indent=1))
