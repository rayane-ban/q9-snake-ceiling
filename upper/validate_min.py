#!/usr/bin/env python3
"""Soundness check for SAT star caps: in real snakes, count for every T vertex w of T-degree k how many of its
T-neighbours have profile p, and compare with the cap. Any real count above a cap means the encoder is wrong.
Usage: validate_caps.py files..."""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, itertools, collections
n = 9; N = 1 << n
caps = json.load(open(os.path.join(HERE, 'rules_star_min241.json')))
want = {}
for kk, v in caps.items():
    k, r, K, e, q, t = kk.split('|'); want[(int(k), (int(r), tuple(map(int, K.split(','))), int(e), int(q), int(t)))] = v['cap']
profset = set(p for _, p in want)
worst = collections.defaultdict(int); seen_prof = collections.Counter(); nsn = 0
def trans(line):
    s = line.split(':')[1] if ':' in line else line
    return [int(c) for c in s.replace(',', ' ').split()]
for fn in sys.argv[1:]:
    for line in open(fn):
        if not line.strip(): continue
        try: ts = trans(line)
        except ValueError: continue
        P = [0]
        for b in ts: P.append(P[-1] ^ (1 << b))
        S = set(P); ends = {P[0], P[-1]}
        if len(S) != len(P): continue
        T = [x for x in range(N) if x not in S]
        r = {x: sum((x ^ (1 << i)) not in S for i in range(n)) for x in T}
        prof = {}
        for x in T:
            e = sum((x ^ (1 << i)) in ends for i in range(n)); q = t = 0
            for i, j in itertools.combinations(range(n), 2):
                c = (x ^ (1 << i) in S) + (x ^ (1 << j) in S) + (x ^ (1 << i) ^ (1 << j) in S)
                q += c == 3; t += c == 0
            prof[x] = (r[x], tuple(sorted(r[x ^ (1 << i)] for i in range(n) if (x ^ (1 << i)) not in S)), e, q, t)
            if prof[x] in profset: seen_prof[prof[x]] += 1
        for w in T:
            cnt = collections.Counter(prof[w ^ (1 << i)] for i in range(n) if (w ^ (1 << i)) not in S)
            for p, c in cnt.items():
                if (r[w], p) in want: worst[(r[w], p)] = max(worst[(r[w], p)], c)
        nsn += 1
bad = [(kp, worst[kp], want[kp]) for kp in worst if worst[kp] > want[kp]]
print(f'{nsn} snakes; {len(seen_prof)} of {len(profset)} capped profiles occur in them; {len(worst)} of {len(want)} caps exercised')
print('violations:', bad if bad else 'none')
tight = [(kp, worst[kp]) for kp in worst if worst[kp] == want[kp]]
print(f'caps met exactly by a real snake: {len(tight)}')
