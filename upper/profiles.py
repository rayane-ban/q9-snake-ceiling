#!/usr/bin/env python3
"""Local profiles of exterior vertices (T = complement of the snake S) in real snakes, in the notation of the 240 proof:
r = T-degree, e = adjacent endpoints, q = squares whose only T corner is x, t = all-T squares through x,
K = sorted T-degrees of x's T-neighbours. Checks the global identities used by that proof, then prints the
most common profiles. Usage: profiles.py known191.txt"""
import sys, itertools, collections
n = 9; N = 1 << n
def path(ts):
    v = 0; P = [0]
    for b in ts: v ^= 1 << b; P.append(v)
    return P
tot = collections.Counter(); rdist = collections.Counter(); nsn = 0
for line in open(sys.argv[1]):
    ts = list(map(int, line.split(':')[1].split()))
    P = path(ts); S = set(P); s = len(P); ends = {P[0], P[-1]}
    T = [x for x in range(N) if x not in S]
    r = {x: sum((x ^ (1 << i)) not in S for i in range(n)) for x in T}
    sq = 0; checks = dict(q=0, e=0, r=0, t=0)
    for x in T:
        e = sum((x ^ (1 << i)) in ends for i in range(n))
        q = t = 0
        for i, j in itertools.combinations(range(n), 2):
            a, b, c = x ^ (1 << i), x ^ (1 << j), x ^ (1 << i) ^ (1 << j)
            ins = (a in S) + (b in S) + (c in S)
            if ins == 3: q += 1
            if ins == 0: t += 1
        K = tuple(sorted(r[x ^ (1 << i)] for i in range(n) if (x ^ (1 << i)) not in S))
        checks['q'] += q; checks['e'] += e; checks['r'] += r[x]; checks['t'] += t
        tot[(r[x], e, q, t, K)] += 1; rdist[r[x]] += 1
    nsn += 1
    assert checks['q'] == s - 2 and checks['e'] == 16 and checks['r'] == 4606 - 16 * s, checks
print(f'{nsn} snakes, identities sum q = s-2, sum e = 16, sum r = 4606-16s all hold')
print('T-degree distribution per snake:', {k: round(v / nsn, 1) for k, v in sorted(rdist.items())})
print('most common profiles (r,e,q,t,K) per snake:')
for k, v in tot.most_common(12): print(f'  {k}: {v / nsn:.1f}')
k227 = sum(v for k, v in tot.items() if k[0] == 3 and k[3] == 1 and k[4] == (2, 2, 7))
print(f'r=3, t=1, K=(2,2,7) per snake: {k227 / nsn:.2f}  (the 239 LP witness puts about 92 here)')
