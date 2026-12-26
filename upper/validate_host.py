#!/usr/bin/env python3
"""Real-data check of the 238 / 237 rules and lemmas on known Q9 snakes: host-capacity caps, star caps, the endpoint
rule (A corner is an endpoint, at most one per endpoint) and the owner rule G3 per corner. Any violation means an
encoder bug. Usage: validate_host.py spec.json files..."""
import sys, json, itertools, collections
n = 9; N = 1 << n
spec = json.load(open(sys.argv[1]))
def pk(p): return f'{p[0]}|{",".join(map(str,p[1]))}|{p[2]}|{p[3]}|{p[4]}'
star = [(k, prof, cap) for k, prof, cap in spec['star']]
host = [(h['k'], set(h['P']), h['caps'], set(int(x.split('|')[0]) for x in h['P'])) for h in spec['host']]
corner = [(set(c['P']), c['caps']) for c in spec.get('corner', [])]
viol = collections.Counter(); exercised = collections.Counter(); nsn = 0
def trans(line):
    s = line.split(':')[1] if ':' in line else line
    return [int(c) for c in s.replace(',', ' ').split()]
for fn in sys.argv[2:]:
    for line in open(fn):
        if not line.strip(): continue
        try: ts = trans(line)
        except ValueError: continue
        P = [0]
        for b in ts: P.append(P[-1] ^ (1 << b))
        S = set(P)
        if len(S) != len(P): continue
        ends = {P[0], P[-1]}; T = [x for x in range(N) if x not in S]
        r = {x: sum((x ^ (1 << i)) not in S for i in range(n)) for x in T}; prof = {}
        for x in T:
            e = sum((x ^ (1 << i)) in ends for i in range(n)); q = t = 0
            for i, j in itertools.combinations(range(n), 2):
                c = (x ^ (1 << i) in S) + (x ^ (1 << j) in S) + (x ^ (1 << i) ^ (1 << j) in S); q += c == 3; t += c == 0
            prof[x] = pk((r[x], tuple(sorted(r[x ^ (1 << i)] for i in range(n) if (x ^ (1 << i)) not in S)), e, q, t))
        for w in T:
            nb = [prof[w ^ (1 << i)] for i in range(n) if (w ^ (1 << i)) not in S]
            for k, prf, cap in star:
                if r[w] == k:
                    c = sum(1 for p in nb if p == prf)
                    if c: exercised[('star', k, prf)] += 1
                    if c > cap: viol[('star', k, prf)] += 1
            for hi, (k, Pset, caps, degs) in enumerate(host):
                if r[w] != k: continue
                c = sum(1 for p in nb if p in Pset); cap = caps.get(prof[w], sum(1 for p in nb if int(p.split('|')[0]) in degs))
                if c: exercised[('host', hi)] += 1
                if c > cap: viol[('host', hi, prof[w])] += 1
        # endpoint rule and owner rule
        Acnt = collections.Counter()
        for x in T:
            rr, K, e, q, t = prof[x].split('|')
            if (rr, e, q, t) == ('2', '0', '1', '0'):
                a, b = [i for i in range(n) if (x ^ (1 << i)) not in S]; c = x ^ (1 << a) ^ (1 << b)
                if c not in ends: viol['A corner not an endpoint'] += 1
                Acnt[c] += 1
        if any(v > 1 for v in Acnt.values()): viol['two A at one endpoint'] += 1
        own = collections.Counter()
        for x in T:
            rr, K, e, q, t = prof[x].split('|')
            if rr == '2' and (e, q, t) in (('0', '1', '1'), ('1', '0', '1')):
                a, b = [i for i in range(n) if (x ^ (1 << i)) not in S]; c = x ^ (1 << a) ^ (1 << b)
                if c in S: viol['owner corner in S'] += 1; continue
                own[c] += 2 if e == '0' else 1
        for ci, (Pset, caps) in enumerate(corner):
            cnt = collections.Counter()
            for x in T:
                if prof[x] in Pset:
                    a, b = [i for i in range(n) if (x ^ (1 << i)) not in S]; cnt[x ^ (1 << a) ^ (1 << b)] += 1
            for c, w in cnt.items():
                if c in S: viol['corner rule: owner corner in S'] += 1; continue
                K = [int(z) for z in prof[c].split('|')[1].split(',')]
                cap = caps.get(prof[c], min(int(prof[c].split('|')[4]), sum(1 for d in K if d in (2, 3, 4)))) if r[c] >= 7 else 0
                exercised[('corner', ci)] += 1
                if w > cap: viol[('corner', ci, prof[c])] += 1
        for c, w in own.items():
            K = [int(z) for z in prof[c].split('|')[1].split(',')]
            m = sum(1 for d in K if d in (2, 3, 4))
            if r[c] <= 6 or w > m: viol['G3 corner bound'] += 1
        nsn += 1
print(f'{nsn} snakes; rules exercised: {len(exercised)}; violations: {dict(viol) if viol else "none"}')
