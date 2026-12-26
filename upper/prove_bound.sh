#!/bin/bash
# Full proof pipeline for one bound: s = vertex count refuted; uses rules_min_$s.json and hostcap_rules_$s.json.
# Writes prove_$s/ logs: farkas, independent JS check, host-cap proofs (3 checkers + cuts), second host encoder,
# star rules (second encoder + 3 checkers), real-snake check. Marker prove_$s/DONE at the end.
s=$1; cd "$(dirname "$0")"; D=prove_$s; mkdir -p $D
export NOPURE=1 DROP="G1;G2;G4;G5;J2,6;J3,2;J3,9;J7,5;J8,3"
python3 farkas.py $s rules_min_$s.json > $D/farkas.log 2>&1; cp farkas_$s.json $D/farkas_$s.json
python3 - $s <<'PY'
import json, sys, os
sys.path.insert(0, '.')
from capsat import tag_of, OUT
s = sys.argv[1]; D = f'prove_{s}'
rules = json.load(open(f'rules_min_{s}.json')); HR = json.load(open(f'hostcap_rules_{s}.json')); cache = json.load(open('rules_star.json'))
def unpk(sk):
    r,K,e,q,t = sk.split('|'); return (int(r), tuple(int(c) for c in K.split(',')) if K else (), int(e), int(q), int(t))
S, H, C, jobs = [], [], [], []
for ru in rules:
    nm = ru['name']
    if nm.startswith('corner'):
        Pn = sorted(nm.split(':')[1].split(';')); CRl = json.load(open(f'cornercap_rules_{s}.json'))
        cr = [x for x in CRl if sorted(x['P']) == Pn][0]; C.append(dict(P=sorted(cr['P']), caps=cr['caps']))
        P = [unpk(p) for p in cr['P']]
        for hk, c in cr['caps'].items():
            h = unpk(hk); dflt = min(h[4], sum(1 for d in h[1] if d in (2, 3, 4)))
            if c < dflt: jobs.append(dict(kind='corner', h=hk, P=cr['P'], c=c, base=f'{OUT}/c{tag_of(h, P, c+1)}'))
        continue
    if nm.startswith('host'):
        k = int(nm[4:nm.index(':')]); Pn = sorted(nm.split(':')[1].split(';'))
        hr = [x for x in HR if x['k'] == k and sorted(x['P']) == Pn][0]; H.append(dict(k=k, P=sorted(hr['P']), caps=hr['caps']))
        P = [unpk(p) for p in hr['P']]; degs = set(p[0] for p in P)
        for hk, c in hr['caps'].items():
            h = unpk(hk)
            if c < sum(1 for d in h[1] if d in degs): jobs.append(dict(k=k, h=hk, P=hr['P'], c=c, base=f'{OUT}/{tag_of(h, P, c+1)}'))
    else:
        k, rest = nm.split('|', 1); S.append([int(k), rest, cache[nm]['cap']])
json.dump(dict(star=S, host=H, corner=C, names=[r['name'] for r in rules]), open(f'{D}/spec.json', 'w'), indent=0)
json.dump(jobs, open(f'{D}/hostjobs.json', 'w'), indent=0)
open(f'{D}/hostbases.txt', 'w').write(''.join(j['base'] + '\n' for j in jobs))
json.dump([r for r in rules if not r['name'].startswith('host')], open(f'{D}/star_rules.json', 'w'))
from capsat import build, build_corner, run
for j in jobs:      # regenerate the proof file of any cap whose file was not kept during the search
    if not os.path.exists(j['base'] + '.cnf'):
        bld = build_corner if j.get('kind') == 'corner' else build
        res = run(bld(unpk(j['h']), [unpk(p) for p in j['P']], j['c'] + 1), 7200, save=j['base'])
        assert res == 'UNSAT', (j, res)
print(len(S), 'star', len(H), 'host rules', len(jobs), 'host caps to prove', all(os.path.exists(j['base'] + '.cnf') for j in jobs))
PY
node indep/check.js $D/farkas_$s.json $D/spec.json > $D/indep.log 2>&1
bash checkall.sh < $D/hostbases.txt > $D/hostcaps_std.log 2>&1
python3 - $s > $D/hostcaps_enc2.log 2>&1 <<'PY'
import json, sys
sys.path.insert(0, '.')
from capsat2 import check, check_corner
def unpk(sk):
    r,K,e,q,t = sk.split('|'); return (int(r), tuple(int(c) for c in K.split(',')) if K else (), int(e), int(q), int(t))
for jb in json.load(open(f'prove_{sys.argv[1]}/hostjobs.json')):
    f = check_corner if jb.get('kind') == 'corner' else check
    print(jb.get('kind', 'host'), jb['h'], 'cap', jb['c'], 'second encoder at cap+1:', f(unpk(jb['h']), [unpk(p) for p in jb['P']], jb['c'] + 1, tl=3600), flush=True)
PY
python3 recheck.py $D/star_rules.json > $D/star_enc2.log 2>&1
python3 - $s <<'PY' | bash checkall.sh > $D/star_std.log 2>&1
import json, sys
for k, prof, cap in json.load(open(f'prove_{sys.argv[1]}/spec.json'))['star']:
    r, K, e, q, t = prof.split('|')
    print(f'certs/k{k}_j{cap+1}_r{r}_K{K.replace(",", "-")}_e{e}q{q}t{t}')
PY
python3 validate_host.py $D/spec.json $SNAKES/known191.txt $SNAKES/len186.txt $SNAKES/len187.txt $SNAKES/len188.txt $SNAKES/len189.txt $SNAKES/len190.txt $SNAKES/len191.txt > $D/realdata.log 2>&1
echo DONE > $D/DONE
