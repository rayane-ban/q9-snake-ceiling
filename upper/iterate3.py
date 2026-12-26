#!/usr/bin/env python3
"""Cutting-plane loop with host-capacity rules (capsat.py) on top of the star rules, at s vertices.
Families from the 240 team: only those given by the environment (lp240 DROP/NOPURE). Rules are kept in
hostcap_rules_<s>.json: each {k, P: [profiles], caps: {host profile: c}}; a host without a computed cap uses the trivial
cap (its number of T-neighbours whose degree occurs in P). Usage: iterate2.py s rounds"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, os, time
from collections import Counter
sys.path.insert(0, HERE)
import lp240
from multiprocessing import Pool
NW = int(os.environ.get("NW", 3)); PSIZE = int(os.environ.get("PSIZE", 6))
from iterate import rules_from_cache
from capsat import host_cap
s = int(sys.argv[1]); rounds = int(sys.argv[2]); TL = float(os.environ.get('TL', 60))
FN = os.path.join(HERE, f'hostcap_rules_{s}.json')
def pk(p): return f'{p[0]}|{",".join(map(str,p[1]))}|{p[2]}|{p[3]}|{p[4]}'
def unpk(sk): r, K, e, q, t = sk.split('|'); return (int(r), tuple(int(c) for c in K.split(',')) if K else (), int(e), int(q), int(t))
HR = json.load(open(FN)) if os.path.exists(FN) else []
def as_lambda(rule):
    k = rule['k']; Pset = set(rule['P']); degs = sorted(set(unpk(x)[0] for x in Pset)); caps = rule['caps']
    return dict(name=f"host{k}:" + ';'.join(sorted(Pset)), rhs=0,
        f=f"lambda r,K,e,q,t,_P={sorted(Pset)!r},_C={caps!r},_D={degs!r}: ((K.count({k}) if '|'.join([str(r),','.join(map(str,K)),str(e),str(q),str(t)]) in _P else 0) - ((_C.get('|'.join([str(r),','.join(map(str,K)),str(e),str(q),str(t)]), sum(1 for d in K if d in _D))) if r=={k} else 0))")
def save(): json.dump(HR, open(FN, 'w'), indent=0)
def capjob(h, Pk, tl): return host_cap(h, [unpk(p) for p in Pk], tl=tl)[0]
if __name__ != '__main__': raise SystemExit
for rd in range(rounds):
    rules = rules_from_cache() + [as_lambda(x) for x in HR]; t0 = time.time()
    res, P = lp240.solve(s, rules)
    if res.status != 0:
        print(f'round {rd}: LP INFEASIBLE at s={s} -> no snake with {s} vertices ({s-1} edges); {len(HR)} host rules', flush=True); break
    x = {pk(p): v for v, p in zip(res.x, P) if v > 1e-7}
    print(f'round {rd}: feasible ({time.time()-t0:.0f}s), {len(HR)} host rules; top: ' + '; '.join(f'{v:.1f} {k}' for k, v in sorted(x.items(), key=lambda a: -a[1])[:5]), flush=True)
    sup = {k: unpk(k) for k in x}; new_work = 0
    # 1) tighten existing rules on new support hosts (in parallel)
    todo = [(ri, hk) for ri, rule in enumerate(HR) for hk, h in sup.items() if h[0] == rule['k'] and hk not in rule['caps']]
    with Pool(NW) as pool:
        outs = pool.starmap(capjob, [(sup[hk], HR[ri]['P'], TL) for ri, hk in todo])
    for (ri, hk), c in zip(todo, outs): HR[ri]['caps'][hk] = c; new_work += 1
    # 2) new rule per host degree k: P = the heaviest support neighbours of degree-k hosts
    for k in range(2, 10):
        hosts = [hk for hk, h in sup.items() if h[0] == k]
        if not hosts: continue
        load = sorted(((Counter(h[1])[k] * x[hk], hk) for hk, h in sup.items() if Counter(h[1])[k]), reverse=True)
        Pk = sorted(hk for _, hk in load[:PSIZE])
        if not Pk or any(sorted(r['P']) == Pk and r['k'] == k for r in HR): continue
        rule = dict(k=k, P=Pk, caps={})
        with Pool(NW) as pool:
            outs = pool.starmap(capjob, [(sup[hk], Pk, TL) for hk in hosts])
        for hk, c in zip(hosts, outs): rule['caps'][hk] = c; new_work += 1
        lhs = sum(Counter(unpk(p)[1])[k] * x[p] for p in Pk); rhs = sum(rule['caps'][hk] * x[hk] for hk in hosts)
        HR.append(rule); save()
        print(f'   new host rule k={k} |P|={len(Pk)}: load {lhs:.2f} vs capacity {rhs:.2f}', flush=True)
    save()
    if new_work == 0: print('no new work; stopping', flush=True); break
