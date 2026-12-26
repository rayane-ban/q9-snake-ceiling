#!/usr/bin/env python3
"""Compute host capacities for every possible host profile of low T-degree (k <= KMAX) in each host rule of
hostcap_rules_<s>.json, so that no low-degree host falls back to the trivial cap. Usage: NW=3 KMAX=4 fillcaps.py s"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, os, json
from multiprocessing import Pool
sys.path.insert(0, HERE)
import lp240
from capsat import host_cap
s = int(sys.argv[1]); NW = int(os.environ.get('NW', 3)); KMAX = int(os.environ.get('KMAX', 4)); TL = float(os.environ.get('TL', 60))
FN = os.path.join(HERE, f'hostcap_rules_{s}.json')
def pk(p): return f'{p[0]}|{",".join(map(str,p[1]))}|{p[2]}|{p[3]}|{p[4]}'
def unpk(sk): r, K, e, q, t = sk.split('|'); return (int(r), tuple(int(c) for c in K.split(',')) if K else (), int(e), int(q), int(t))
def job(h, Pk): return host_cap(h, [unpk(p) for p in Pk], tl=TL)[0]
if __name__ == '__main__':
    lp240.EMAX = 1 if s % 2 == 0 else 2
    prof = lp240.profiles(); HR = json.load(open(FN)); total = 0
    for ri, rule in enumerate(HR):
        if rule['k'] > KMAX: continue
        degs = set(unpk(p)[0] for p in rule['P'])
        todo = [p for p in prof if p[0] == rule['k'] and pk(p) not in rule['caps'] and any(d in degs for d in p[1])]
        if not todo: continue
        with Pool(NW) as pool: outs = pool.starmap(job, [(p, rule['P']) for p in todo])
        for p, c in zip(todo, outs): rule['caps'][pk(p)] = c
        total += len(todo); json.dump(HR, open(FN, 'w'), indent=0)
        print(f'rule {ri} (k={rule["k"]}): {len(todo)} hosts filled, total {total}', flush=True)
