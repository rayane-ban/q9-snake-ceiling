#!/usr/bin/env python3
"""Resumable sweep: corner capacities for the unmarked (3,3) owner pattern at every possible corner profile (T-degree
>= 7, at least two degree-3 T-neighbours, t >= 1), saved as one corner rule in cornercap_rules_<s>.json every 30 caps.
Rerun to continue. Usage: NW=3 TL=30 fillcorners.py s"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, os, json
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, HERE)
import lp240
from capsat import corner_cap
s = int(sys.argv[1]); NW = int(os.environ.get('NW', 3)); TL = float(os.environ.get('TL', 30))
FC = os.path.join(HERE, f'cornercap_rules_{s}.json')
OWN = '2|3,3|0|1|1'
def pk(p): return f'{p[0]}|{",".join(map(str,p[1]))}|{p[2]}|{p[3]}|{p[4]}'
def job(h): return pk(h), corner_cap(h, [(2, (3, 3), 0, 1, 1)], tl=TL)[0]
if __name__ == '__main__':
    lp240.EMAX = 1 if s % 2 == 0 else 2
    CR = json.load(open(FC)) if os.path.exists(FC) else []
    rule = next((r for r in CR if r['P'] == [OWN]), None)
    if rule is None: rule = dict(P=[OWN], caps={}); CR.append(rule)
    todo = [p for p in lp240.profiles() if p[0] >= 7 and Counter(p[1])[3] >= 2 and p[4] >= 1 and pk(p) not in rule['caps']]
    todo.sort(key=lambda p: (-p[4], -Counter(p[1])[3]))
    done = 0
    with Pool(NW) as pool:
        for k, c in pool.imap_unordered(job, todo):
            rule['caps'][k] = c; done += 1
            if done % 30 == 0:
                json.dump(CR, open(FC, 'w'), indent=0); print(f'{done}/{len(todo)} corners', flush=True)
    json.dump(CR, open(FC, 'w'), indent=0); print('done', done, flush=True)
