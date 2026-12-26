#!/usr/bin/env python3
"""Greedy deletion: find a small subset of star rules that keeps the LP infeasible at s. Writes rules_minimal_<s>.json."""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json
sys.path.insert(0, HERE)
import lp240
from iterate import rules_from_cache
s = int(sys.argv[1]); rules = rules_from_cache()
assert lp240.solve(s, rules)[0].status != 0, 'feasible with all rules'
keep = list(rules)
for r in list(rules):
    trial = [x for x in keep if x is not r]
    if lp240.solve(s, trial)[0].status != 0: keep = trial
print(f'{len(keep)} of {len(rules)} rules suffice at s={s}:')
for r in keep: print('  ', r['name'])
import os; json.dump(keep, open(f'rules_minimal_{s}' + ('_nopure' if os.environ.get('NOPURE') else '') + '.json', 'w'), indent=1)
