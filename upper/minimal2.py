#!/usr/bin/env python3
"""Greedy deletion from a given rule file; keeps the LP infeasible at s. Usage: NOPURE=1 minimal2.py s in.json out.json"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json
sys.path.insert(0, HERE)
import lp240
s = int(sys.argv[1]); keep = json.load(open(sys.argv[2]))
assert lp240.solve(s, keep)[0].status != 0
for r in list(keep):
    trial = [x for x in keep if x is not r]
    if lp240.solve(s, trial)[0].status != 0: keep = trial; print('dropped', r['name'], len(keep), flush=True)
json.dump(keep, open(sys.argv[3], 'w'), indent=1); print('kept', len(keep), [r['name'] for r in keep], flush=True)
