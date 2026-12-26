#!/usr/bin/env python3
"""Recheck every star rule in a rule file with the independent encoder star2.py (cap+1 must be UNSAT), then make a
CaDiCaL proof of that UNSAT and verify it with checkcert.py. Usage: recheck.py rules.json"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, subprocess, os
D = HERE
rules = json.load(open(sys.argv[1])); cache = json.load(open(f'{D}/rules_star.json'))
ok = bad = 0
for rl in rules:
    k, r, K, e, q, t = rl['name'].split('|'); cap = cache[rl['name']]['cap']
    out = subprocess.run(['python3', f'{D}/star2.py', k, str(cap + 1), r, K, e, q, t], capture_output=True, text=True, timeout=3600).stdout.strip().splitlines()
    res = json.loads(out[-1]) if out else {'result': 'ERROR'}
    if res['result'] != 'UNSAT':
        print('MISMATCH', rl['name'], 'cap', cap, res, flush=True); bad += 1; continue
    base = res['cert']
    subprocess.run(['python3', f'{D}/resolve_proof.py', base, 'cd19'], capture_output=True, timeout=3600)
    chk = subprocess.run(['python3', f'{D}/checkcert.py', base, base + '.cd19.drup'], capture_output=True, text=True, timeout=7200).stdout.strip()
    v = 'VERIFIED' in chk; ok += v; bad += (not v)
    print(rl['name'], 'cap', cap, 'independent UNSAT, proof', 'verified' if v else 'NOT verified: ' + chk[-200:], flush=True)
print(f'done: {ok} verified, {bad} problems')
