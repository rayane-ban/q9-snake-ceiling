#!/usr/bin/env python3
"""Parallel proof pipeline for one bound (after prove_bound.sh has written prove_<s>/spec.json and hostjobs.json):
regenerate missing capacity proof files, run the three standard checkers + cut check on each, run the second encoder on
each, recheck star rules (second encoder + three checkers), then the independent JS certificate check and the real-snake
test. Usage: NW=2 prove_par.py s"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, os, json, subprocess
from multiprocessing import Pool
sys.path.insert(0, HERE)
os.chdir(HERE)
s = sys.argv[1]; D = f'prove_{s}'; NW = int(os.environ.get('NW', 2))
jobs = json.load(open(f'{D}/hostjobs.json'))
def unpk(sk):
    r,K,e,q,t = sk.split('|'); return (int(r), tuple(int(c) for c in K.split(',')) if K else (), int(e), int(q), int(t))
def one(jb):
    from capsat import build, build_corner, run
    from capsat2 import check, check_corner
    corner = jb.get('kind') == 'corner'; h = unpk(jb['h']); P = [unpk(p) for p in jb['P']]; j = jb['c'] + 1
    if not os.path.exists(jb['base'] + '.cnf'):
        res = run((build_corner if corner else build)(h, P, j), 7200, save=jb['base'])
        if res != 'UNSAT': return f"{jb['h']} REGEN {res}"
    p = jb['base'] + ('.cd19.drup' if os.path.exists(jb['base'] + '.cd19.drup') else '.g4.drup')
    std = subprocess.run(['bash', 'stdcheck.sh', jb['base'], p], capture_output=True, text=True).stdout.strip()
    cut = subprocess.run(['python3', 'cutcheck.py', jb['base']], capture_output=True, text=True).stdout.strip()
    enc2 = (check_corner if corner else check)(h, P, j, tl=3600)
    ok = std.count('VERIFIED') == 3 and 'sound and present' in cut and enc2 == 'UNSAT'
    return f"{'OK' if ok else 'PROBLEM'} | {jb.get('kind','host')} {jb['h']} cap {jb['c']} | {std} | {cut} | second encoder: {enc2}"
if __name__ == '__main__':
    with Pool(NW) as pool, open(f'{D}/caps_check.log', 'w') as f:
        for line in pool.imap_unordered(one, jobs): f.write(line + '\n'); f.flush()
    subprocess.run(f'python3 recheck.py {D}/star_rules.json > {D}/star_enc2.log 2>&1', shell=True)
    spec = json.load(open(f'{D}/spec.json'))
    bases = []
    for k, prof, cap in spec['star']:
        r, K, e, q, t = prof.split('|'); bases.append(f'{os.getcwd()}/certs/k{k}_j{cap+1}_r{r}_K{K.replace(",", "-")}_e{e}q{q}t{t}')
    subprocess.run(f'bash checkall.sh > {D}/star_std.log 2>&1', shell=True, input='\n'.join(bases) + '\n', text=True)
    subprocess.run(f'node indep/check.js {D}/farkas_{s}.json {D}/spec.json > {D}/indep.log 2>&1', shell=True)
    subprocess.run(f'python3 validate_host.py {D}/spec.json $SNAKES/known191.txt $SNAKES/len186.txt $SNAKES/len187.txt $SNAKES/len188.txt $SNAKES/len189.txt $SNAKES/len190.txt $SNAKES/len191.txt > {D}/realdata.log 2>&1', shell=True)
    open(f'{D}/DONE', 'w').write('DONE\n')
