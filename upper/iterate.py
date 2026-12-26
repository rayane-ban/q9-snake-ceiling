#!/usr/bin/env python3
"""Cutting-plane loop on top of the rebuilt 240 LP. Solve at s vertices; for each profile p in the support of the
LP solution and each T-degree k among p's T-neighbours, ask SAT (star test, radius-4 ball) how many neighbours of
profile p one vertex of T-degree k can have. A cap c below k gives the valid inequality
   n_k(p) * x_p  <=  c * (number of T vertices of T-degree k),
because every p-site has n_k(p) neighbours of degree k and each such vertex hosts at most c p-sites.
Rules are cached in rules_star.json. Stops when the LP becomes infeasible (a new bound) or no new cut applies.
Usage: iterate.py s rounds"""
HERE = __import__('os').path.dirname(__import__('os').path.abspath(__file__))
import sys, json, os, time
from collections import Counter
sys.path.insert(0, HERE)
import lp240
from pairsat import Model
CACHE = os.path.join(HERE, 'rules_star.json')
cache = json.load(open(CACHE)) if os.path.exists(CACHE) else {}
def key(k, p): return f'{k}|{p[0]}|{",".join(map(str,p[1]))}|{p[2]}|{p[3]}|{p[4]}'
def star_cap(k, p, tl=300):
    kk = key(k, p)
    if kk in cache: return cache[kk]['cap']
    cap = 0; status = 'exact'
    for j in range(1, k + 1):
        m = Model(4); X = m.X; m.cls.append([-X[0]])
        for i in range(9): m.cls.append([(-1 if i < k else 1) * X[1 << i]])
        for i in range(j): m.profile(1 << i, *p)
        res, _ = m.solve(tlimit=tl)
        if res == 'SAT': cap = j; continue
        if res == 'TIMEOUT': cap = k; status = f'timeout at {j}'
        break
    cache[kk] = dict(cap=cap, status=status); json.dump(cache, open(CACHE, 'w'), indent=0)
    return cap
def rules_from_cache():
    out = []
    for kk, v in cache.items():
        if kk.startswith('exist|'): continue
        k, r, K, e, q, t = kk.split('|'); k = int(k); p = (int(r), tuple(map(int, K.split(','))), int(e), int(q), int(t))
        nk = Counter(p[1])[k]
        if v['cap'] < k and nk:
            out.append(dict(f=f"lambda r,K,e,q,t: ({nk} if (r,K,e,q,t)=={p!r} else 0) - ({v['cap']} if r=={k} else 0)", rhs=0, name=kk))
    return out
def main():
  s = int(sys.argv[1]); rounds = int(sys.argv[2])
  for rd in range(rounds):
      rules = rules_from_cache(); t0 = time.time()
      res, P = lp240.solve(s, rules)
      if res.status != 0:
          print(f'round {rd}: LP INFEASIBLE at s={s} with {len(rules)} star rules -> no snake with {s} vertices ({s-1} edges)', flush=True); break
      sup = sorted([(x, p) for x, p in zip(res.x, P) if x > 1e-6], reverse=True)
      print(f'round {rd}: feasible with {len(rules)} rules ({time.time()-t0:.1f}s); support {len(sup)}; top: ' + '; '.join(f'{x:.1f} r={p[0]} K={p[1]} e={p[2]} q={p[3]} t={p[4]}' for x, p in sup[:4]), flush=True)
      new = 0
      for x, p in sup:
          for k in sorted(set(p[1])):
              if k < 2 or key(k, p) in cache: continue
              c = star_cap(k, p); new += 1
              if c < k: print(f'   cap: a T-degree-{k} vertex hosts at most {c} neighbours of profile {p}', flush=True)
      if new == 0: print('no new rules to test; stopping'); break

if __name__ == "__main__": main()
