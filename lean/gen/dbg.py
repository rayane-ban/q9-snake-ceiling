import sys, time
sys.path.insert(0, '.')
import enc as E
from pysat.solvers import Solver
enc = E.Enc(('star', 7, 0, 0), [(3, (1, 1, 7), 0, 0, 0)])
print('clauses', len(enc.F), flush=True)
sv = Solver(name='cd19', bootstrap_with=[E.dimacs(c) for c in enc.F])
t0 = time.time(); n = 0; kinds = {'cyc': 0, 'long': 0}
while time.time() - t0 < 150:
    r = sv.solve()
    if not r: print('UNSAT after', n, 'cuts', kinds, '%.1fs' % (time.time() - t0)); break
    m = sv.get_model(); S = set(u for u in E.BALL4 if m[E.V('b', u)] > 0)
    cut = enc.cut_for(S)
    if cut is None: print('SAT!', sorted(S)); break
    kinds[cut[1][0]] += 1
    enc.add(cut[0], cut[1]); sv.add_clause(E.dimacs(cut[0])); n += 1
    if n % 200 == 0: print(n, kinds, len(S), '%.1fs' % (time.time() - t0), flush=True)
else: print('timeout', n, kinds)
