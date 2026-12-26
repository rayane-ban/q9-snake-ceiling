import sys
from pysat.formula import CNF
from pysat.solvers import Solver
base, name = sys.argv[1], sys.argv[2]
f = CNF(from_file=base + '.cnf')
try:
    sv = Solver(name=name, bootstrap_with=f.clauses, with_proof=True)
except Exception as ex:
    print(name, 'no proof support:', ex); sys.exit()
r = sv.solve(); print(name, 'SAT' if r else 'UNSAT')
if not r:
    open(base + f'.{name}.drup', 'w').write('\n'.join(sv.get_proof()) + '\n')
