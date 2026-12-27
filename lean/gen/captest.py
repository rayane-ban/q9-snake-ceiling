import sys, time, subprocess
sys.path.insert(0, '.')
import enc as E
prof = (6, (3, 3, 3, 3, 3, 3), 0, 0, 0)
# centre has profile prof: cap rule with empty neighbour set requirement c=-1 -> use Pset=[0] and c=-1? encode as 'cap' with c = -1: ctPos(9,0) true trivially
enc = E.Enc(('cap', 0, [0], -1), [prof])
t0 = time.time(); res = E.solve(enc, 'cd19', '/tmp/cp')
subprocess.run(['/tmp/tools/drat-trim/drat-trim', '/tmp/cp.cnf', '/tmp/cp.drup', '-L', '/tmp/cp.lrat'], capture_output=True)
hints = steps = 0
for line in open('/tmp/cp.lrat'):
    t = line.split()
    if not t or t[1] == 'd': continue
    z = t.index('0', 1); steps += 1; hints += len(t) - z - 2
print(res, 'steps', steps, 'hints', hints, '%.1fs' % (time.time() - t0))
