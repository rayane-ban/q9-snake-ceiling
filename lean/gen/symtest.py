import sys, time, subprocess, os
sys.path.insert(0, '.')
import enc as E
def parse(s):
    r, K, e, q, t = s.split('|'); return (int(r), tuple(int(x) for x in K.split(',')) if K else (), int(e), int(q), int(t))
k, prof, c = int(sys.argv[1]), parse(sys.argv[2]), int(sys.argv[3])
enc = E.Enc(('star', k, 0, c), [prof])
for i in range(9): enc.add([E.Ng(E.V('b', 1 << i))] if i < k else [E.P(E.V('b', 1 << i))], ['symT', i])
for a in range(c + 1): enc.add([E.P(E.V('pos', a))], ['symP', a])
t0 = time.time(); res = E.solve(enc, 'cd19', '/tmp/sym'); 
subprocess.run(['/tmp/tools/drat-trim/drat-trim', '/tmp/sym.cnf', '/tmp/sym.drup', '-L', '/tmp/sym.lrat'], capture_output=True)
hints = steps = 0
for line in open('/tmp/sym.lrat'):
    t = line.split()
    if not t or t[1] == 'd': continue
    z = t.index('0', 1); steps += 1; hints += len(t) - z - 2
print(sys.argv[1:4], res, 'steps', steps, 'hints', hints, '%.1fs' % (time.time() - t0))
