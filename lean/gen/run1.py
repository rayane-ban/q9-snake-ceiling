import sys, time, json
sys.path.insert(0, '.')
import enc as E
def parse(s):
    r, K, e, q, t = s.split('|'); return (int(r), tuple(int(x) for x in K.split(',')) if K else (), int(e), int(q), int(t))
k = int(sys.argv[1]); prof = parse(sys.argv[2]); c = int(sys.argv[3]); save = sys.argv[4] if len(sys.argv) > 4 else None
t0 = time.time(); enc = E.Enc(('star', k, 0, c), [prof]); t1 = time.time()
res = E.solve(enc, 'cd19', save)
print(sys.argv[1:4], 'clauses', len(enc.F), 'build %.1fs' % (t1 - t0), 'solve %.1fs' % (time.time() - t1), res[0], res[1] if res[0] == 'UNSAT' else '')
