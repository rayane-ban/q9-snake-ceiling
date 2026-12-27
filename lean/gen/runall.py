import sys, json, time, subprocess, os
sys.path.insert(0, '.')
import enc as E
def parse(s):
    r, K, e, q, t = s.split('|'); return (int(r), tuple(int(x) for x in K.split(',')) if K else (), int(e), int(q), int(t))
OUT = sys.argv[1]; os.makedirs(OUT, exist_ok=True)
jobs = []
spec = json.load(open('../../upper/bounds/s240_238edges/spec238.json'))
hjobs = json.load(open('../../upper/bounds/s240_238edges/hostcap_jobs_240.json'))
rules = json.load(open('../rules_238.json')); names = [r['name'] for r in rules]
for k, prof, cap in spec['star']:
    if f'{k}|{prof}' not in names: continue
    if cap == 0 and parse(prof)[1].count(k) and k == 3 and parse(prof)[0] == 6: jobs.append((f'excl_{prof}', ('excl', 0), [parse(prof)]))
    else: jobs.append((f'star_{k}_{prof}', ('star', k, 0, cap), [parse(prof)]))
for h in spec['host']:
    nm = 'host%d:%s' % (h['k'], ';'.join(h['P']))
    if nm not in names: continue
    for j in hjobs:
        if j['k'] == h['k'] and j['P'] == h['P'] and j['c'] < j['triv']:
            profs = [parse(j['h'])] + [parse(p) for p in h['P']]
            jobs.append((f"cap_{h['k']}_{j['h']}", ('cap', 0, list(range(1, len(profs))), j['c']), profs))
print(len(jobs), 'jobs', flush=True)
manifest = []
for name, rule, profs in jobs:
    tag = name.replace('|', '_').replace(',', '-')
    t0 = time.time(); enc = E.Enc(rule, profs); res = E.solve(enc, 'cd19', f'{OUT}/{tag}')
    lr = f'{OUT}/{tag}.lrat'
    subprocess.run(['/tmp/tools/drat-trim/drat-trim', f'{OUT}/{tag}.cnf', f'{OUT}/{tag}.drup', '-L', lr], capture_output=True)
    hints = steps = 0
    if os.path.exists(lr):
        for line in open(lr):
            t = line.split()
            if not t or t[1] == 'd': continue
            z = t.index('0', 1); steps += 1; hints += len(t) - z - 2
    print(name, rule[0], 'c=%s' % (rule[3] if len(rule) > 3 else '-'), res, 'steps', steps, 'hints', hints, '%.1fs' % (time.time() - t0), flush=True)
    manifest.append(dict(name=name, tag=tag, rule=rule, profs=profs, steps=steps, hints=hints))
json.dump(manifest, open(f'{OUT}/manifest.json', 'w'), indent=1)
