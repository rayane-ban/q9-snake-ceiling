# Splits each large claim file Q9/Cert/N.lean into Q9/Cert/N/Base.lean (spec, tags, lemmas), Q9/Cert/N/P<g>.lean
# (at most GROUP chunk checks each) and a short Q9/Cert/N.lean (the last chunk check and `sound`). Declaration names do
# not change. Lean's memory grows with every chunk checked in one file, so smaller files keep the peak near 3 GB.
import os, re, sys
root = sys.argv[1] if len(sys.argv) > 1 else '.'
GROUP = int(sys.argv[2]) if len(sys.argv) > 2 else 6
d = os.path.join(root, 'Q9/Cert')
for f in sorted(os.listdir(d)):
    if not f.endswith('.lean'):
        continue
    n = f[:-5]
    s = open(os.path.join(d, f)).read()
    chunks = re.findall(r'(noncomputable def ch(\d+) : Chunk := .*?\ntheorem c\2 : .*?\n)', s, re.S)
    if len(chunks) <= GROUP:
        continue
    head_end = s.index('noncomputable def ch0')
    head = s[:head_end]
    tail = s[s.index('theorem specok'):]
    hdr = head[:head.index('namespace ')]
    body = head[head.index('namespace '):]
    ns = body.split('\n')[0]
    opens = body.split('\n')[1]
    decls = '\n'.join(body.split('\n')[2:])
    lemmas = tail[:tail.index('theorem hend')]
    rest = tail[tail.index('theorem hend'):]
    os.makedirs(os.path.join(d, n), exist_ok=True)
    open(os.path.join(d, n, 'Base.lean'), 'w').write(hdr + ns + '\n' + opens + '\n' + decls + lemmas + f'end Q9.Cert.{n}\n')
    sub = hdr.replace('public import Q9.EncSound', f'public import Q9.Cert.{n}.Base')
    parts = []
    for g in range(0, len(chunks), GROUP):
        pn = f'P{g // GROUP}'
        parts.append(pn)
        txt = '\n'.join(c[0] for c in chunks[g:g + GROUP])
        open(os.path.join(d, n, pn + '.lean'), 'w').write(sub + ns + '\n' + opens + '\n\n' + txt + f'\nend Q9.Cert.{n}\n')
    imps = '\n'.join(f'public import Q9.Cert.{n}.{p}' for p in parts)
    main = hdr.replace('public import Q9.EncSound', imps) + ns + '\n' + opens + '\n\n' + rest
    open(os.path.join(d, f), 'w').write(main)
    print(n, len(chunks), 'chunks ->', len(parts), 'parts')
