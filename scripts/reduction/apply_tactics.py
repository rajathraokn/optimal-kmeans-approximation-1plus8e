"""Replace a tactic proof by the single automation tactic that Screen.lean found for its statement,
when that saves lines. Each edited module must then be recompiled; revert any theorem that fails.
Usage: apply_tactics.py ROOT CONSTANTS SCREEN_OUT [--only NAME ...]
Prints `module<TAB>name<TAB>saved_lines` for every edit.
"""
import sys, os, re, collections
root, ctsv, sout = sys.argv[1:4]
only = set(sys.argv[sys.argv.index('--only') + 1:]) if '--only' in sys.argv else None
TACS = {'omega', 'simp_all', 'norm_num', 'linarith', 'positivity', 'grind', 'aesop'}
rng = {}
for l in open(ctsv):
    r = l.rstrip('\n').split('\t')
    if int(r[4]) > 0:
        rng[r[1]] = (r[0], int(r[4]), int(r[5]))
hits = [l.rstrip('\n').split('\t') for l in open(sout) if l.split('\t')[0] in TACS]
per = collections.defaultdict(list)
for t, n in hits:
    if n in rng and (only is None or n in only):
        m, a, b = rng[n]
        per[m].append((a, b, t, n))
for m, items in per.items():
    p = os.path.join(root, 'src', m + '.lean')
    L = open(p, encoding='utf8').read().split('\n')
    for a, b, t, n in sorted(items, reverse=True):
        seg = L[a - 1:b]
        k = next((i for i, s in enumerate(seg) if re.search(r':=\s*by\b', s)), None)
        if k is None:
            continue
        line = seg[k]
        j = re.search(r':=\s*by\b', line).start()
        new = line[:j] + ':= by ' + t
        if len(seg) - 1 - k < 1:
            continue                     # proof already fits on the statement line
        L[a - 1:b] = seg[:k] + [new]
        print(f'{m}\t{n}\t{len(seg) - 1 - k}')
    open(p, 'w', encoding='utf8').write('\n'.join(L))
