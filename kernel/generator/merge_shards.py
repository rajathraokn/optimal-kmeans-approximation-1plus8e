"""Inline every leaf certificate module (KRB<b>S<s>M<k>) into the module that imports it.

replay_kernel.py writes one module per ten subtree theorems. Each leaf module has a single importer,
an H (hole-chunk) or Close (slab) module. This script moves the theorems into that importer,
deletes the leaf modules and removes them from lakefile.toml. It changes no theorem statement or
proof; the theorems are only checked in a different file.
Usage: python3 kernel/generator/merge_shards.py ROOT [--dry-run] [--only PARENT ...]
"""
import os, re, sys
root = sys.argv[1]
dry = '--dry-run' in sys.argv
only = set(sys.argv[sys.argv.index('--only') + 1:]) if '--only' in sys.argv else None
gen = os.path.join(root, 'kernel', 'generated')
LEAF = re.compile(r'^KRB\d+S\d+M\d+$')
BOILER = {'import ReplayCore', '', 'namespace KReplay', 'set_option maxRecDepth 100000',
          'set_option maxHeartbeats 0', 'end KReplay'}

def leaf_theorems(m):
    lines = open(os.path.join(gen, m + '.lean')).read().split('\n')
    thms = [l for l in lines if l.startswith('theorem ')]
    rest = [l for l in lines if not l.startswith('theorem ') and l not in BOILER]
    if rest:
        raise SystemExit(f'{m}: unexpected line {rest[0][:80]!r}')
    return thms

removed = []
for f in sorted(os.listdir(gen)):
    if not f.endswith('.lean'): continue
    p = f[:-5]
    if only is not None and p not in only: continue
    lines = open(os.path.join(gen, f)).read().split('\n')
    leaves = [l.split()[1] for l in lines if l.startswith('import ') and LEAF.match(l.split()[1])]
    if not leaves: continue
    thms = []
    for m in leaves:
        thms += leaf_theorems(m)
    out = [l for l in lines if not (l.startswith('import ') and LEAF.match(l.split()[1]))]
    k = out.index('set_option maxHeartbeats 0')
    out[k + 1:k + 1] = [''] + thms
    removed += leaves
    if not dry:
        open(os.path.join(gen, f), 'w').write('\n'.join(out))
print(f'{len(removed)} leaf modules inlined')
if dry: sys.exit(0)
for m in removed:
    os.remove(os.path.join(gen, m + '.lean'))
lf = os.path.join(root, 'lakefile.toml')
t = open(lf).read()
rs = set(removed)
t = '\n'.join(l for l in t.split('\n') if l.strip().rstrip(',').strip('"') not in rs)
t = t.replace(',\n]', '\n]')
open(lf, 'w').write(t)
