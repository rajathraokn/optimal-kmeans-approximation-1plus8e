"""Remove src theorems whose stored type is identical to another src theorem's.

For each group of theorems with structurally equal types (from Dups.lean output), keep one copy
that is not private and whose module does not create an import cycle, delete the others, rewrite
every use of a deleted copy (positions from the .ilean files) to the kept name, and add an import of
the kept copy's module where needed.
Usage: dedup.py ROOT CONSTANTS SOURCES_JSON FROZEN_FILE DUPS_TSV [--apply]
"""
import json, os, re, sys, collections

root, ctsv, sjson, frozenf, dtsv = sys.argv[1:6]
apply = '--apply' in sys.argv
cur = json.load(open(sjson)); info = cur['info']; src = set(cur['src'])
frozen = {l.strip() for l in open(frozenf) if l.strip() and not l.startswith('#')}
rng = {}
for l in open(ctsv):
    r = l.rstrip('\n').split('\t')
    if int(r[4]) > 0 and r[2] == 'thm' and r[0] in src:
        rng[r[1]] = (r[0], int(r[4]), int(r[5]))
adj = collections.defaultdict(set)
for l in open(dtsv):
    mn, n, om, m = l.rstrip('\n').split('\t')
    if n in rng and m in rng:
        adj[n].add(m); adj[m].add(n)

imports = {m: [i for i in info[m]['imports'] if i in src] for m in src}
def closure(m):
    seen = set(); st = [m]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st += imports.get(x, [])
    return seen

# usages from ilean
uses = collections.defaultdict(list)  # name -> [(mod, line0, col0, line1, col1)]
for m in src:
    d = json.load(open(os.path.join(root, '.lake/build/lib/lean', m + '.ilean')))
    for k, v in d['references'].items():
        c = json.loads(k).get('c')
        if not c: continue
        for u in v.get('usages') or []:
            uses[c['n']].append((m, u[0], u[1], u[2], u[3]))

text = {m: open(os.path.join(root, 'src', m + '.lean'), encoding='utf8').read().split('\n') for m in src}

def user(n):
    if n.startswith('_private.'):
        p = n.split('.'); return '.'.join(p[p.index('0') + 1:])
    return n

seen = set(); plan = []
for n in adj:
    if n in seen: continue
    g = set(); st = [n]
    while st:
        x = st.pop()
        if x in g: continue
        g.add(x); st += list(adj[x])
    seen |= g
    # candidate keepers: non-private; prefer the most upstream module
    keepers = sorted([x for x in g if not x.startswith('_private.')],
                     key=lambda x: (len(closure(rng[x][0])), x))
    for keep in keepers:
        km = rng[keep][0]
        ok = []
        for d in g - {keep}:
            dm = rng[d][0]
            if dm in frozen or dm == km: continue
            if dm in closure(km): continue  # adding `import km` to dm would make a cycle
            # every use must be a plain identifier (not field notation) and its users must see km
            bad = False
            for (um, l0, c0, l1, c1) in uses.get(d, []):
                line = text[um][l0]
                if l0 != l1 or (c0 > 0 and line[c0 - 1] == '.'): bad = True; break
                if um != km and km not in closure(um) and um in closure(km): bad = True; break
            if not bad:
                ok.append(d)
        if ok:
            plan.append((keep, ok)); break

saved = sum(rng[d][2] - rng[d][1] + 1 for _, ds in plan for d in ds)
print('groups', len(plan), 'deleted copies', sum(len(ds) for _, ds in plan), 'lines', saved)
for keep, ds in plan:
    print(keep, '<-', ds)
if not apply:
    sys.exit(0)

edits = collections.defaultdict(list)   # mod -> [(line0, col0, col1, newtext)]
dels = collections.defaultdict(list)    # mod -> [(a, b)]
need_import = collections.defaultdict(set)
for keep, ds in plan:
    km = rng[keep][0]
    for d in ds:
        dm, a, b = rng[d]
        dels[dm].append((a, b))
        for (um, l0, c0, l1, c1) in uses.get(d, []):
            if um == dm and a - 1 <= l0 <= b - 1:
                continue
            edits[um].append((l0, c0, c1, keep))
            if um != km and km not in closure(um):
                need_import[um].add(km)
for m in set(edits) | set(dels) | set(need_import):
    L = text[m]
    for (l0, c0, c1, new) in sorted(edits[m], key=lambda e: (e[0], -e[1])):
        L[l0] = L[l0][:c0] + new + L[l0][c1:]
    keep_line = [True] * len(L)
    for a, b in dels[m]:
        for i in range(a - 1, b): keep_line[i] = False
        if b < len(L) and not L[b].strip(): keep_line[b] = False
    L = [l for l, k in zip(L, keep_line) if k]
    if need_import[m]:
        last = max(i for i, l in enumerate(L) if l.startswith('import '))
        L[last + 1:last + 1] = ['import ' + x for x in sorted(need_import[m])]
    open(os.path.join(root, 'src', m + '.lean'), 'w', encoding='utf8').write('\n'.join(L))
print('applied')
