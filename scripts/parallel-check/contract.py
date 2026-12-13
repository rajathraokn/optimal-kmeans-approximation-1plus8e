import sys
exec(open(sys.argv[1]).read())   # find_cycle.py: defines find_cycle (copied from parallel_check.py)
res, unit, plan = sys.argv[2], sys.argv[3], sys.argv[4]
mods = {}
for l in open(plan):
    p = l.rstrip("\n").split("\t")
    if p[0] == "MOD" and p[3] == "module": mods[p[1]] = int(p[2])
ok = {}
for l in open(res):
    p = l.rstrip("\n").split("\t")
    if p[0] == "OK" and p[1] != "toolchain":
        ok[p[1]] = (int(p[2]), [d for d in p[5].split(",") if d] if len(p) > 5 else [])
    elif p[0] == "FAIL": sys.exit("FAIL line in results")
assert set(ok) == set(mods), "module set mismatch"
assert all(ok[m][0] == mods[m] for m in mods), "count mismatch"
U = None
for l in open(unit):
    p = l.rstrip("\n").split("\t")
    if p[0] == "OK" and "," in p[1]:
        U = (p[1].split(","), int(p[2]), [d for d in p[4].split(",") if d])
assert U is not None, "no OK unit line in unit.tsv"
members, k, udeps = U
assert k == sum(mods[m] for m in members), "unit count mismatch"
# singleton deps minus the unit's own members must equal the unit's deps
single = set().union(*[set(ok[m][1]) for m in members]) - set(members)
assert single == set(udeps), ("unit deps differ", single ^ set(udeps))
node = "U:" + U[0][0] if False else "+".join(members)
rep = lambda x: node if x in members else x
graph = {}
for m, (_, ds) in ok.items():
    if m in members: continue
    graph[m] = sorted({rep(d) for d in ds})
graph[node] = sorted(udeps)
for m, ds in graph.items():
    assert m not in ds, ("self loop", m)
    for d in ds: assert d in graph, ("unknown", d)
print("nodes", len(graph), "edges", sum(len(v) for v in graph.values()))
c = find_cycle(graph)
print("cycle", c)
print("constants", sum(mods.values()), "unit", node, k)
