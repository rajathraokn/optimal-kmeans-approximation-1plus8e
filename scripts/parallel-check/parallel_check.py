#!/usr/bin/env python3
"""Parallel per-module kernel check, driver v2.

Usage: lake env python3 scripts/parallel-check/parallel_check.py N   (N worker processes, plus one toolchain fresh-replay process)
Writes results2.tsv from scratch. Exit 0 only if the toolchain replay and EVERY plan module are OK
in this run and the per-module counts add up to the reachable total.
"""
import os, sys, subprocess, threading, queue, time, hashlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN", "lean")   # run under `lake env` so that LEAN_PATH points at the build
N = int(sys.argv[1]) if len(sys.argv) > 1 else 4

env = dict(os.environ)
if (HERE / "leanpath.env").exists():
    env.update(dict(l.strip().split("=", 1) for l in (HERE / "leanpath.env").read_text().splitlines() if l.strip()))
paths = env["LEAN_PATH"].split(":")

reached = None
dups = []
mods = {}          # idx -> (count, name)
tc_count = 0
for line in (HERE / "plan2.tsv").read_text().splitlines():
    p = line.split("\t")
    if p[0] == "REACHED":
        reached = int(p[1])
    elif p[0] == "DUP":
        dups.append((p[1], p[2]))
    elif p[0] == "MOD":
        assert len(p) == 5, line
        idx, cnt, kind, name = int(p[1]), int(p[2]), p[3], p[4]
        if kind == "module":
            mods[idx] = (cnt, name)
        else:
            tc_count += cnt
assert reached is not None
mod_total = sum(c for c, _ in mods.values())
assert mod_total + tc_count == reached, (mod_total, tc_count, reached)

def olean_size(name):
    rel = Path(*name.split(".")).with_suffix(".olean")
    for p in paths:
        f = Path(p) / rel
        if f.exists():
            return f.stat().st_size
    return 0

todo = sorted(mods, key=lambda i: olean_size(mods[i][1]), reverse=True)
src_hash = hashlib.sha256((HERE / "PCheck.lean").read_bytes()).hexdigest()[:16]
print(f"duplicated names resolved to their stored declaration: {len(dups)}", flush=True)
print(f"PCheck {src_hash}; reached {reached}; {len(mods)} modules ({mod_total} constants) + toolchain ({tc_count}); {N} workers", flush=True)

q = queue.Queue()
for i in todo:
    q.put(i)
lock = threading.Lock()
res = open(HERE / "results2.tsv", "w")
res.write(f"#PCheck\t{src_hash}\n"); res.flush()
ok = {}            # idx -> count
deps = {}          # idx -> list of module indices whose stored constants the batch relies on
crashes = {}
fails = []
tc_ok = [None]

def record(line):
    with lock:
        res.write(line.rstrip("\n") + "\n"); res.flush()

def cmd(*a):
    return ["nice", "-n", "5", str(LEAN), "-s65536", "--run", str(HERE / "PCheck.lean"), *a]

def toolchain():
    r = subprocess.run(cmd("toolchain"), env=env, cwd=HERE, capture_output=True, text=True)
    oks = [l for l in r.stdout.splitlines() if l.startswith("OK\ttoolchain\t")]
    if r.returncode == 0 and oks:
        tc_ok[0] = int(oks[-1].split("\t")[2])
        record(oks[-1])
    else:
        record("FAIL\ttoolchain\t" + (r.stderr + r.stdout).replace("\n", " ")[-3000:])
        fails.append("toolchain")

def start_worker(i):
    p = subprocess.Popen(cmd("worker"), env=env, cwd=HERE, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=open(HERE / f"w2-{i}.err", "a"), text=True, bufsize=1)
    while True:
        l = p.stdout.readline()
        if not l:
            return None
        if l.startswith("READY"):
            _, r, t = l.strip().split("\t")
            if int(r) != reached or int(t) != mod_total:
                record(f"FAIL\tworker{i}\tplan mismatch: worker sees {r}/{t}, plan {reached}/{mod_total}")
                fails.append(f"worker{i}-plan")
                p.kill()
                return None
            return p

def worker(i):
    restarts = 0
    p = start_worker(i)
    while True:
        if p is None:
            if restarts >= 3:
                print(f"worker {i}: giving up", flush=True)
                return
            restarts += 1
            p = start_worker(i)
            continue
        try:
            m = q.get_nowait()
        except queue.Empty:
            break
        try:
            p.stdin.write(f"{m}\n"); p.stdin.flush()
            l = p.stdout.readline()
        except (BrokenPipeError, OSError):
            l = ""
        if not l:
            with lock:
                crashes[m] = crashes.get(m, 0) + 1
                n_crash = crashes[m]
            if n_crash >= 2:
                fails.append(mods[m][1])
                record(f"FAIL\t{m}\t{mods[m][1]}\tworker crashed twice on this module")
            else:
                q.put(m)  # requeue once; another worker retries it
            print(f"worker {i} died on {mods[m][1]} (crash {n_crash})", flush=True)
            p = None
            continue
        parts = l.rstrip("\n").split("\t")
        if parts[0] == "OK" and int(parts[1]) == m and len(parts) == 5:
            ok[m] = int(parts[2])
            deps[m] = [int(x) for x in parts[4].split(",") if x]
            record(f"OK\t{m}\t{parts[2]}\t{parts[3]}\t{mods[m][1]}\t{parts[4]}")
        else:
            fails.append(mods[m][1])
            record(f"FAIL\t{m}\t{mods[m][1]}\t" + "\t".join(parts[2:]))
    try:
        p.stdin.write("EXIT\n"); p.stdin.flush(); p.wait(timeout=60)
    except Exception:
        p.kill()

t0 = time.time()
threads = [threading.Thread(target=toolchain)] + [threading.Thread(target=worker, args=(i,)) for i in range(N)]
for t in threads:
    t.start(); time.sleep(20)
for t in threads:
    t.join()

missing = [mods[i][1] for i in mods if i not in ok]

def find_cycle(graph):
    """Iterative DFS; returns a cycle as a list of nodes, or None."""
    WHITE, GREY, BLACK = 0, 1, 2
    color = {v: WHITE for v in graph}
    for root in graph:
        if color[root] != WHITE:
            continue
        stack = [(root, iter(graph[root]))]
        color[root] = GREY
        path = [root]
        while stack:
            v, it = stack[-1]
            w = next(it, None)
            if w is None:
                color[v] = BLACK; stack.pop(); path.pop()
            elif color.get(w, BLACK) == GREY:
                return path[path.index(w):] + [w]
            elif color.get(w) == WHITE:
                color[w] = GREY; stack.append((w, iter(graph[w]))); path.append(w)
    return None

unknown_deps = sorted({d for v in deps.values() for d in v if d not in mods})
cycle = find_cycle(deps) if not unknown_deps else None
edges = sum(len(v) for v in deps.values())
print(f"dependency graph: {len(deps)} modules, {edges} edges, unknown targets {len(unknown_deps)}, "
      f"cycle {'NONE' if cycle is None else [mods[i][1] for i in cycle]}", flush=True)
if unknown_deps:
    fails.append(f"dependency on modules outside the plan: {unknown_deps[:10]}")
if cycle is not None:
    fails.append("dependency cycle: " + " -> ".join(mods[i][1] for i in cycle))
bad_counts = [mods[i][1] for i in ok if ok[i] != mods[i][0]]
summary = (f"done in {time.time()-t0:.0f}s: modules ok={len(ok)}/{len(mods)} fails={len(fails)} "
           f"missing={len(missing)} count-mismatch={len(bad_counts)} toolchain={tc_ok[0]}/{tc_count} "
           f"constants checked={sum(ok.values()) + (tc_ok[0] or 0)}/{reached}")
print(summary, flush=True)
record("#" + summary)
for x in (fails + missing + bad_counts)[:50]:
    print("  problem:", x, flush=True)
success = (not fails and not missing and not bad_counts and tc_ok[0] == tc_count
           and sum(ok.values()) + tc_ok[0] == reached)
print("ALL CHECKED" if success else "NOT COMPLETE", flush=True)
sys.exit(0 if success else 1)
