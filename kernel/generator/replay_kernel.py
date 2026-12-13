# Included for provenance only: the paths below refer to the development tree and do not exist in
# this repository. The generated modules are committed in kernel/generated/ and are not trusted.
"""Kernel replay of the C++ subdivision on Lean 4.34.1 (port of full-proof-audit/formal-kernel/replay_kernel.py).

Same algorithm and trust model as the 4.20.1 driver; differences are listed under "Port" below.

For each requested slab the untrusted preorder tree (export_tree.py) is cut into
subtrees of at most --leaves leaves. Each subtree becomes one theorem
    theorem krB_S_k : acceptsN e f <box> [<token codes>] = true := by decide +kernel
grouped into modules that import only ReplayCore (no Mathlib, fast startup).
The closing module of a slab (written once the soundness modules exist)
checks the skeleton with holes and turns the shard theorems into
`KMeansCentered.Certified (slab i) e f` through the proved soundness theorem.

A slab with more than --max-single holes (default 400) is closed in chunks: one nested
`allCert_cons` term per hole overflows Lean's stack beyond roughly 500-1000 holes. Each chunk of
--chunk holes (default 200) gets its own module `KRBbbSssHccc` with
    def slabBB_SS_chunkC : List Box := [...]
    theorem slabBB_SS_chunkC_cert : AllCert e f slabBB_SS_chunkC := allCert_cons ... allCert_nil
and the closing module checks the skeleton against `chunk0 ++ (chunk1 ++ ...)` and joins the
chunk certificates with `allCert_append` (proved in the generated helper module KRAllCert).
The statement of the slab theorem is the same in both forms.

Port (Lean 4.34.1, OpenAI's Mathlib d13f23b):
  * Sources of the base and soundness modules: lean434/kernel/src (ported copies; kernel/manifest.json
    names each 4.20.1 original). Modules they import from the project (KernelDomain, RationalBox, ...)
    come from the port tree lean434/src, compiled by tools/build.py into $K/lean434-out.
  * Shard and skeleton theorems use `acceptsN` / `acceptsSkelN` with the token codes as a list literal,
    and the closing uses `acceptsN_sound_b` / `slab_certified_n` (ReplayCore, ReplayTree). On 4.34.1 a
    string literal reaches the kernel as UTF-8 bytes and `String.toList` decodes them in quadratic time
    and memory, so the string form of the 4.20.1 driver does not scale. The slab, block and global
    theorems have exactly the statements of the 4.20.1 driver.
  * Lean is the 4.34.1 binary; LEAN_PATH is the cache, then the search path of tools/build.py
    (minus $K/lean434-kernel itself, which only holds the published links, see below).
  * Trees are read from $K/lean434-kernel/trees (copies of the 4.20.1 replay's exported trees); a
    missing tree is an error (the exporter is not run from here).
  * Base and soundness modules may warn (as in the port tree); generated modules still compile with
    -DwarningAsError=true.
  * --precheck is not available (it needs a native build of ReplayPrecheck; the 4.20.1 kernel replay
    accepted every shard of these trees).
  * --publish links every object of the cache into $K/lean434-kernel, where tools/build.py finds
    KRVerifiedKernel and everything it imports.
  * --jobs is capped at 2 (shared machine).

Usage:
  python3 -I replay_kernel.py --block 11 --slabs 31 [--slabs 30 ...]
  python3 -I replay_kernel.py --block 11 --all --close --jobs 2
  python3 -I replay_kernel.py --sound-only          (base and soundness modules only)
  python3 -I replay_kernel.py --publish             (link objects into $K/lean434-kernel)
Options: --leaves N (default 48) --per-module M (default 10) --jobs J (default 1, at most 2)
         --close (also compile the slab closing modules) --close-only --stats FILE
         --max-single N --chunk C (closing in chunks, see above)
Trust: only the Lean kernel's checks of the closing theorems matter; the trees, this driver
and the shard boundaries are untrusted.
"""
import argparse, hashlib, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent          # lean434/kernel
SRC = HERE / "src"                              # ported base and soundness modules
TREE = HERE.parent                              # lean434
PORT_SRC = TREE / "src"                         # the port tree
K = Path(os.environ.get("KMEANS_CACHE", HERE.parent / ".kernel-cache"))
KER = K / "lean434-kernel"                      # default cache root; published links live here
OUT = K / "lean434-out"                         # objects of the port tree
OAI = K / "lean434-oai"
MATH = K / "openai-reuse" / "mathlib-4.34"
FIELD = K / "openai-reuse" / "claude-field-objects"
LEAN = Path(os.environ.get("LEAN", "lean"))
TOOLCHAIN = b"leanprover/lean4:v4.34.1\n"
Q = 1 << 34
TAN = {'Z': 1, 'O': 1, 'V': 5}
# base modules imported by the soundness proof, in dependency order (KernelBox and KernelBoxInput are
# project modules outside the port tree's closure, so they are compiled here as well)
BASE = [(m, SRC / f"{m}.lean") for m in
        "KernelBox KernelBoxInput TangentBridge Centered ClockSecant KnotSecant FrozenSecant Gap Leaf "
        "Natural Subdivision TreeData GlobalCover".split()]
SOUND = ["ReplayArith", "ReplayJet", "ReplayProg", "ReplayClock", "ReplayMult", "ReplayRatio", "ReplayLeaf",
         "ReplayTree"]
# helper module for chunked closings, written to the cache and compiled next to the soundness modules
ALLCERT = """import ReplayTree

/-! Concatenation of certified hole lists, used to assemble the hole list of a large slab from
chunks (generated by replay_kernel.py). -/
namespace KReplay

theorem allCert_append {e f : Bool} : ∀ {l1 l2 : List Box}, AllCert e f l1 → AllCert e f l2 →
    AllCert e f (l1 ++ l2)
  | [], _, _, h2 => h2
  | _ :: _, _, ⟨c, rest⟩, h2 => ⟨c, allCert_append rest h2⟩

#print axioms allCert_append

end KReplay
"""

class Node:
    __slots__ = ("kind", "box", "start", "end", "left", "right", "leaves")

def parse(text, slab):
    sys.setrecursionlimit(10000)
    pos = 0
    def visit(box, depth):
        nonlocal pos
        if depth > 64:
            raise ValueError("tree deeper than the checker fuel")
        n = Node(); n.box = box; n.start = pos
        c = text[pos]; pos += 1
        n.kind = c; n.left = n.right = None
        if c in 'ABCD':
            ax = 'ABCD'.index(c)
            l, h = box[ax]; m = l + (h - l)//2
            lb = list(box); lb[ax] = (l, m)
            rb = list(box); rb[ax] = (m, h)
            n.left = visit(tuple(lb), depth+1); n.right = visit(tuple(rb), depth+1)
            n.leaves = n.left.leaves + n.right.leaves
        else:
            if c in 'MN':
                for _ in range(2):
                    pos += TAN[text[pos]]
            elif c not in 'XT':
                raise ValueError("unknown token")
            n.leaves = 1
        n.end = pos
        return n
    root = ((slab*Q//32, (slab+1)*Q//32), (0, Q), (0, Q), (0, Q))
    r = visit(root, 0)
    if pos != len(text):
        raise ValueError("trailing data")
    return r

def cut(node, maxleaves):
    shards = []
    def go(n):
        if n.leaves <= maxleaves:
            shards.append(n)
            return "H"
        return n.kind + go(n.left) + go(n.right)
    return shards, go(node)

def lean_box(b):
    return "⟨" + ",".join(f"{l},{h}" for l, h in b) + "⟩"

def lean_codes(s):
    """The token codes of an (ASCII) tree string as a `List Nat` literal: the `s.toList.map Char.toNat`
    that `accepts` computes from a string."""
    if not s.isascii():
        raise ValueError("non-ASCII tree data")
    return "[" + ",".join(str(ord(c)) for c in s) + "]"

def flags(block):
    return " ".join("true" if c == "1" else "false" for c in block)

def imports(p):
    out = []
    for line in Path(p).read_text().splitlines():
        s = line.strip()
        if s.startswith("import "):
            out += s[7:].split()
        elif s == "" or s.startswith("--") or s.startswith("/-") or s.startswith("prelude"):
            continue
        else:
            break
    return out

def port_closure():
    """Sources in the port tree that the base and soundness modules import, transitively."""
    seen, todo = set(), [d for _, p in BASE for d in imports(p)] + [d for m in SOUND for d in imports(SRC / f"{m}.lean")]
    while todo:
        m = todo.pop()
        if m in seen or not (PORT_SRC / f"{m}.lean").exists():
            continue
        seen.add(m)
        todo += imports(PORT_SRC / f"{m}.lean")
    return [PORT_SRC / f"{m}.lean" for m in sorted(seen)]

def digest(extra=""):
    h = hashlib.sha256()
    h.update((SRC / "ReplayCore.lean").read_bytes())
    h.update(TOOLCHAIN)
    h.update(extra.encode())
    return h.hexdigest()[:16]

def sound_digest():
    """Hash of everything the closing modules depend on besides the shards."""
    h = hashlib.sha256()
    h.update((SRC / "ReplayCore.lean").read_bytes())
    h.update(TOOLCHAIN)
    for f in [p for _, p in BASE] + [SRC / f"{m}.lean" for m in SOUND] + port_closure():
        h.update(f.read_bytes())
    return h.hexdigest()[:16]

def lean_env():
    env = dict(os.environ)
    lp = subprocess.run(["lake", "env", "printenv", "LEAN_PATH"], cwd=MATH, text=True,
                        capture_output=True, check=True).stdout.strip()
    return env, ":".join(map(str, [OUT, OAI, FIELD])) + ":" + lp

LOCK = os.environ.get("KREPLAY_LOCK")  # optional file lock shared with other Lean jobs

def run_measured(cmd, env, cwd):
    import fcntl
    lockfd = open(LOCK, "a") if LOCK else None
    if lockfd:
        fcntl.flock(lockfd, fcntl.LOCK_EX)
    try:
        return _run_measured(cmd, env, cwd)
    finally:
        if lockfd:
            fcntl.flock(lockfd, fcntl.LOCK_UN); lockfd.close()

def _run_measured(cmd, env, cwd):
    import tempfile
    t = time.monotonic()
    with tempfile.TemporaryFile(mode="w+") as out:
        p = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT, text=True)
        _, status, ru = os.wait4(p.pid, 0)
        out.seek(0)
        text = out.read()
    rc = os.waitstatus_to_exitcode(status)
    return rc, text, time.monotonic() - t, ru.ru_maxrss * (1 if sys.platform == "darwin" else 1024), ru.ru_utime

def axioms_of(log):
    """The `#print axioms` line(s) of a compiled module's output, joined."""
    if not log.exists():
        return ""
    text = log.read_text()
    i = text.find("depends on axioms")
    return " ".join(text[text.rfind("\n", 0, i) + 1:].split()) if i >= 0 else ""

def tree_of(trees, block, slab):
    tree = trees / f"block{block}-slab{slab:02d}.tree"
    if not tree.is_file():
        sys.exit(f"missing tree {tree}: export it with the 4.20.1 project's export_tree.py and copy it here")
    return tree

def publish(cache, sdir):
    """Link every object of the cache into KER, the directory on tools/build.py's search path."""
    n = 0
    for d in (cache / "olean", sdir):
        for f in d.glob("*.olean"):
            dst = KER / f.name
            if dst.is_symlink() and os.readlink(dst) == str(f):
                continue
            tmp = KER / f".{f.name}.link{os.getpid()}"
            tmp.unlink(missing_ok=True)
            tmp.symlink_to(f)
            os.replace(tmp, dst)
            n += 1
    print(f"published: {n} new or changed links in {KER}", flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cache", type=Path, default=KER)
    ap.add_argument("--block", choices=["00", "01", "11"])
    ap.add_argument("--slabs", type=int, action="append", default=[])
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--leaves", type=int, default=48)
    ap.add_argument("--per-module", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--budget", type=float, default=float("inf"), help="seconds; no new module starts after it")
    ap.add_argument("--close", action="store_true", help="compile the slab closing theorems")
    ap.add_argument("--close-only", action="store_true",
                    help="do not compile shards; close only slabs whose shard modules all exist")
    ap.add_argument("--sound-only", action="store_true", help="only build the base and soundness modules")
    ap.add_argument("--publish", action="store_true", help="link the cache's objects into lean434-kernel")
    ap.add_argument("--max-single", type=int, default=400,
                    help="slabs with more holes than this are closed in chunks")
    ap.add_argument("--chunk", type=int, default=200, help="holes per chunk module of a chunked closing")
    ap.add_argument("--stats", type=Path)
    ap.add_argument("--trees", type=Path, help="directory with blockBB-slabSS.tree (default: lean434-kernel/trees)")
    ap.add_argument("--nice", type=int, default=0)
    args = ap.parse_args()
    if args.jobs > 2:
        sys.exit("--jobs is capped at 2 on this shared machine")
    if not (args.block or args.sound_only or args.publish):
        sys.exit("give --block, --sound-only or --publish")
    slabs = list(range(31, -1, -1)) if args.all else args.slabs
    lean = str(LEAN)
    cache = args.cache.resolve() / digest(f"{args.leaves}/{args.per_module}")
    olean = cache / "olean"            # ReplayCore and the shard modules
    olean.mkdir(parents=True, exist_ok=True)
    sdir = cache / "sound" / sound_digest()   # base, soundness, closing and block modules
    sdir.mkdir(parents=True, exist_ok=True)
    trees = (args.trees or KER / "trees").resolve()
    env, portpath = lean_env()
    env["LEAN_PATH"] = f"{sdir}:{olean}:{portpath}"
    print(f"replay cache {cache}, closing oleans in {sdir}", flush=True)
    stats = open(args.stats, "a") if args.stats else None
    def compile_module(name, src_path, out=olean, strict=True):
        final = out / f"{name}.olean"
        if final.exists():
            return True, 0.0
        tmp = out / f"{name}.olean.part{os.getpid()}"   # per-process, so concurrent drivers do not collide
        cmd = ([ "nice", "-n", str(args.nice)] if args.nice else []) + \
              [lean, "-j1"] + (["-DwarningAsError=true"] if strict else []) + \
              ["-DElab.async=false", f"--root={src_path.parent}", "-o", str(tmp), str(src_path)]
        rc, out, secs, rss, user = run_measured(cmd, env, src_path.parent)
        if rc < 0:   # killed by a signal (e.g. an out-of-memory killer): try once more
            print(f"{name}: Lean killed by signal {-rc}, retrying once", flush=True)
            rc, out, secs, rss, user = run_measured(cmd, env, src_path.parent)
        (cache / f"{name}.log").write_text(out if rc >= 0 else out + f"\nkilled by signal {-rc}\n")
        ok = rc == 0 and ("error" not in out if strict else ": error" not in out)
        if stats:
            stats.write(json.dumps(dict(name=name, ok=ok, seconds=round(secs, 2), user=round(user, 2),
                                        maxrss_mib=round(rss/2**20, 1))) + "\n"); stats.flush()
        if ok:
            tmp.replace(final)
        else:
            tmp.unlink(missing_ok=True)
        return ok, secs
    # the evaluator itself
    ok, _ = compile_module("ReplayCore", SRC / "ReplayCore.lean")
    if not ok:
        sys.exit("ReplayCore failed")
    if args.close or args.close_only or args.sound_only:
        for m, path in BASE:
            ok, secs = compile_module(m, path, sdir, strict=False)
            print(f"base module {m}: {'ok' if ok else 'FAILED'} ({secs:.1f}s)", flush=True)
            if not ok:
                sys.exit(f"{m} failed")
        for m in SOUND:
            ok, secs = compile_module(m, SRC / f"{m}.lean", sdir, strict=False)
            print(f"soundness module {m}: {'ok' if ok else 'FAILED'} ({secs:.1f}s) {axioms_of(cache / f'{m}.log')}",
                  flush=True)
            if not ok:
                sys.exit(f"{m} failed")
        src = cache / "KRAllCert.lean"
        if not src.exists() or src.read_text() != ALLCERT:
            (sdir / "KRAllCert.olean").unlink(missing_ok=True)
            src.write_text(ALLCERT)
        ok, secs = compile_module("KRAllCert", src, sdir)
        print(f"helper module KRAllCert: {'ok' if ok else 'FAILED'} ({secs:.1f}s) {axioms_of(cache / 'KRAllCert.log')}",
              flush=True)
        if not ok:
            sys.exit("KRAllCert failed")
    start = time.monotonic()
    e_f = flags(args.block) if args.block else ""
    for slab in (slabs if args.block else []):
        tree = tree_of(trees, args.block, slab)
        text = tree.read_text().strip()
        root = parse(text, slab)
        shards, skel = cut(root, args.leaves)
        meta = dict(block=args.block, slab=slab, leaves=root.leaves, shards=len(shards), skeleton=skel,
                    holes=[s.box for s in shards], modules=[])
        modules = []
        for j in range(0, len(shards), args.per_module):
            name = f"KRB{args.block}S{slab:02d}M{j//args.per_module:03d}"
            lines = ["import ReplayCore", "", "namespace KReplay", "set_option maxRecDepth 100000",
                     "set_option maxHeartbeats 0", ""]
            for k, s in enumerate(shards[j:j+args.per_module], start=j):
                sub = text[s.start:s.end]
                lines.append(f"theorem kr{args.block}_{slab:02d}_{k} : acceptsN {e_f} {lean_box(s.box)} "
                             f"{lean_codes(sub)} = true := by decide +kernel")
            lines += ["", "end KReplay", ""]
            src = cache / f"{name}.lean"
            content = "\n".join(lines)
            if not src.exists() or src.read_text() != content:
                if src.exists():   # the tree changed: the old module and its .olean are stale
                    (olean / f"{name}.olean").unlink(missing_ok=True)
                src.write_text(content)
            modules.append((name, src, sum(s.leaves for s in shards[j:j+args.per_module])))
        meta["modules"] = [m[0] for m in modules]
        # closing in chunks of shard indices when a single nested hole term would be too deep
        chunks = [] if len(shards) <= args.max_single else \
            [list(range(j, min(j + args.chunk, len(shards)))) for j in range(0, len(shards), args.chunk)]
        meta["chunk_modules"] = [f"KRB{args.block}S{slab:02d}H{c:03d}" for c in range(len(chunks))]
        (cache / f"block{args.block}-slab{slab:02d}.json").write_text(json.dumps(meta))
        failed = []
        if args.close_only:
            failed = [m[0] for m in modules if not (olean / f"{m[0]}.olean").exists()]
        else:
            def work(m):
                if time.monotonic() - start > args.budget and not (olean / f"{m[0]}.olean").exists():
                    return m[0], None, 0
                ok, secs = compile_module(m[0], m[1])
                return m[0], ok, secs
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                for (name, src, nl), (n2, ok, secs) in zip(modules, pool.map(work, modules)):
                    print(f"slab {slab} {name}: {nl} leaves {'ok' if ok else ('skipped' if ok is None else 'FAILED')} "
                          f"{secs:.1f}s", flush=True)
                    if not ok:
                        failed.append(name)
        status = "complete" if not failed else f"incomplete ({len(failed)} modules)"
        print(f"slab {args.block}/{slab}: {root.leaves} leaves, {len(shards)} shards, {status}", flush=True)
        if (args.close or args.close_only) and not failed:
            close = f"KRB{args.block}S{slab:02d}Close"
            name = f"slab{args.block}_{slab:02d}"
            pre = ["", "namespace KReplay", "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
            def cert_chain(idx):
                """Nested allCert_cons over the shard theorems with indices idx, as one term."""
                certs = f"(allCert_nil {e_f})"
                for k in reversed(idx):
                    certs = (f"(allCert_cons (acceptsN_sound_b {e_f} {lean_box(shards[k].box)} _ (by decide +kernel) "
                             f"kr{args.block}_{slab:02d}_{k})\n      {certs})")
                return certs
            fresh = False   # a chunk module was (re)compiled now, so the closing module must be too
            if not chunks:
                body = ["import ReplayTree"] + [f"import {m[0]}" for m in modules] + pre
                certs = cert_chain(range(len(shards)))
                holes = "[" + ", ".join(lean_box(b) for b in meta["holes"]) + "]"
                # three declarations with explicit types: the skeleton check, the certified holes, and the slab
                body += [f"theorem {name}_skel : acceptsSkelN {e_f} (slabBox ({slab} : Fin 32).val) {lean_codes(skel)}",
                         f"    {holes} = true := by decide +kernel", "",
                         f"theorem {name}_holes : AllCert {e_f}",
                         f"    {holes} :=",
                         f"    {certs}", "",
                         f"theorem {name} : KMeansCentered.Certified (KMeansCentered.slab {slab}) {e_f} :=",
                         f"  slab_certified_n {e_f} {slab} _ _ {name}_skel {name}_holes",
                         "", f"#print axioms {name}", "", "end KReplay", ""]
            else:
                cmods = []
                for c, idx in enumerate(chunks):
                    cname = meta["chunk_modules"][c]
                    imports_ = sorted({k // args.per_module for k in idx})
                    cbody = ["import ReplayTree"] + [f"import {modules[j][0]}" for j in imports_] + pre + \
                            [f"def {name}_chunk{c} : List Box :=",
                             "  [" + ", ".join(lean_box(shards[k].box) for k in idx) + "]", "",
                             f"theorem {name}_chunk{c}_cert : AllCert {e_f} {name}_chunk{c} :=",
                             f"  {cert_chain(idx)}", "", "end KReplay", ""]
                    csrc = cache / f"{cname}.lean"
                    ccontent = "\n".join(cbody)
                    if not csrc.exists() or csrc.read_text() != ccontent:
                        (sdir / f"{cname}.olean").unlink(missing_ok=True)
                        csrc.write_text(ccontent)
                    cmods.append((cname, csrc, len(idx)))
                def cwork(m):
                    had = (sdir / f"{m[0]}.olean").exists()
                    ok, secs = compile_module(m[0], m[1], sdir)
                    return ok, secs, had
                cfailed = []
                with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                    for (cname, _, nh), (ok, secs, had) in zip(cmods, pool.map(cwork, cmods)):
                        print(f"slab {args.block}/{slab}: hole chunk {cname} ({nh} holes) "
                              f"{'ok' if ok else 'FAILED'} {secs:.1f}s", flush=True)
                        fresh |= not had
                        if not ok:
                            cfailed.append(cname)
                if cfailed:
                    print(f"slab {args.block}/{slab}: closing skipped, chunk modules failed: {cfailed}", flush=True)
                    continue
                last = len(chunks) - 1
                app, prf = f"{name}_chunk{last}", f"{name}_chunk{last}_cert"
                for c in reversed(range(last)):
                    app, prf = f"{name}_chunk{c} ++ ({app})", f"allCert_append {name}_chunk{c}_cert\n    ({prf})"
                body = ["import KRAllCert"] + [f"import {m[0]}" for m in cmods] + pre + \
                       [f"theorem {name}_skel : acceptsSkelN {e_f} (slabBox ({slab} : Fin 32).val) {lean_codes(skel)}",
                        f"    ({app}) = true := by decide +kernel", "",
                        f"theorem {name}_holes : AllCert {e_f} ({app}) :=",
                        f"  {prf}", "",
                        f"theorem {name} : KMeansCentered.Certified (KMeansCentered.slab {slab}) {e_f} :=",
                        f"  slab_certified_n {e_f} {slab} _ _ {name}_skel {name}_holes",
                        "", f"#print axioms {name}", "", "end KReplay", ""]
            src = cache / f"{close}.lean"
            content = "\n".join(body)
            if fresh or not src.exists() or src.read_text() != content:
                (sdir / f"{close}.olean").unlink(missing_ok=True)   # stale if the slab's shards changed
                src.write_text(content)
            ok, secs = compile_module(close, src, sdir)
            print(f"slab {args.block}/{slab}: closing theorem KReplay.{name} {'verified' if ok else 'FAILED'} "
                  f"({secs:.1f}s) {axioms_of(cache / f'{close}.log')}", flush=True)
    # a whole block, and the global obligation once all three blocks are closed
    if args.block and (args.close or args.close_only):
        closes = [f"KRB{args.block}S{i:02d}Close" for i in range(32)]
        if all((sdir / f"{c}.olean").exists() for c in closes):
            name = f"KRBlock{args.block}"
            cases = "\n".join(f"  · exact slab{args.block}_{i:02d}" for i in range(32))
            src = cache / f"{name}.lean"
            content = ("".join(f"import {c}\n" for c in closes) + "\nnamespace KReplay\n"
                       f"theorem block{args.block} (i : Fin 32) : KMeansCentered.Certified "
                       f"(KMeansCentered.slab i) {e_f} := by\n  fin_cases i\n{cases}\n\n"
                       f"#print axioms block{args.block}\nend KReplay\n")
            if not src.exists() or src.read_text() != content:
                (sdir / f"{name}.olean").unlink(missing_ok=True)
                src.write_text(content)
            ok, secs = compile_module(name, src, sdir)
            print(f"block {args.block}: KReplay.block{args.block} {'verified' if ok else 'FAILED'} ({secs:.1f}s) "
                  f"{axioms_of(cache / f'{name}.log')}", flush=True)
        if all((sdir / f"KRBlock{b}.olean").exists() for b in ["00", "01", "11"]):
            src = cache / "KRVerifiedKernel.lean"
            content = ("import KRBlock00\nimport KRBlock01\nimport KRBlock11\n\nnamespace KReplay\n"
                       "theorem verified_kernel : KMeansKernel.remaining :=\n"
                       "  KMeansCentered.remaining_of_certified block00 block01 block11\n\n"
                       "#print axioms verified_kernel\nend KReplay\n")
            if not src.exists() or src.read_text() != content:
                (sdir / "KRVerifiedKernel.olean").unlink(missing_ok=True)
                src.write_text(content)
            ok, secs = compile_module("KRVerifiedKernel", src, sdir)
            print(f"KMeansKernel.remaining: KReplay.verified_kernel {'verified' if ok else 'FAILED'} ({secs:.1f}s) "
                  f"{axioms_of(cache / 'KRVerifiedKernel.log')}", flush=True)
    if args.publish:
        publish(cache, sdir)

if __name__ == "__main__":
    main()
