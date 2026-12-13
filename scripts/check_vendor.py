"""Check that every file under vendor/OAI is byte-identical to OpenAI's upstream file.

vendor/upstream-blobs.json lists the git blob hash of each file at commit
231fff3d84657fd4e36282e32c099d048bbe6b68 of github.com/openai/math (directory lean/).
Usage: python3 scripts/check_vendor.py
"""
import hashlib, json, os, sys
root = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "vendor")
expected = json.load(open(os.path.join(root, "upstream-blobs.json")))
bad, seen = [], set()
for d, _, files in os.walk(os.path.join(root, "OAI")):
    for f in files:
        p = os.path.join(d, f)
        rel = os.path.relpath(p, root)
        b = open(p, "rb").read()
        seen.add(rel)
        if hashlib.sha1(b"blob %d\x00" % len(b) + b).hexdigest() != expected.get(rel):
            bad.append(rel)
missing = sorted(set(expected) - seen)
print(f"{len(seen)} vendored files, {len(bad)} differ from upstream, {len(missing)} missing")
sys.exit(1 if bad or missing else 0)
