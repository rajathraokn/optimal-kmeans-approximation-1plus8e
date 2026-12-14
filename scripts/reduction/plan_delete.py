"""Plan (and optionally apply) removal of src declarations unreachable from the final theorems.

Inputs: the repository root (after `lake build`, which provides the .ilean reference tables),
constants.tsv from Measure.lean, the JSON written by measure_sources.py, and a list of frozen modules.
Usage: plan_delete.py ROOT CONSTANTS SOURCES_JSON FROZEN_FILE [--keepfile FILE] [--apply]
Writes delete-plan.json next to CONSTANTS. With --apply, edits src/ and lakefile.toml in place.
"""
import json, re, sys, os, bisect, collections

root, ctsv, mjson, frozenf = sys.argv[1:5]
apply = '--apply' in sys.argv
keepfile = None
if '--keepfile' in sys.argv:
    keepfile = sys.argv[sys.argv.index('--keepfile') + 1]
forced_keep = set()
if keepfile and os.path.exists(keepfile):
    forced_keep = {l.strip() for l in open(keepfile) if l.strip() and not l.startswith('#')}

m = json.load(open(mjson)); info = m['info']; src = set(m['src'])
frozen = {l.strip() for l in open(frozenf) if l.strip() and not l.startswith('#')}

rows = [l.rstrip('\n').split('\t') for l in open(ctsv)]
reached = sorted({r[1] for r in rows if r[3] == '1'})
reached_set = set(reached)

def anyprefix(n):
    p = n + '.'
    i = bisect.bisect_left(reached, p)
    return i < len(reached) and reached[i].startswith(p)

def user_name(n):
    if n.startswith('_private.'):
        parts = n.split('.')
        # _private.<Mod...>.0.<rest>
        k = parts.index('0')
        return '.'.join(parts[k + 1:])
    return n

_lines = {}
def is_instance(mod, a, b):
    if mod not in _lines:
        _lines[mod] = open(os.path.join(root, 'src', mod + '.lean'), encoding='utf8').read().split('\n')
    return any(re.match(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*instance\b', l)
               for l in _lines[mod][a - 1:b])

decls = collections.defaultdict(list)
for mod, n, k, r, a, b, h, internal in rows:
    a = int(a); b = int(b)
    if a == 0 or mod not in src:
        continue
    used = r == '1' or anyprefix(n) or user_name(n) in forced_keep or n in forced_keep
    # Instances are used through notation, which the .ilean files do not record: a kept
    # unreachable declaration (one whose auxiliary proof is shared) may still need them.
    used = used or is_instance(mod, a, b)
    decls[mod].append([a, b, used, [n]])

# merge nested / identical ranges into top-level ranges
top = {}
for mod, ds in decls.items():
    ds.sort(key=lambda d: (d[0], -d[1]))
    out = []
    for d in ds:
        if out and d[0] >= out[-1][0] and d[1] <= out[-1][1]:
            out[-1][2] = out[-1][2] or d[2]; out[-1][3] += d[3]
        else:
            out.append(list(d))
    top[mod] = out

DECL_KW = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*'
                     r'(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\b')

def strip_doc_and_attrs(lines):
    """Return first code line after docstring / attribute lines."""
    i = 0; indoc = False
    while i < len(lines):
        s = lines[i]
        if indoc:
            if '-/' in s:
                indoc = False; rest = s.split('-/', 1)[1]
                if rest.strip(): return rest
            i += 1; continue
        if s.strip().startswith('/--') or s.strip().startswith('/-!') or s.strip().startswith('/-'):
            if '-/' in s.split('/-', 1)[1]:
                rest = s.split('-/', 1)[1]
                if rest.strip(): return rest
                i += 1; continue
            indoc = True; i += 1; continue
        if not s.strip():
            i += 1; continue
        return s
    return ''

src_text = {mod: open(os.path.join(root, 'src', mod + '.lean'), encoding='utf8').read().split('\n') for mod in src}

def strip_comments(text):
    text = re.sub(r'/-.*?-/', ' ', text, flags=re.S)
    text = re.sub(r'--[^\n]*', ' ', text)
    return text

TOK = re.compile(r"[A-Za-z_À-￿][A-Za-z0-9_'!?À-￿.]*")

# candidates
cands = {}  # (mod, a) -> dict
for mod, rs in top.items():
    if mod in frozen:
        continue
    lines = src_text[mod]
    for a, b, used, names in rs:
        if used:
            continue
        first = strip_doc_and_attrs(lines[a - 1:b])
        if not DECL_KW.match(first):
            continue
        cands[(mod, a)] = dict(mod=mod, a=a, b=b, names=names, user=[user_name(n) for n in names])

# reverse import closure: module -> set of modules that (transitively) import it, including itself
imps = {mm: [i for i in info[mm]['imports'] if i in src] for mm in src}
rev = collections.defaultdict(set)
for mm in src:
    for i in imps[mm]:
        rev[i].add(mm)
down = {}
def downstream(mm):
    if mm in down: return down[mm]
    seen = set(); st = [mm]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st += list(rev[x])
    down[mm] = seen
    return seen

ilean_dir = os.path.join(root, '.lake', 'build', 'lib', 'lean')
refs = collections.defaultdict(list)  # const name -> [(mod, line1, container or None)]
kernel_mods = [f[:-5] for f in os.listdir(os.path.join(root, 'kernel', 'generated')) if f.endswith('.lean')]
for mm in list(src) + kernel_mods:
    fp = os.path.join(ilean_dir, mm + '.ilean')
    if not os.path.exists(fp):
        raise SystemExit(f'missing {fp}: run lake build first')
    d = json.load(open(fp))
    for k, v in d['references'].items():
        c = json.loads(k).get('c')
        if not c: continue
        for u in v.get('usages') or []:
            refs[c['n']].append((mm, u[0] + 1, u[4] if len(u) > 4 else None))

blocked = {}
REFCMD = re.compile(r'^\s*(#print\s+axioms|#check|#print|attribute\s*\[)')
changed = True
while changed:
    changed = False
    dead = set()
    for c in cands.values():
        dead |= set(c['names'])
    for key, c in list(cands.items()):
        keep = None
        for n in c['names']:
            for (mm, line, cont) in refs.get(n, []):
                if mm == c['mod'] and c['a'] <= line <= c['b']:
                    continue
                if cont is not None:
                    if cont in dead: continue
                    keep = (mm, line, cont); break
                if mm in src_text and REFCMD.match(src_text[mm][line - 1]):
                    continue
                keep = (mm, line, None); break
            if keep: break
        if keep:
            c['why'] = keep
            blocked[key] = c
            del cands[key]; changed = True

# whole-module deletions: no used top-level range remains and every unused range is a candidate
whole = []
for mod in src:
    if mod in frozen: continue
    rs = top.get(mod, [])
    if any(r[2] for r in rs): continue
    if all((mod, r[0]) in cands for r in rs):
        txt = '\n'.join(src_text[mod])
        if re.search(r'^\s*(?:scoped\s+|local\s+)?(notation|macro|syntax|elab|infix|infixl|infixr|prefix|postfix|macro_rules|elab_rules)\b', txt, re.M):
            continue
        whole.append(mod)

tot_lines = sum(c['b'] - c['a'] + 1 for c in cands.values())
print('candidate declarations', len(cands), 'lines', tot_lines)
print('whole modules', len(whole), 'file lines', sum(info[mm]['lines'] for mm in whole))
json.dump(dict(cands=list(cands.values()), whole=whole, blocked=[c for k, c in blocked.items() if k not in cands]), open(os.path.join(os.path.dirname(ctsv), 'delete-plan.json'), 'w'), indent=0)

if not apply:
    sys.exit(0)

# ---------- apply ----------
whole_set = set(whole)
deleted_names = set()
for c in cands.values():
    deleted_names |= set(c['user'])

PREFIX_IN = re.compile(r'^\s*(open|set_option|omit|include|variable)\b.*\bin\s*$')
REF_LINE = re.compile(r'^\s*(#print\s+axioms|#check|#print|attribute\s*\[[^\]]*\])\s+(.+)$')
kept_user = {user_name(r[1]) for r in rows if r[0] in src} - deleted_names

dead_by_mod = collections.defaultdict(set)
for c in cands.values():
    dead_by_mod[c['mod']] |= set(c['user'])

def is_deleted_ref(tok, mod=None):
    # a name deleted from the same module wins; otherwise deleted somewhere and kept nowhere
    tok = tok.strip().lstrip('@')
    if mod is not None and any(n == tok or n.endswith('.' + tok) for n in dead_by_mod[mod]):
        return True
    d = any(n == tok or n.endswith('.' + tok) for n in deleted_names)
    k = any(n == tok or n.endswith('.' + tok) for n in kept_user)
    return d and not k

def resolve_imports(mod_imports):
    out = []
    for i in mod_imports:
        if i in whole_set:
            for j in resolve_imports(imps_all[i]):
                if j not in out: out.append(j)
        elif i not in out:
            out.append(i)
    return out

IMPORT = re.compile(r'^\s*import\s+(\S+)\s*$')
imps_all = {}
for mm in src:
    imps_all[mm] = [IMPORT.match(l).group(1) for l in src_text[mm] if IMPORT.match(l)]

for mod in src:
    if mod in whole_set:
        os.remove(os.path.join(root, 'src', mod + '.lean'))
        continue
    lines = src_text[mod]
    keep = [True] * len(lines)
    for c in cands.values():
        if c['mod'] != mod: continue
        for i in range(c['a'] - 1, c['b']):
            keep[i] = False
        j = c['a'] - 2
        while j >= 0 and PREFIX_IN.match(lines[j]):
            keep[j] = False; j -= 1
        # drop one trailing blank line
        if c['b'] < len(lines) and not lines[c['b']].strip():
            keep[c['b']] = False
    # reference lines
    for i, l in enumerate(lines):
        if not keep[i]: continue
        mm = REF_LINE.match(l)
        if mm:
            toks = mm.group(2).split()
            if toks and all(is_deleted_ref(t, mod) for t in toks):
                keep[i] = False
            elif any(is_deleted_ref(t, mod) for t in toks) and mm.group(1).startswith('attribute'):
                rest = [t for t in toks if not is_deleted_ref(t, mod)]
                lines[i] = l[:l.index(mm.group(2))] + ' '.join(rest)
    # quoted-name lists of in-file axiom checks: `for x in [`A, `B, ...] do`
    dead_full = set()
    for c in cands.values():
        dead_full |= set(c['names'])
    i = 0
    while i < len(lines):
        mq = re.match(r'^(\s*for \w+ in \[)(.*)$', lines[i])
        if keep[i] and mq and '`' in lines[i]:
            j = i
            while '] do' not in lines[j]:
                j += 1
            names = re.findall(r"`([\w.'!?]+)", '\n'.join(lines[i:j + 1]))
            live = [n for n in names if n not in dead_full]
            if len(live) != len(names):
                if not live:
                    raise SystemExit(f'{mod}: axiom-check list at line {i+1} would be empty; remove it by hand')
                lines[i] = mq.group(1) + ',\n      '.join('`' + n for n in live) + '] do'
                for k2 in range(i + 1, j + 1):
                    keep[k2] = False
            i = j + 1
            continue
        i += 1
    # imports
    new_imps = resolve_imports(imps_all[mod])
    out = []
    imports_done = False
    for i, l in enumerate(lines):
        if not keep[i]: continue
        if IMPORT.match(l):
            if not imports_done:
                out += ['import ' + x for x in new_imps]
                imports_done = True
            continue
        out.append(l)
    # collapse runs of >2 blank lines
    res = []
    for l in out:
        if not l.strip() and len(res) >= 2 and not res[-1].strip() and not res[-2].strip():
            continue
        res.append(l)
    new = '\n'.join(res)
    if new != '\n'.join(src_text[mod]):
        open(os.path.join(root, 'src', mod + '.lean'), 'w', encoding='utf8').write(new)

# lakefile roots
lf = os.path.join(root, 'lakefile.toml')
t = open(lf).read()
for mod in whole:
    t = t.replace('  "%s",\n' % mod, '').replace(',\n  "%s"\n' % mod, '\n')
open(lf, 'w').write(t)
print('applied')
