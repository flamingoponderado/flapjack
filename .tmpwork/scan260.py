import os, re, collections

ROOT = '/home/zksecurity/galette/flapjack'
SKIP_DIRS = {'.lake', '.git', '.tmpwork', '.claude', 'cakeml', 'HOL', 'hol4', 'venv', 'build', 'node_modules'}
KEYWORDS = set('''by simp simp_all rw cases with intro intros have let exact apply refine unfold
subst rfl trivial assumption contradiction omega aesop grind by_cases obtain rcases constructor
dsimp split all_goals any_goals try first repeat next case calc show from fun do at using this
norm_num ring linarith nlinarith positivity push_cast field_simp ring_nf linear_combination
interval_cases decide skip swap exfalso absurd classical generalize clear rename injection congr
funext left right exists use simpa simp_rw rwa erw nth_rewrite conv suffices induction set
private protected public abbrev structure inductive class deriving variable variables
set_option sorry admit native_decide trans simp_only dsimp_only simp_intro split_ifs
attribute local instance where open section namespace end theorem lemma def noncomputable
'''.split())

ident_re = re.compile(r"[A-Za-z_\u03b1-\u03c9][A-Za-z0-9_'!?\u03b1-\u03c9]*")
num_re = re.compile(r"\b\d+\b")

def strip_comments(lines):
    out, depth = [], 0
    for ln in lines:
        i, res = 0, ''
        while i < len(ln):
            if depth > 0:
                if ln.startswith('/-', i): depth += 1; i += 2; continue
                if ln.startswith('-/', i): depth -= 1; i += 2; continue
                i += 1; continue
            if ln.startswith('/-', i): depth += 1; i += 2; continue
            if ln.startswith('--', i): break
            res += ln[i]; i += 1
        out.append(res)
    return out

def normalize(line, alpha):
    s = re.sub(r'\s+', ' ', line.strip())
    s = num_re.sub('N', s)
    if not alpha:
        return s
    seen = {}
    def repl(m):
        t = m.group(0)
        if t in KEYWORDS:
            return t
        if t not in seen:
            seen[t] = 'V%d' % (len(seen) + 1)
        return seen[t]
    return ident_re.sub(repl, s)

blocks = collections.defaultdict(list)
raw_blocks = collections.defaultdict(list)

def emit(run, start, rel):
    n = len(run)
    for w in range(5, min(n, 14) + 1):
        for off in range(0, n - w + 1):
            chunk = run[off:off+w]
            key = '\n'.join(normalize(l, True) for l in chunk)
            blocks[(w, key)].append((rel, start + off + 1))
            key2 = '\n'.join(normalize(l, False) for l in chunk)
            raw_blocks[(w, key2)].append((rel, start + off + 1))

for dirpath, dirnames, filenames in os.walk(ROOT):
    dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
    rel = os.path.relpath(dirpath, ROOT)
    if rel == 'Flapjack/Test' or rel.startswith('Flapjack/Test/'):
        dirnames[:] = []
        continue
    for fn in filenames:
        if not fn.endswith('.lean'):
            continue
        try:
            text = strip_comments(open(os.path.join(dirpath, fn), encoding='utf-8').read().splitlines())
        except Exception:
            continue
        run, run_start = [], 0
        for i, ln in enumerate(text):
            if ln.strip() == '' or len(ln) == len(ln.lstrip()):
                if len(run) >= 5:
                    emit(run, run_start, rel)
                run = []
            else:
                if not run:
                    run_start = i
                run.append(ln)
        if len(run) >= 5:
            emit(run, run_start, rel)

def report(title, table, min_count=4, top=40):
    rows = []
    for (w, key), occ in table.items():
        if len(occ) < min_count:
            continue
        files = collections.Counter(f for f, _ in occ)
        rows.append(((len(occ) - 1) * w, w, len(occ), files, key, occ))
    rows.sort(key=lambda r: -r[0])
    out, used = [], []
    for score, w, cnt, files, key, occ in rows:
        sites = frozenset(occ)
        if any(sites <= u for u in used):
            continue
        used.append(sites)
        out.append((score, w, cnt, files, key, occ))
        if len(out) >= top:
            break
    with open('/tmp/flapjack-task-260-progress.md', 'a') as f:
        f.write('\n## %s\n\n' % title)
        for i, (score, w, cnt, files, key, occ) in enumerate(out, 1):
            f.write('### %d. score %d  (%d occurrences x %d lines)\n' % (i, score, cnt, w))
            for fn, c in files.most_common():
                f.write('- %s (%d)\n' % (fn, c))
            f.write('\n```\n%s\n```\n\n' % key)

open('/tmp/flapjack-task-260-progress.md', 'w').write('# Task 260 scan: repeated tactic blocks (5+ lines, 4+ occurrences)\n')
report('Alpha-renamed (identifiers normalized)', blocks)
report('Exact text (whitespace-stripped)', raw_blocks)
print('done')
