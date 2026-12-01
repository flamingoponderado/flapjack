import os, re, collections

ROOT = '/home/zksecurity/galette/flapjack'
SKIP_DIRS = {'.lake', '.git', '.tmpwork', '.claude', 'cakeml', 'HOL', 'hol4', 'venv', 'build', 'node_modules'}
TACTIC = set('''simp simp_all simp_only rw rw_mod_cast cases intro intros have let exact apply
refine unfold subst rfl trivial assumption contradiction omega aesop grind by_cases obtain
rcases constructor dsimp dsimp_only split all_goals any_goals try first repeat repeat' next
case calc show norm_num ring linarith nlinarith positivity push_cast field_simp ring_nf
linear_combination interval_cases decide skip swap exfalso absurd classical generalize clear
rename injection congr funext left right exists use simpa simp_rw rwa erw nth_rewrite conv
suffices induction set trace_state exact_mod_cast trans contrapose push_neg by_contra haveI
letI rintro fin_cases split_ifs simp_intro guard_target fail_if_success succeed_if try?
simpa_only simp_wf simp_arith simp_all_arith simp? rw? conv? refine' exact' apply' rfl'
assumption' trivial' aesop? grind? omega' decide' split?' subst_vars substs injections
exact_mod_cast' norm_cast norm_cast0 push_cast' interval_cases' linarith' nlinarith'
positivity' field_simp' ring' ring_nf' linear_combination' decide_eq_true_eq decide_eq_false_iff_not
by_contra! contrapose! omega! simp_intro! cases' obtain' rcases' have' let' set' calc'
unfold' rw' simp' aesop' subst' induction' generalize' clear' rename' congr' funext'
left' right' exists' use' refine' apply' exact' intro' intros' constructor' rfl' assumption'
trivial' contradiction' exfalso' absurd' suffices' show' trans' skip' swap' classical'
all_goals' any_goals' try' first' repeat' next' case' trace_state' guard_target'
fail_if_success' succeed_if' fin_cases' split_ifs' push_neg' norm_cast' push_cast'
norm_num' ring_nf' linarith' nlinarith' positivity' field_simp' linear_combination'
interval_cases' decide' simp_all' simp_only' dsimp_only' simp_rw' rwa' erw' nth_rewrite'
conv' induction' generalize' clear' rename' injection' congr' funext' left' right'
exists' use' simpa' simpa_only' rintro' haveI' letI' subst_vars' substs' injections'
exact_mod_cast' norm_cast0' omega' aesop' grind' by_cases' obtain' rcases' cases' split'
unfold' rw' simp' dsimp' exact' apply' refine' intro' intros' constructor' rfl' trivial'
assumption' contradiction' exfalso' absurd' suffices' show' calc' trans' skip' swap'
classical' all_goals' any_goals' try' first' repeat' next' case' trace_state'
guard_target' fail_if_success' succeed_if' fin_cases' split_ifs' push_neg' norm_cast'
push_cast' norm_num' ring' linarith' nlinarith' positivity' field_simp' ring_nf'
linear_combination' interval_cases' decide' simp_all' simp_only' dsimp_only' simp_rw'
rwa' erw' nth_rewrite' conv' induction' generalize' clear' rename' injection' congr'
funext' left' right' exists' use' simpa' rintro' haveI' letI' subst_vars' substs'
injections' exact_mod_cast' norm_cast0'
'''.split())

ident_re = re.compile(r"[A-Za-z_\u03b1-\u03c9][A-Za-z0-9_'!?\u03b1-\u03c9]*")
num_re = re.compile(r"\b\d+\b")
short_local = re.compile(r"^[A-Za-z\u03b1-\u03c9][A-Za-z0-9'!?]{0,3}$")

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

def first_token(s):
    s = s.lstrip()
    if s.startswith('·'): return '·'
    m = re.match(r"[A-Za-z_\u03b1-\u03c9][A-Za-z0-9_'!?]*", s)
    return m.group(0) if m else ''

def normalize(line, mode):
    s = re.sub(r'\s+', ' ', line.strip())
    s = num_re.sub('N', s)
    if mode == 'exact':
        return s
    seen = {}
    def repl(m):
        t = m.group(0)
        if t in TACTIC or not short_local.match(t):
            return t
        if t not in seen:
            seen[t] = 'V%d' % (len(seen) + 1)
        return seen[t]
    return ident_re.sub(repl, s)

def emit(run, start, rel):
    n = len(run)
    for w in range(5, min(n, 12) + 1):
        for off in range(0, n - w + 1):
            chunk = run[off:off+w]
            for mode in ('exact', 'short'):
                key = '\n'.join(normalize(l, mode) for l in chunk)
                tables[mode][(w, key)].append((rel, start + off + 1))

tables = {'exact': collections.defaultdict(list), 'short': collections.defaultdict(list)}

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
            stripped = ln.strip()
            if stripped == '' or first_token(stripped) not in TACTIC:
                if len(run) >= 5:
                    emit(run, run_start, rel)
                run = []
            else:
                if not run:
                    run_start = i
                run.append(ln)
        if len(run) >= 5:
            emit(run, run_start, rel)

def report(title, mode, min_count=4, top=40):
    table = tables[mode]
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
            for fn, c in files.most_common(6):
                f.write('- %s (%d)\n' % (fn, c))
            if len(files) > 6:
                f.write('- ... %d more files\n' % (len(files) - 6))
            f.write('\n```\n%s\n```\n\n' % key)

open('/tmp/flapjack-task-260-progress.md', 'w').write(
    '# Task 260 scan: repeated tactic blocks (5+ lines, 4+ occurrences)\n')
report('Exact text (whitespace-stripped)', 'exact')
report('Short local names renamed', 'short')
print('done')
