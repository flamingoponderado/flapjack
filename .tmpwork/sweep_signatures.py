"""Read-only sweep: compare every tagged declaration added since origin/main
with its HOL typed capture.

Checks
  A. conjunction premise: capture premise contains a top-level /\\ but Lean has
     more than one premise (hypothesis binder or top-level ->).
  B. free variable before an explicitly forall-quantified one (Lean binder
     order vs capture's outermost forall group).
  C. capture with no explicit forall: Lean free variables must follow the order
     of first occurrence in the capture.

Writes nothing; prints a summary and the flagged rows.
"""
import json, re, subprocess, glob, sys, os

ROOT = '/home/zksecurity/galette/flapjack'
os.chdir(ROOT)

def strip_lean_comments(text):
    out = []
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
            continue
        if depth and text.startswith('-/', i):
            depth -= 1
            i += 2
            continue
        if depth:
            i += 1
            continue
        out.append(text[i])
        i += 1
    return ''.join(out)

def top_level_positions(s, ch, openers='({[', closers=')}]'):
    """Indices of `ch` at bracket depth 0."""
    res = []
    depth = 0
    i = 0
    while i < len(s):
        c = s[i]
        if c in openers:
            depth += 1
        elif c in closers:
            depth -= 1
        elif depth == 0 and s.startswith(ch, i):
            res.append(i)
            i += len(ch)
            continue
        i += 1
    return res

def split_top(s, sep):
    pos = top_level_positions(s, sep)
    parts = []
    last = 0
    for p in pos:
        parts.append(s[last:p])
        last = p + len(sep)
    parts.append(s[last:])
    return parts

def lean_signature(path, name):
    src = strip_lean_comments(open(path, encoding='utf-8', errors='replace').read())
    m = re.search(r'^\s*(?:@\[[^\n]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|public\s+)*'
                  r'(theorem|lemma|def|abbrev|inductive|structure)\s+' + re.escape(name) + r'\b',
                  src, re.M)
    if not m:
        return None
    start = m.end()
    # stop at the assignment
    rest = src[start:]
    cut = rest.find(':=')
    if cut >= 0:
        rest = rest[:cut]
    else:
        cut = rest.find('where')
        if cut >= 0:
            rest = rest[:cut]
    return (m.group(1), re.sub(r'\s+', ' ', rest).strip())

def parse_lean(sig):
    """Return (binders [(name, type)], type_text)."""
    # find last top-level ':' (outside brackets)
    colons = top_level_positions(sig, ':')
    if not colons:
        return [], sig
    split = colons[-1]
    binder_text = sig[:split]
    type_text = sig[split + 1:].strip()
    binders = []
    depth = 0
    cur = ''
    for c in binder_text:
        if c in '({[':
            depth += 1
            if depth == 1:
                cur = ''
                continue
        if c in ')}]':
            depth -= 1
            if depth == 0:
                binders.append(cur.strip())
                cur = ''
                continue
        if depth == 0 and c == ' ':
            continue
        if depth >= 1:
            cur += c
    out = []
    for b in binders:
        if ':' in b:
            n, t = b.split(':', 1)
            out.append((n.strip(), t.strip()))
        else:
            out.append((b.strip(), ''))
    return out, type_text

PROP_MARKERS = ('=', '≠', '∈', '∀', '¬', '↔', '∧', '≤', '<', '>')

def looks_prop(t):
    if not t:
        return False
    if t.startswith('∀') or t.startswith('∃'):
        return True
    if any(m in t for m in ('=', '≠', '∈', '¬', '↔', '∧', '≤')):
        return True
    # '→' alone: could be a function type; treat as prop only if it also has a prop marker
    return False

def main():
    base = json.loads(subprocess.run(['git', 'show', 'origin/main:docs/HOL-THEOREM-MAP.json'],
                                     capture_output=True, text=True).stdout)
    old = {(r['hol_path'], r['hol_name']) for r in base}
    cur = json.load(open('docs/HOL-THEOREM-MAP.json'))
    new = [r for r in cur if (r['hol_path'], r['hol_name']) not in old]

    captures = {}
    for p in glob.glob('scripts/hol-probes/*.out'):
        for line in open(p, encoding='utf-8', errors='replace'):
            m = re.match(r'^([A-Za-z0-9_\']+)_typed=(.*)$', line.strip())
            if m and m.group(1) not in captures:
                captures[m.group(1)] = m.group(2)

    flags = {'A': [], 'B': [], 'C': [], 'no_capture': [], 'no_decl': []}
    checked = 0
    for r in new:
        cap = captures.get(r['hol_name'])
        if cap is None:
            flags['no_capture'].append(r['lean_name'])
            continue
        got = lean_signature(r['lean_path'], r['lean_name'])
        if got is None:
            flags['no_decl'].append(r['lean_name'])
            continue
        kind, sig = got
        checked += 1
        binders, typ = parse_lean(sig)
        arrows = len(split_top(typ, '→')) - 1
        props = sum(1 for n, t in binders if looks_prop(t))

        # explicit foralls in the capture
        forall_groups = re.findall(r'∀\s*\(([^)]*)\)', cap)
        explicit = set()
        for g in forall_groups:
            for part in g.split(')'):
                pass
            for name in re.findall(r'([A-Za-z][A-Za-z0-9_\']*)\s*:', g):
                explicit.add(name)

        # A: conjunction premise
        premises = split_top(cap, '⇒')
        hol_prem = '⇒'.join(premises[:-1]) if len(premises) > 1 else ''
        if '∧' in hol_prem:
            if props + arrows > 1:
                flags['A'].append((r['lean_name'], props + arrows, hol_prem[:80]))

        # B: explicit binder after a free one (theorems only; defs keep HOL's
        # argument order, which is not a quantifier order)
        if kind in ('theorem', 'lemma') and explicit:
            lean_names = [n for n, _ in binders if re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", n)]
            seen_free = False
            for n in lean_names:
                if n in explicit:
                    if seen_free:
                        flags['B'].append((r['lean_name'], lean_names, sorted(explicit)))
                        break
                else:
                    if n in cap:
                        seen_free = True

        # C: no explicit forall -> order of first occurrence (theorems only)
        if kind in ('theorem', 'lemma') and not explicit:
            order = []
            for m in re.finditer(r'\b([A-Za-z][A-Za-z0-9_\']*)\b', cap):
                w = m.group(1)
                if w in lean_names and w not in order:
                    order.append(w)
            present = [n for n in lean_names if n in cap]
            if present and order and [n for n in present if n in order] != [n for n in order if n in present]:
                flags['C'].append((r['lean_name'], lean_names, order))

    print(f'new rows: {len(new)}  checked with capture+decl: {checked}')
    for k in ('A', 'B', 'C'):
        print(f'{k} flags: {len(flags[k])}')
    print(f'no capture: {len(flags["no_capture"])}')
    print(f'no decl: {len(flags["no_decl"])}')
    for k in ('A', 'B', 'C'):
        print(f'--- {k} ---')
        for f in flags[k]:
            print(f)

if __name__ == '__main__':
    main()
