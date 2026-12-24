#!/usr/bin/env python3
"""Prototype colouring oracle for flapjack word_alloc.
usage: ra.py dump.txt out.cols [stats]"""
import sys, collections, threading

sys.setrecursionlimit(1000000)
threading.stack_size(512 * 1024 * 1024)


def parse_tree(s):
    toks = s.replace('(', ' ( ').replace(')', ' ) ').split()
    pos = 0

    def nums():
        nonlocal pos
        out = []
        while toks[pos] not in ('(', ')', '|'):
            out.append(int(toks[pos])); pos += 1
        return out

    def node():
        nonlocal pos
        assert toks[pos] == '('; pos += 1
        t = toks[pos]; pos += 1
        if t == 'D':
            w = nums(); assert toks[pos] == '|'; pos += 1
            r = nums(); assert toks[pos] == ')'; pos += 1
            return ('D', w, r)
        if t == 'S':
            v = nums(); pos += 1
            return ('S', v)
        if t == 'B':
            if toks[pos] == '-':
                pos += 1; fx = None
            else:
                pos += 1; fx = nums(); pos += 1
            l = node(); r = node(); pos += 1
            return ('B', fx, l, r)
        if t == 'Q':
            l = node(); r = node(); pos += 1
            return ('Q', l, r)
        raise ValueError(t)
    return node()


def pairs(l, n):
    return [tuple(l[i:i + n]) for i in range(0, len(l) - n + 1, n)]


def read_dump(path):
    funs = []
    cur = None
    for line in open(path):
        line = line.rstrip('\n')
        if not line:
            continue
        tag, _, rest = line.partition(' ')
        ints = lambda: [int(x) for x in rest.split()]
        if tag == 'F':
            i, name, args, k = ints()
            cur = dict(idx=i, name=name, args=args, k=k)
            funs.append(cur)
        elif tag == 'T':
            cur['tree'] = rest
        elif tag == 'X':
            cur['forced'] = pairs(ints(), 2)
        elif tag == 'O':
            cur['fs'] = set(ints())
        elif tag == 'P':
            cur['prefs'] = pairs(ints(), 3)
        elif tag == 'W':
            cur['w'] = pairs(ints(), 2)
        elif tag == 'M':
            cur['moves'] = pairs(ints(), 3)
    return funs


def interference(tree):
    adj = collections.defaultdict(set)
    maxlive = [0]

    def add(new, S):
        new = [v for v in dict.fromkeys(new)]
        for v in new:
            adj[v]
            for u in S:
                if u != v:
                    adj[v].add(u); adj[u].add(v)
        for i, v in enumerate(new):
            for u in new[i + 1:]:
                if u != v:
                    adj[v].add(u); adj[u].add(v)

    def clique(s):
        s = list(dict.fromkeys(s))
        add(s, [])
        maxlive[0] = max(maxlive[0], len(s))
        return set(s)

    def chk(t, live):
        tag = t[0]
        if tag == 'D':
            _, w, r = t
            add([x for x in w if x not in live], live)
            l2 = live - set(w)
            add([x for x in r if x not in l2], l2)
            out = l2 | set(r)
            maxlive[0] = max(maxlive[0], len(out), len(live | set(w)))
            return out
        if tag == 'S':
            return clique(t[1])
        if tag == 'B':
            _, fx, l, r = t
            lo = chk(l, live)
            ro = chk(r, live)
            if fx is None:
                add(list(ro - lo), lo)
                out = lo | ro
                maxlive[0] = max(maxlive[0], len(out))
                return out
            return clique(fx)
        if tag == 'Q':
            _, l, r = t
            return chk(l, chk(r, live))
        raise ValueError(tag)

    res = {}

    def run():
        res['live'] = chk(tree, set())
    th = threading.Thread(target=run); th.start(); th.join()
    return adj, maxlive[0]


def is_phy(x): return x % 2 == 0
def is_stack(x): return x % 4 == 3


def allocate(f, opts):
    k = f['k']
    tree = parse_tree(f['tree'])
    adj, maxlive = interference(tree)
    for a, b in f['forced']:
        if a != b:
            adj[a].add(b); adj[b].add(a)
    cost = collections.Counter()
    for v, w in f['w']:
        cost[v] += w
    # move affinities (weighted)
    aff = collections.defaultdict(collections.Counter)
    for w, x, y in f['moves']:
        if x != y:
            aff[x][y] += w; aff[y][x] += w
    for p, x, y in f['prefs']:
        if x != y:
            aff[x][y] += 0  # ensure key
    nodes = set(adj) | set(cost)
    for x in list(aff):
        nodes.add(x)
    virt = [v for v in nodes if not is_phy(v)]
    col = {}
    for v in nodes:
        if is_phy(v):
            col[v] = v // 2
    # --- coalescing (union-find), Briggs conservative on register graph
    parent = {v: v for v in nodes}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]; v = parent[v]
        return v
    members = {v: {v} for v in nodes}
    gadj = {v: set(adj[v]) for v in nodes}
    mv = []
    for x in aff:
        for y, w in aff[x].items():
            if x < y:
                mv.append((w, x, y))
    mv.sort(reverse=True)
    ucost = collections.Counter(cost)
    for w, x, y in f['moves']:
        if x != y:
            ucost[x] -= w; ucost[y] -= w
    wstack = {v: is_stack(v) for v in nodes}
    waff = collections.defaultdict(collections.Counter)
    if opts.get('coalesce', True):
        for w, x, y in mv:
            a, b = find(x), find(y)
            if a == b or b in gadj[a]:
                continue
            if opts.get('stackguard', False):
                sa_ = any(is_stack(m) for m in members[a]); sb_ = any(is_stack(m) for m in members[b])
                if sa_ != sb_:
                    other = b if sa_ else a
                    # total move weight between the two webs
                    tot = sum(wt for m in members[other] for y2, wt in aff[m].items() if (find(y2) == (a if sa_ else b)))
                    if max(ucost[other], 0) > tot:
                        continue
            if is_phy(a) and is_phy(b):
                continue
            # stack constraint compatibility
            sa = any(is_stack(m) for m in members[a]); sb = any(is_stack(m) for m in members[b])
            pa = is_phy(a) or any(is_phy(m) for m in members[a]); pb = is_phy(b) or any(is_phy(m) for m in members[b])
            if (sa and pb) or (sb and pa):
                continue
            nb = gadj[a] | gadj[b]
            if opts.get('briggs', True):
                sig = sum(1 for n in nb if len(gadj[n]) >= k)
                if sig >= k and not (is_phy(a) or is_phy(b)):
                    continue
                if (is_phy(a) or is_phy(b)):
                    # George test toward precoloured node
                    p, o = (a, b) if is_phy(a) else (b, a)
                    if not all(len(gadj[t]) < k or p in gadj[t] or is_phy(t) for t in gadj[o]):
                        continue
            # merge b into a (keep phy as representative)
            if is_phy(b):
                a, b = b, a
            parent[b] = a
            members[a] |= members[b]
            for n in gadj[b]:
                gadj[n].discard(b); gadj[n].add(a)
            gadj[a] |= gadj[b]
            gadj[a].discard(a)
            del gadj[b]
            cost[a] += cost[b]
            ucost[a] += ucost[b]
    if opts.get('netcost', False):
        for w, x, y in f['moves']:
            if x != y and find(x) == find(y):
                cost[find(x)] -= 2 * w
    reps = [v for v in gadj if not is_phy(v)]
    stackonly = {r for r in reps if any(is_stack(m) for m in members[r])}
    regcand = [r for r in reps if r not in stackonly]
    # --- simplify / optimistic select (Chaitin-Briggs) on register candidates
    deg = {r: sum(1 for n in gadj[r] if not (n in stackonly)) for r in regcand}
    stack = []
    work = set(regcand)
    low = [r for r in work if deg[r] < k]
    inlow = set(low)
    while work:
        if low:
            r = low.pop()
            if r not in work:
                continue
        else:
            r = min(work, key=lambda r: (cost[r] + 1) / (deg[r] + 1))
        work.discard(r); stack.append(r)
        for n in gadj[r]:
            if n in work:
                deg[n] -= 1
                if deg[n] < k and n not in inlow:
                    inlow.add(n); low.append(n)
    spilled = set(stackonly)
    rcol = {}
    for r in reversed(stack):
        used = set()
        for n in gadj[r]:
            if is_phy(n):
                used.add(n // 2)
            elif n in rcol:
                used.add(rcol[n])
        free = [c for c in range(k) if c not in used]
        if not free:
            spilled.add(r); continue
        # bias toward partners' colours
        pref = collections.Counter()
        for m in members[r]:
            for y, w in aff[m].items():
                ry = find(y) if y in parent else y
                c = (ry // 2) if is_phy(ry) else rcol.get(ry)
                if c is not None and c in free:
                    pref[c] += w + 1
        rcol[r] = max(free, key=lambda c: (pref[c], -c)) if pref else free[0]
    if opts.get('evict', False):
        import heapq
        regset = set(regcand)
        changed = True; rounds = 0
        while changed and rounds < 8:
            changed = False; rounds += 1
            cand = sorted((r for r in spilled if r in regset), key=lambda r: -cost[r])
            for s_ in cand:
                if s_ not in spilled: continue
                block = collections.defaultdict(list); bad = set()
                for n in gadj[s_]:
                    if is_phy(n): bad.add(n // 2)
                    elif n in rcol: block[rcol[n]].append(n)
                best = None
                for c in range(k):
                    if c in bad: continue
                    bc = sum(max(cost[n], 0) for n in block[c])
                    if best is None or bc < best[0]: best = (bc, c)
                if best is None: continue
                bc, c = best
                if bc * 1.0 < cost[s_]:
                    for n in block[c]:
                        del rcol[n]; spilled.add(n)
                    rcol[s_] = c; spilled.discard(s_); changed = True
    # --- stack slots for spilled reps: greedy with affinity
    scol = {}
    order = sorted(spilled, key=lambda r: -cost[r])
    for r in order:
        used = set()
        for n in gadj[r]:
            if is_phy(n):
                used.add(n // 2)
            elif n in rcol:
                pass
            elif n in scol:
                used.add(scol[n])
        pref = collections.Counter()
        for m in members[r]:
            for y, w in aff[m].items():
                ry = find(y) if y in parent else y
                c = (ry // 2) if is_phy(ry) else scol.get(ry)
                if c is not None and c >= k and c not in used:
                    pref[c] += w + 1
        if pref:
            scol[r] = max(pref, key=lambda c: (pref[c], -c))
        else:
            c = k
            while c in used:
                c += 1
            scol[r] = c
    out = {}
    for r in gadj:
        c = (r // 2) if is_phy(r) else rcol.get(r, scol.get(r))
        for m in members[r]:
            if not is_phy(m):
                out[m] = c
    stats = dict(nvars=len(virt), maxlive=maxlive, spilled=len(spilled - stackonly),
                 stackonly=len(stackonly),
                 spillcost=sum(cost[r] for r in spilled - stackonly))
    return out, stats


def main():
    funs = read_dump(sys.argv[1])
    opts = {}
    for a in sys.argv[3:]:
        k, _, v = a.partition('=')
        opts[k] = v if v.isdigit() and len(v) > 1 else (v not in ('0', 'false'))
    only = None
    with open(sys.argv[2], 'w') as fo:
        for f in funs:
            if len(f['tree']) > int(opts.get('maxtree', 1000000)):
                continue
            col, st = allocate(f, opts)
            fo.write(str(f['idx']) + ' ' + ' '.join(f'{v} {c}' for v, c in sorted(col.items())) + '\n')
            if opts.get('stats'):
                print(f['idx'], f['name'], st, file=sys.stderr)


if __name__ == '__main__':
    main()
