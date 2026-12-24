#!/usr/bin/env python3
"""Colouring oracle for Flapjack word_alloc, with splitting on SSA copy points.
usage: ra4.py dump.txt out.cols [opt=val ...]
Phase 1 (as ra3): aggressive coalescing into webs, Chaitin-Briggs select, eviction.
Phase 2: every web has a home slot; units (sets of names of one web, connected
by moves of weight >= t) compete for registers by benefit; a unit that cannot
get a register is split along its cheapest moves and its parts retried.
Phase 3: single-name local search.
The result is only a colouring: validated by oracleColourOk in the compiler."""
import sys, collections, heapq
sys.path.insert(0, __import__('os').path.dirname(__file__))
from ra3 import parse_tree, read_dump, interference, is_phy, is_stack, pairs


def allocate(f, opts):
    k = f['k']
    tree = parse_tree(f['tree'])
    adj, maxlive = interference(tree)
    for a, b in f['forced']:
        if a != b:
            adj[a].add(b); adj[b].add(a)
    W = collections.Counter()
    for v, w in f['w']:
        W[v] += w
    aff = collections.defaultdict(collections.Counter)
    for w, x, y in f['moves']:
        if x != y:
            aff[x][y] += w; aff[y][x] += w
    nodes = set(adj) | set(W) | set(aff)
    for v in nodes:
        adj[v]
    ucost = collections.Counter()
    for v in nodes:
        ucost[v] = max(W[v] - sum(aff[v].values()), 0)
    # ---------- phase 1: webs by aggressive coalescing
    parent = {v: v for v in nodes}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]; v = parent[v]
        return v
    members = {v: {v} for v in nodes}
    gadj = {v: set(adj[v]) for v in nodes}
    wu = collections.Counter(ucost)      # web: sum of non-move use weights
    mv = sorted(((w, x, y) for x in aff for y, w in aff[x].items() if x < y), reverse=True)
    for w, x, y in mv:
        a, b = find(x), find(y)
        if a == b or b in gadj[a]:
            continue
        if is_phy(a) and is_phy(b):
            continue
        sa = any(is_stack(m) for m in members[a]); sb = any(is_stack(m) for m in members[b])
        pa = is_phy(a); pb = is_phy(b)
        if (sa and pb) or (sb and pa):
            continue
        if sa != sb and opts.get('stackguard', 1):
            other = b if sa else a
            tgt = a if sa else b
            tot = sum(wt for m in members[other] for y2, wt in aff[m].items() if find(y2) == tgt)
            if wu[other] > tot:
                continue
        if is_phy(b):
            a, b = b, a
        parent[b] = a
        members[a] |= members[b]
        for n in gadj[b]:
            gadj[n].discard(b); gadj[n].add(a)
        gadj[a] |= gadj[b]
        gadj[a].discard(a)
        del gadj[b]
        wu[a] += wu[b]
    web = {v: find(v) for v in nodes}
    # external move weight of a web (moves to other webs)
    def webcost(r):
        return wu[r]
    reps = [v for v in gadj if not is_phy(v)]
    stackonly = {r for r in reps if any(is_stack(m) for m in members[r])}
    regcand = [r for r in reps if r not in stackonly]
    deg = {r: sum(1 for n in gadj[r] if n not in stackonly) for r in regcand}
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
            r = min(work, key=lambda r: (wu[r] + 1) / (deg[r] + 1))
        work.discard(r); stack.append(r)
        for n in gadj[r]:
            if n in work:
                deg[n] -= 1
                if deg[n] < k and n not in inlow:
                    inlow.add(n); low.append(n)
    spilled = set(stackonly)
    rcol = {}

    def webpref(r, free, colof):
        pref = collections.Counter()
        for m in members[r]:
            for y, w in aff[m].items():
                ry = web[y]
                c = (ry // 2) if is_phy(ry) else colof(ry)
                if c is not None and c in free:
                    pref[c] += w + 1
        return pref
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
        pref = webpref(r, set(free), rcol.get)
        rcol[r] = max(free, key=lambda c: (pref[c], -c)) if pref else free[0]
    regset = set(regcand)
    changed = True; rounds = 0
    while changed and rounds < 8:
        changed = False; rounds += 1
        for s_ in sorted((r for r in spilled if r in regset), key=lambda r: -wu[r]):
            if s_ not in spilled:
                continue
            block = collections.defaultdict(list); bad = set()
            for n in gadj[s_]:
                if is_phy(n): bad.add(n // 2)
                elif n in rcol: block[rcol[n]].append(n)
            best = None
            for c in range(k):
                if c in bad: continue
                bc = sum(wu[n] for n in block[c])
                if best is None or bc < best[0]: best = (bc, c)
            if best is None: continue
            bc, c = best
            if bc < wu[s_]:
                for n in block[c]:
                    del rcol[n]; spilled.add(n)
                rcol[s_] = c; spilled.discard(s_); changed = True
    # ---------- home slots for all webs
    home = {}
    def slot_for(r):
        used = set()
        for n in gadj[r]:
            if is_phy(n): used.add(n // 2)
            if n in home: used.add(home[n])
        pref = collections.Counter()
        for m in members[r]:
            for y, w in aff[m].items():
                ry = web[y]
                c = home.get(ry)
                if c is not None and c not in used:
                    pref[c] += w + 1
        if pref:
            return max(pref, key=lambda c: (pref[c], -c))
        c = k
        while c in used:
            c += 1
        return c
    for r in sorted(spilled, key=lambda r: -wu[r]):
        home[r] = slot_for(r)
    for r in sorted((r for r in reps if r not in spilled), key=lambda r: -wu[r]):
        home[r] = slot_for(r)
    physwebs = [r for r in gadj if is_phy(r) and len(members[r]) > 1]
    for r in physwebs:
        home[r] = slot_for(r)
    col = {}
    for v in nodes:
        if is_phy(v):
            col[v] = v // 2
        else:
            r = web[v]
            col[v] = (r // 2) if is_phy(r) else rcol[r] if r in rcol else home[r]
    def total_cost():
        t = 0
        for n in nodes:
            if is_phy(n): continue
            if col[n] >= k: t += ucost[n]
            for m, w in aff[n].items():
                if is_phy(m) or n < m:
                    a_, b_ = col[n], col[m]
                    if a_ != b_: t += 2 * w if (a_ >= k and b_ >= k) else w
        return t / 2**20
    stats = dict(nvars=len(nodes), maxlive=maxlive, webs=len(reps), spilled=len(spilled - stackonly), c1=total_cost())
    if not opts.get('split', 1):
        return {v: c for v, c in col.items() if not is_phy(v)}, stats
    # ---------- phase 2: units and splitting
    fixed_stack = {v for v in nodes if is_stack(v)} | (set(f['fs']) & nodes)

    def mc(w, a, b):
        if a == b: return 0
        if a >= k and b >= k: return 2 * w
        return w

    def unit_cost(U, c):
        """cost of unit U (set of names) if all take colour c, given the others"""
        t = 0
        if c >= k:
            for n in U:
                t += ucost[n]
        for n in U:
            for m, w in aff[n].items():
                if m not in U:
                    t += mc(w, c, col[m])
        return t

    def blockers(U, c):
        bl = set()
        for n in U:
            for m in adj[n]:
                if col[m] == c:
                    bl.add(m)
        return bl

    def components(U, thr):
        """connected components of U under moves of weight >= thr"""
        seen = set(); out = []
        for s in U:
            if s in seen: continue
            comp = {s}; st = [s]; seen.add(s)
            while st:
                n = st.pop()
                for m, w in aff[n].items():
                    if w >= thr and m in U and m not in seen:
                        seen.add(m); comp.add(m); st.append(m)
            out.append(comp)
        return out

    unit_of = {}          # name -> unit id (for names in registers)
    units = {}            # id -> set of names
    nid = [0]

    def assign(U, c):
        i = nid[0]; nid[0] += 1
        units[i] = U
        for n in U:
            col[n] = c; unit_of[n] = i

    def unassign(i):
        U = units.pop(i)
        for n in U:
            col[n] = home[web[n]]; del unit_of[n]
        return U

    for r in rcol:
        assign(set(members[r]), rcol[r])
    for r in physwebs:
        assign({m for m in members[r] if not is_phy(m)}, r // 2)
    queue = []
    cnt = [0]

    def push(U):
        U = {n for n in U if n not in fixed_stack}
        if not U: return
        b = sum(ucost[n] for n in U)
        cnt[0] += 1
        heapq.heappush(queue, (-b, cnt[0], U))
    for r in spilled:
        if r not in stackonly:
            push(set(members[r]))
        else:
            # names of a stack-only web that are not themselves stack-only may still split off
            push(set(members[r]))
    budget = int(opts.get('budget', 200000))
    evict_ok = opts.get('evict2', 1)
    while queue and budget > 0:
        budget -= 1
        _, _, U = heapq.heappop(queue)
        if any(n in unit_of for n in U):
            continue
        h = home[web[next(iter(U))]]
        cs = unit_cost(U, h)
        best = None
        for c in range(k):
            bl = blockers(U, c)
            if any(is_phy(b) for b in bl):
                continue
            cr = unit_cost(U, c)
            gain = cs - cr
            if gain <= 0:
                continue
            ev = set(unit_of[b] for b in bl)
            loss = 0
            if ev:
                if not evict_ok:
                    continue
                for i in ev:
                    V = units[i]
                    loss += unit_cost(V, home[web[next(iter(V))]]) - unit_cost(V, col[next(iter(V))])
            if gain - loss > 0 and (best is None or gain - loss > best[0]):
                best = (gain - loss, c, ev)
        if best is not None:
            _, c, ev = best
            for i in ev:
                push(unassign(i))
            assign(U, c)
            continue
        # split along the cheapest internal moves
        if len(U) > 1:
            ws = sorted({w for n in U for m, w in aff[n].items() if m in U})
            for t in ws:
                comps = components(U, t + 1)
                if len(comps) > 1:
                    for cpt in comps:
                        push(cpt)
                    break
    stats['c2'] = total_cost()
    # ---------- phase 3: single-name local search
    for _ in range(int(opts.get('ls', 2))):
        ch = 0
        for n in nodes:
            if is_phy(n) or n in fixed_stack:
                continue
            cur = col[n]
            used = {col[m] for m in adj[n]}
            cands = [c for c in range(k) if c not in used]
            h = home[web[n]]
            if h not in used:
                cands.append(h)
            if not cands: continue
            bestc = min(cands, key=lambda c: unit_cost({n}, c))
            if unit_cost({n}, bestc) < unit_cost({n}, cur):
                if n in unit_of:
                    i = unit_of.pop(n); units[i].discard(n)
                col[n] = bestc; ch += 1
                if bestc < k:
                    i = nid[0]; nid[0] += 1; units[i] = {n}; unit_of[n] = i
        if not ch: break
    stats['c3'] = total_cost()
    for v in nodes:
        for u in adj[v]:
            assert col[v] != col[u], ('clash', f['idx'], v, u, col[v])
    stats['regnames'] = sum(1 for v in nodes if not is_phy(v) and col[v] < k)
    return {v: c for v, c in col.items() if not is_phy(v)}, stats


def work(args):
    f, opts = args
    col, st = allocate(f, opts)
    return f['idx'], f['name'], col, st


def main():
    funs = read_dump(sys.argv[1])
    opts = {}
    for a in sys.argv[3:]:
        kk, _, v = a.partition('=')
        opts[kk] = int(v)
    import multiprocessing as mp
    with mp.Pool(int(opts.get('jobs', 8))) as pool:
        res = pool.map(work, [(f, opts) for f in funs], chunksize=4)
    with open(sys.argv[2], 'w') as fo:
        for idx, name, col, st in res:
            fo.write(str(idx) + ' ' + ' '.join(f'{v} {c}' for v, c in sorted(col.items())) + '\n')
            if opts.get('stats'):
                print(idx, name, st, file=sys.stderr)


if __name__ == '__main__':
    main()
