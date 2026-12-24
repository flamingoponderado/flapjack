import Flapjack.X64.ColourOracle

/-! # Untrusted register allocator of the x86-64 driver

`tableFor source` proposes one colouring per function. It is a port of
`scripts/colour-oracle/ra4.py` and works on the same inputs as `x64main --dump` writes.

Nothing in this file is trusted or verified. `x64CLIOutput_correct` holds for every
colouring table: `word_alloc` uses a colouring only when the verified check
`oracleColourOk` accepts it and runs the verified allocator otherwise. A mistake here
can only make the code slower. Flapjack driver infrastructure; no HOL declaration.

* Phase 1: aggressive coalescing into webs by move weight, Chaitin-Briggs select,
  eviction.
* Phase 2: every web has a home frame slot; units (sets of names of one web connected
  by moves) compete for registers by benefit; a unit that gets no register is split
  along its cheapest moves and its parts are retried.
* Phase 3: single-name local search. -/

namespace Flapjack.X64.ColourAlloc
open Flapjack Flapjack.RegAlloc Flapjack.Compiler.Backend
open Flapjack.X64.ColourOracle

abbrev NSet := Std.HashSet Nat

/-- What the allocator reads about one function. -/
structure Input where
  k : Nat
  tree : ClashTree
  forced : List (Nat × Nat)
  stackOnly : List Nat
  /-- (name, weight) per occurrence -/
  occ : List (Nat × Nat)
  /-- (weight, destination, source) per move -/
  moves : List (Nat × Nat × Nat)

def isPhy (x : Nat) : Bool := x % 2 == 0
def isStack (x : Nat) : Bool := x % 4 == 3

partial def treeVars : ClashTree → NSet → NSet
  | .delta w r, s => r.foldl (·.insert ·) (w.foldl (·.insert ·) s)
  | .set l, s => (nsList l).foldl (·.insert ·) s
  | .branch none l r, s => treeVars r (treeVars l s)
  | .branch (some f) l r, s => treeVars r (treeVars l ((nsList f).foldl (·.insert ·) s))
  | .seq l r, s => treeVars r (treeVars l s)

abbrev AdjM := StateM (Array NSet)

def addEdge (u v : Nat) : AdjM Unit :=
  if u == v then pure () else
    modify fun a => (a.modify u (·.insert v)).modify v (·.insert u)

def addNew (new : Array Nat) (live : NSet) : AdjM Unit := do
  for v in new do
    for u in live do
      addEdge v u
  for i in [0:new.size] do
    for j in [i+1:new.size] do
      addEdge new[i]! new[j]!

def clique (l : List Nat) : AdjM NSet := do
  let l := l.eraseDups
  addNew l.toArray {}
  return l.foldl (·.insert ·) {}

/-- Interference edges of a clash tree (backwards, as `check_clash_tree` reads it). -/
partial def interf (ix : Nat → Nat) : ClashTree → NSet → AdjM NSet
  | .delta w r, live => do
      let w := w.map ix
      let r := r.map ix
      addNew ((w.filter (!live.contains ·)).eraseDups.toArray) live
      let l2 := w.foldl (·.erase ·) live
      addNew ((r.filter (!l2.contains ·)).eraseDups.toArray) l2
      return r.foldl (·.insert ·) l2
  | .set s, _ => clique ((nsList s).map ix)
  | .branch none l r, live => do
      let lo ← interf ix l live
      let ro ← interf ix r live
      addNew (ro.toArray.filter (!lo.contains ·)) lo
      return ro.fold (·.insert ·) lo
  | .branch (some fx) l r, live => do
      let _ ← interf ix l live
      let _ ← interf ix r live
      clique ((nsList fx).map ix)
  | .seq l r, live => do
      interf ix l (← interf ix r live)

partial def findRoot (parent : Array Nat) (v : Nat) : Nat :=
  let p := parent[v]!
  if p == v then v else findRoot parent p

def moveCost (k w a b : Nat) : Nat :=
  if a == b then 0 else if a ≥ k && b ≥ k then 2 * w else w

abbrev Queue := Std.TreeMap (Nat × Nat) (Array Nat)
  (fun a b => (compare b.1 a.1).then (compare a.2 b.2))

/-- The colouring: (name, colour) for every virtual name. -/
def allocate (inp : Input) : Array (Nat × Nat) := Id.run do
  let k := inp.k
  -- names, numbered in increasing order
  let mut nameSet : NSet := treeVars inp.tree {}
  for (a, b) in inp.forced do
    nameSet := (nameSet.insert a).insert b
  for (v, _) in inp.occ do
    nameSet := nameSet.insert v
  for (_, x, y) in inp.moves do
    nameSet := (nameSet.insert x).insert y
  let name := nameSet.toArray.qsort (· < ·)
  let n := name.size
  let mut idx : Std.HashMap Nat Nat := {}
  for i in [0:n] do
    idx := idx.insert name[i]! i
  let idxF := idx
  let ix := fun v => idxF.getD v 0
  let phy := name.map isPhy
  let stk := name.map isStack
  let mut adjM := ((interf ix inp.tree {}).run (Array.replicate n {})).2
  for (a, b) in inp.forced do
    if a != b then
      let a := ix a
      let b := ix b
      adjM := (adjM.modify a (·.insert b)).modify b (·.insert a)
  let adj := adjM
  let mut wOcc := Array.replicate n 0
  for (v, w) in inp.occ do
    wOcc := wOcc.modify (ix v) (· + w)
  let mut affM : Array (Std.HashMap Nat Nat) := Array.replicate n {}
  for (w, x, y) in inp.moves do
    if x != y then
      let a := ix x
      let b := ix y
      affM := affM.modify a (fun m => m.insert b (m.getD b 0 + w))
      affM := affM.modify b (fun m => m.insert a (m.getD a 0 + w))
  let aff : Array (Array (Nat × Nat)) := affM.map fun m => m.toArray.qsort (fun p q => p.1 < q.1)
  let ucost := (Array.range n).map fun v => wOcc[v]! - (aff[v]!.foldl (· + ·.2) 0)
  -- phase 1: webs by aggressive coalescing
  let mut parent := Array.range n
  let mut members : Array (Array Nat) := (Array.range n).map (#[·])
  let mut hasStk := stk
  let mut gadj := adj
  let mut alive := Array.replicate n true
  let mut wu := ucost
  let mut mv : Array (Nat × Nat × Nat) := #[]
  for x in [0:n] do
    for (y, w) in aff[x]! do
      if x < y then mv := mv.push (w, x, y)
  mv := mv.qsort (fun p q => p.1 > q.1 || (p.1 == q.1 &&
    (p.2.1 > q.2.1 || (p.2.1 == q.2.1 && p.2.2 > q.2.2))))
  for (_, x, y) in mv do
    let mut a := x
    while parent[a]! != a do
      parent := parent.set! a parent[parent[a]!]!
      a := parent[a]!
    let mut b := y
    while parent[b]! != b do
      parent := parent.set! b parent[parent[b]!]!
      b := parent[b]!
    if a == b || gadj[a]!.contains b then continue
    if phy[a]! && phy[b]! then continue
    let sa := hasStk[a]!
    let sb := hasStk[b]!
    if (sa && phy[b]!) || (sb && phy[a]!) then continue
    if sa != sb then
      let other := if sa then b else a
      let tgt := if sa then a else b
      let mut tot := 0
      for m in members[other]! do
        for (y2, wt) in aff[m]! do
          if findRoot parent y2 == tgt then tot := tot + wt
      if wu[other]! > tot then continue
    let (ra, rb) := if phy[b]! then (b, a) else (a, b)
    parent := parent.set! rb ra
    let mb := members[rb]!
    members := members.set! rb #[]
    members := members.modify ra (· ++ mb)
    hasStk := hasStk.set! ra (sa || sb)
    let gb := gadj[rb]!
    gadj := gadj.set! rb {}
    for nn in gb do
      gadj := gadj.modify nn (fun s => (s.erase rb).insert ra)
    gadj := gadj.modify ra (fun s => (gb.fold (·.insert ·) s).erase ra)
    alive := alive.set! rb false
    let wb := wu[rb]!
    wu := wu.modify ra (· + wb)
  let parentF := parent
  let web := (Array.range n).map (findRoot parentF)
  let gadjF := gadj
  let membersF := members
  let wuF := wu
  let reps := (Array.range n).filter fun v => alive[v]! && !phy[v]!
  let stackonly := (Array.range n).map fun v => alive[v]! && !phy[v]! && hasStk[v]!
  let regcand := reps.filter (!stackonly[·]!)
  let mut deg := Array.replicate n 0
  for r in regcand do
    deg := deg.set! r (gadjF[r]!.fold (fun c nn => if stackonly[nn]! then c else c + 1) 0)
  let mut inWork := Array.replicate n false
  for r in regcand do
    inWork := inWork.set! r true
  let mut workCount := regcand.size
  let mut low := regcand.filter (deg[·]! < k)
  let mut inlow := Array.replicate n false
  for r in low do
    inlow := inlow.set! r true
  let mut stack : Array Nat := #[]
  while workCount > 0 do
    let mut r := n
    if low.size > 0 then
      r := low.back!
      low := low.pop
      if !inWork[r]! then continue
    else
      for c in regcand do
        if inWork[c]! then
          if r == n || (wuF[c]! + 1) * (deg[r]! + 1) < (wuF[r]! + 1) * (deg[c]! + 1) then
            r := c
    inWork := inWork.set! r false
    workCount := workCount - 1
    stack := stack.push r
    for nn in gadjF[r]! do
      if inWork[nn]! then
        deg := deg.modify nn (· - 1)
        if deg[nn]! < k && !inlow[nn]! then
          inlow := inlow.set! nn true
          low := low.push nn
  let mut spilled := stackonly
  let mut rcol : Array (Option Nat) := Array.replicate n none
  for r in stack.reverse do
    let mut used := Array.replicate k false
    for nn in gadjF[r]! do
      let c? := if phy[nn]! then some (name[nn]! / 2) else rcol[nn]!
      if let some c := c? then
        if c < k then used := used.set! c true
    if used.all id then
      spilled := spilled.set! r true
      continue
    let mut pref := Array.replicate k 0
    for m in membersF[r]! do
      for (y, w) in aff[m]! do
        let ry := web[y]!
        let c? := if phy[ry]! then some (name[ry]! / 2) else rcol[ry]!
        if let some c := c? then
          if c < k && !used[c]! then pref := pref.modify c (· + w + 1)
    let mut best := k
    for c in [0:k] do
      if !used[c]! && (best == k || pref[c]! > pref[best]!) then best := c
    rcol := rcol.set! r (some best)
  -- eviction
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < 8 do
    changed := false
    rounds := rounds + 1
    let cand := (regcand.filter (spilled[·]!)).qsort
      (fun a b => wuF[a]! > wuF[b]! || (wuF[a]! == wuF[b]! && a < b))
    for s in cand do
      if !spilled[s]! then continue
      let mut bad := Array.replicate k false
      let mut bc := Array.replicate k 0
      for nn in gadjF[s]! do
        if phy[nn]! then
          let c := name[nn]! / 2
          if c < k then bad := bad.set! c true
        else if let some c := rcol[nn]! then
          bc := bc.modify c (· + wuF[nn]!)
      let mut best := k
      for c in [0:k] do
        if !bad[c]! && (best == k || bc[c]! < bc[best]!) then best := c
      if best == k then continue
      if bc[best]! < wuF[s]! then
        for nn in gadjF[s]! do
          if !phy[nn]! && rcol[nn]! == some best then
            rcol := rcol.set! nn none
            spilled := spilled.set! nn true
        rcol := rcol.set! s (some best)
        spilled := spilled.set! s false
        changed := true
  -- home slots for all webs
  let slotFor := fun (home : Array (Option Nat)) (r : Nat) => Id.run do
    let mut used : NSet := {}
    for nn in gadjF[r]! do
      if phy[nn]! then used := used.insert (name[nn]! / 2)
      if let some h := home[nn]! then used := used.insert h
    let mut pref : Std.HashMap Nat Nat := {}
    for m in membersF[r]! do
      for (y, w) in aff[m]! do
        if let some c := home[web[y]!]! then
          if !used.contains c then pref := pref.insert c (pref.getD c 0 + w + 1)
    if pref.isEmpty then
      let mut c := k
      while used.contains c do
        c := c + 1
      return c
    else
      let (c, _) := pref.fold (fun (bc, bw) c w =>
        if w > bw || (w == bw && c < bc) then (c, w) else (bc, bw)) (0, 0)
      return c
  let byWeight := fun (l : Array Nat) =>
    l.qsort (fun a b => wuF[a]! > wuF[b]! || (wuF[a]! == wuF[b]! && a < b))
  let mut home : Array (Option Nat) := Array.replicate n none
  for r in byWeight (reps.filter (spilled[·]!)) do
    home := home.set! r (some (slotFor home r))
  for r in byWeight (reps.filter (!spilled[·]!)) do
    home := home.set! r (some (slotFor home r))
  let physwebs := (Array.range n).filter fun v => alive[v]! && phy[v]! && membersF[v]!.size > 1
  for r in physwebs do
    home := home.set! r (some (slotFor home r))
  let homeF := home
  let homeOf := fun v => (homeF[web[v]!]!).getD k
  let mut col := (Array.range n).map fun v =>
    if phy[v]! then name[v]! / 2 else
      let r := web[v]!
      if phy[r]! then name[r]! / 2 else
        match rcol[r]! with
        | some c => c
        | none => homeOf v
  -- phase 2: units and splitting
  let fsSet : NSet := inp.stackOnly.foldl (·.insert ·) {}
  let fixed := (Array.range n).map fun v => stk[v]! || fsSet.contains name[v]!
  let unitCost := fun (col : Array Nat) (u : Array Nat) (inU : NSet) (c : Nat) => Id.run do
    let mut t := 0
    if c ≥ k then
      for nn in u do
        t := t + ucost[nn]!
    for nn in u do
      for (m, w) in aff[nn]! do
        if !inU.contains m then t := t + moveCost k w c col[m]!
    return t
  let components := fun (u : Array Nat) (inU : NSet) (thr : Nat) => Id.run do
    let mut seen : NSet := {}
    let mut out : Array (Array Nat) := #[]
    for s in u do
      if seen.contains s then continue
      let mut comp := #[s]
      let mut st := #[s]
      seen := seen.insert s
      while st.size > 0 do
        let nn := st.back!
        st := st.pop
        for (m, w) in aff[nn]! do
          if w ≥ thr && inU.contains m && !seen.contains m then
            seen := seen.insert m
            comp := comp.push m
            st := st.push m
      out := out.push comp
    return out
  let push := fun (q : Queue) (cnt : Nat) (u : Array Nat) =>
    let u := u.filter (!fixed[·]!)
    if u.isEmpty then (q, cnt) else
      (q.insert (u.foldl (· + ucost[·]!) 0, cnt + 1) u, cnt + 1)
  let mut unitOf : Array (Option Nat) := Array.replicate n none
  let mut units : Std.HashMap Nat (Array Nat) := {}
  let mut nid := 0
  for r in reps do
    if let some c := rcol[r]! then
      let u := membersF[r]!
      units := units.insert nid u
      for nn in u do
        col := col.set! nn c
        unitOf := unitOf.set! nn (some nid)
      nid := nid + 1
  for r in physwebs do
    let u := membersF[r]!.filter (!phy[·]!)
    units := units.insert nid u
    for nn in u do
      col := col.set! nn (name[r]! / 2)
      unitOf := unitOf.set! nn (some nid)
    nid := nid + 1
  let mut queue : Queue := {}
  let mut cnt := 0
  for r in reps do
    if spilled[r]! then
      (queue, cnt) := push queue cnt membersF[r]!
  let mut budget := 200000
  while !queue.isEmpty && budget > 0 do
    budget := budget - 1
    let some (key, u) := queue.minEntry? | break
    queue := queue.erase key
    if u.any (unitOf[·]!.isSome) then continue
    let inU : NSet := u.foldl (·.insert ·) {}
    let cs := unitCost col u inU (homeOf u[0]!)
    let mut best : Option (Int × Nat × Array Nat) := none
    for c in [0:k] do
      let mut bl : NSet := {}
      let mut phyBl := false
      for nn in u do
        for m in adj[nn]! do
          if col[m]! == c then
            if phy[m]! then phyBl := true else bl := bl.insert m
      if phyBl then continue
      let cr := unitCost col u inU c
      if cs ≤ cr then continue
      let gain : Int := (cs : Int) - cr
      let mut ev : NSet := {}
      for b in bl do
        if let some i := unitOf[b]! then ev := ev.insert i
      let mut loss : Int := 0
      for i in ev do
        let v := units.getD i #[]
        let inV : NSet := v.foldl (·.insert ·) {}
        loss := loss + (unitCost col v inV (homeOf v[0]!) : Int) - unitCost col v inV col[v[0]!]!
      let net := gain - loss
      let better := match best with
        | none => true
        | some (b, _, _) => net > b
      if net > 0 && better then best := some (net, c, ev.toArray.qsort (· < ·))
    if let some (_, c, ev) := best then
      for i in ev do
        let v := units.getD i #[]
        units := units.erase i
        for nn in v do
          col := col.set! nn (homeOf nn)
          unitOf := unitOf.set! nn none
        (queue, cnt) := push queue cnt v
      units := units.insert nid u
      for nn in u do
        col := col.set! nn c
        unitOf := unitOf.set! nn (some nid)
      nid := nid + 1
      continue
    if u.size > 1 then
      let mut wsSet : NSet := {}
      for nn in u do
        for (m, w) in aff[nn]! do
          if inU.contains m then wsSet := wsSet.insert w
      for t in wsSet.toArray.qsort (· < ·) do
        let comps := components u inU (t + 1)
        if comps.size > 1 then
          for cpt in comps do
            (queue, cnt) := push queue cnt cpt
          break
  -- phase 3: single-name local search
  for _ in [0:2] do
    let mut ch := false
    for nn in [0:n] do
      if phy[nn]! || fixed[nn]! then continue
      let h := homeOf nn
      let mut usedR := Array.replicate k false
      let mut hUsed := false
      for m in adj[nn]! do
        let c := col[m]!
        if c < k then usedR := usedR.set! c true
        if c == h then hUsed := true
      let cost1 := fun (col : Array Nat) (c : Nat) =>
        aff[nn]!.foldl (fun t (m, w) => t + moveCost k w c col[m]!) (if c ≥ k then ucost[nn]! else 0)
      let mut best : Option (Nat × Nat) := none
      for c in [0:k] do
        if !usedR[c]! then
          let x := cost1 col c
          let better := match best with
            | none => true
            | some (_, bx) => x < bx
          if better then best := some (c, x)
      if !hUsed then
        let x := cost1 col h
        let better := match best with
          | none => true
          | some (_, bx) => x < bx
        if better then best := some (h, x)
      if let some (c, x) := best then
        if x < cost1 col col[nn]! then
          col := col.set! nn c
          ch := true
    if !ch then break
  let mut out : Array (Nat × Nat) := #[]
  for v in [0:n] do
    if !phy[v]! then out := out.push (name[v]!, col[v]!)
  return out

def inputOf (p : Nat × Nat × WordLangProgHOL (BitVec 64)) : Input :=
  let rm := preAlloc x64c.twoRegArith x64c p
  let (ws, ms) := walk (2 ^ 20) rm ([], [])
  { k := kRegs
    tree := WordAlloc.getClashTree rm []
    forced := WordAlloc.getForced x64c rm []
    stackOnly := nsList (WordAlloc.getStackOnly rm)
    occ := ws
    moves := ms }

def colouringOf (p : Nat × Nat × WordLangProgHOL (BitVec 64)) : Spt Nat :=
  (allocate (inputOf p)).foldl (fun s (v, c) => sptInsert v c s) .ln

/-- One proposed colouring per function, computed in parallel tasks. -/
def tableFor (source : String) : Option (List (Option (Spt Nat))) :=
  (wordProgs source).map fun progs =>
    let tasks := progs.map fun p => Task.spawn fun _ => colouringOf p
    tasks.map fun t => some t.get

/-- The table in the format of `x64main --colours`. -/
def showTable (t : List (Option (Spt Nat))) : String :=
  String.intercalate "\n" (t.zipIdx.map fun (c, i) =>
    match c with
    | none => s!"{i}"
    | some s => s!"{i} " ++ showL ((sptToAList s).foldr (fun (a, b) acc => a :: b :: acc) [])) ++ "\n"

end Flapjack.X64.ColourAlloc
