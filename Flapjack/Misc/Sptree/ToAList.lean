module

public import Flapjack.HolRef
public import Flapjack.Misc.Sptree.Wf

@[expose] public section

/-!
# HOL sptree `toAList` and `domain` library theorems

Ports of the HOL4 `sptreeScript.sml` facts about `toAList` membership and key
distinctness, and of the `domain` equations for `insert`, `difference` and
`fromAList`, over the exact `Spt` carrier. HOL sets are predicates:
`k INSERT s` is `fun x => x = k ∨ s x`, `DIFF` a negated conjunct and
`set (MAP FST ls)` list membership. No well-formedness premise is added.
-/

namespace Flapjack

/-- Exact HOL `MEM_toAList` (`sptreeScript.sml:920-926`). -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "MEM_toAList"]
theorem sptMemToAList {α : Type} :
    ∀ (t : Spt α) (k : Nat) (v : α), (k, v) ∈ sptToAList t ↔ sptLookup k t = some v := by
  intro tree key value
  constructor
  · intro hmem
    have hfold :
        (key, value) ∈ sptFoldi (fun k v entries => (k, v) :: entries) 0 [] tree := by
      simpa [sptToAList] using hmem
    rcases sptFoldi_mem_address tree 0 [] key value hfold with hacc |
      ⟨localKey, haddr, hlookup⟩
    · simp at hacc
    · have hkey : key = localKey := by
        simpa [sptAcc_eq, lrNext] using haddr
      subst localKey
      exact hlookup
  · intro hlookup
    have hfold := sptFoldi_lookup_mem tree 0 [] key value hlookup
    simpa [sptToAList, sptAcc_eq, lrNext] using hfold

private theorem sptAccZero (index : Nat) : sptAcc index 0 = index := by
  rw [sptAcc_eq]; simp

/-- Flapjack infrastructure for the `toAList` library facts: folding with
cons appends a duplicate-free prefix whose keys are exactly the SSA addresses
emitted at `index`. Not a separately named HOL declaration. -/
theorem sptFoldiSplit {α : Type} (tree : Spt α) :
    ∀ (index : Nat) (acc : List (Nat × α)),
      ∃ emitted, sptFoldi (fun k v entries => (k, v) :: entries) index acc tree =
          emitted ++ acc ∧ (emitted.map Prod.fst).Nodup ∧
          ∀ p ∈ emitted, ∃ k, p.1 = sptAcc index k := by
  induction tree with
  | ln => intro index acc; exact ⟨[], by simp [sptFoldi], by simp, by simp⟩
  | ls v =>
      intro index acc
      exact ⟨[(index, v)], by simp [sptFoldi], by simp,
        by intro p hp; simp at hp; subst hp; exact ⟨0, (sptAccZero index).symm⟩⟩
  | bn left right ihl ihr =>
      intro index acc
      obtain ⟨el, hl, hlnd, hlk⟩ := ihl (index + 2 * lrNext index) acc
      obtain ⟨er, hr, hrnd, hrk⟩ := ihr (index + lrNext index) (el ++ acc)
      refine ⟨er ++ el, ?_, ?_, ?_⟩
      · change sptFoldi _ (index + lrNext index)
          (sptFoldi _ (index + 2 * lrNext index) acc left) right = _
        rw [hl, hr, List.append_assoc]
      · rw [List.map_append, List.nodup_append]
        refine ⟨hrnd, hlnd, ?_⟩
        intro a ha b hb hab
        obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
        obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
        obtain ⟨ka, hka⟩ := hrk pa hpa
        obtain ⟨kb, hkb⟩ := hlk pb hpb
        rw [hka, hkb, sptAcc_childRight, sptAcc_childLeft] at hab
        have := sptAcc_injective index hab
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · obtain ⟨k, hk⟩ := hrk p h; exact ⟨2 * k + 1, by rw [hk, sptAcc_childRight]⟩
        · obtain ⟨k, hk⟩ := hlk p h; exact ⟨2 * k + 2, by rw [hk, sptAcc_childLeft]⟩
  | bs left v right ihl ihr =>
      intro index acc
      obtain ⟨el, hl, hlnd, hlk⟩ := ihl (index + 2 * lrNext index) acc
      obtain ⟨er, hr, hrnd, hrk⟩ := ihr (index + lrNext index) ((index, v) :: (el ++ acc))
      refine ⟨er ++ (index, v) :: el, ?_, ?_, ?_⟩
      · change sptFoldi _ (index + lrNext index)
          ((index, v) :: sptFoldi _ (index + 2 * lrNext index) acc left) right = _
        rw [hl, hr]; simp
      · have hroot : ∀ p ∈ el, p.1 ≠ index := by
          intro p hp heq
          obtain ⟨k, hk⟩ := hlk p hp
          rw [hk, sptAcc_childLeft] at heq
          have := sptAcc_injective index (heq.trans (sptAccZero index).symm)
          omega
        rw [List.map_append, List.nodup_append]
        refine ⟨hrnd, ?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hlnd⟩
          intro hm
          obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
          exact hroot p hp hpe
        · intro a ha b hb hab
          obtain ⟨pa, hpa, rfl⟩ := List.mem_map.mp ha
          obtain ⟨ka, hka⟩ := hrk pa hpa
          rw [hka, sptAcc_childRight] at hab
          simp only [List.map_cons, List.mem_cons] at hb
          rcases hb with hb | hb
          · rw [hb] at hab
            have := sptAcc_injective index (hab.trans (sptAccZero index).symm)
            omega
          · obtain ⟨pb, hpb, rfl⟩ := List.mem_map.mp hb
            obtain ⟨kb, hkb⟩ := hlk pb hpb
            rw [hkb, sptAcc_childLeft] at hab
            have := sptAcc_injective index hab
            omega
      · intro p hp
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with h | h | h
        · obtain ⟨k, hk⟩ := hrk p h; exact ⟨2 * k + 1, by rw [hk, sptAcc_childRight]⟩
        · subst h; exact ⟨0, (sptAccZero index).symm⟩
        · obtain ⟨k, hk⟩ := hlk p h; exact ⟨2 * k + 2, by rw [hk, sptAcc_childLeft]⟩

/-- Exact HOL `ALL_DISTINCT_MAP_FST_toAList` (`sptreeScript.sml:1027-1076`);
HOL `ALL_DISTINCT` is `List.Nodup`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "ALL_DISTINCT_MAP_FST_toAList"]
theorem sptAllDistinctMapFstToAList {α : Type} :
    ∀ (t : Spt α), ((sptToAList t).map Prod.fst).Nodup := by
  intro tree
  obtain ⟨e, he, hnd, -⟩ := sptFoldiSplit tree 0 []
  simpa [sptToAList, he] using hnd

/-- Exact HOL `domain_insert` (`sptreeScript.sml:658-663`). -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_insert"]
theorem sptDomainInsert {α : Type} (k : Nat) (v : α) (t : Spt α) :
    sptDomain (sptInsert k v t) = fun x => x = k ∨ sptDomain t x := by
  funext x
  exact propext (sptMem_sptInsert x k v t)

/-- Exact HOL `domain_difference` (`sptreeScript.sml:665-670`). -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_difference"]
theorem sptDomainDifference {α β : Type} :
    ∀ (t1 : Spt α) (t2 : Spt β),
      sptDomain (sptDifference t1 t2) = fun x => sptDomain t1 x ∧ ¬ sptDomain t2 x := by
  intro t1 t2
  funext x
  unfold sptDomain
  rw [sptLookupDifference]
  cases h1 : sptLookup x t1 <;> cases h2 : sptLookup x t2 <;> simp

/-- Exact HOL `domain_fromAList` (`sptreeScript.sml:1491-1499`). -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "domain_fromAList"]
theorem sptDomainFromAList {α : Type} :
    ∀ (ls : List (Nat × α)), sptDomain (sptFromAList ls) = fun x => x ∈ ls.map Prod.fst := by
  intro ls
  induction ls with
  | nil => funext x; simp [sptFromAList, sptDomain]
  | cons entry entries ih =>
      obtain ⟨k, v⟩ := entry
      rw [sptFromAList, sptDomainInsert, ih]
      funext x
      simp

/-- The keys in the association list are exactly the tree domain. -/
@[hol "cakeml/misc/miscScript.sml" "toAList_domain"]
theorem sptMemMapFstToAList {α : Type} (t : Spt α) :
    ∀ k, k ∈ (sptToAList t).map Prod.fst ↔ sptDomain t k := by
  intro k
  simp only [List.mem_map, sptDomain]
  constructor
  · rintro ⟨⟨a, v⟩, hm, rfl⟩
    simp [(sptMemToAList t a v).mp hm]
  · intro h
    cases hl : sptLookup k t with
    | none => simp [hl] at h
    | some v => exact ⟨(k, v), (sptMemToAList t k v).mpr hl, rfl⟩

/-- Original `empty_sub`: an empty difference plus `subspt b a` forces the two
domains to agree.  HOL's `isEmpty (difference a b)` is the overload
`difference a b = LN`, and `subspt` is `sptSubspt`. -/
@[hol "cakeml/misc/miscScript.sml" "empty_sub"]
theorem sptEmptyDifference {α : Type} (a b : Spt α)
    (h : sptDifference a b = .ln ∧ sptSubspt b a) :
    sptDomain a = sptDomain b := by
  obtain ⟨hdiff, hsub⟩ := h
  funext k
  show sptMem k a = sptMem k b
  apply propext
  have hlk : (if sptLookup k b = none then sptLookup k a else none) = none := by
    rw [← sptLookupDifference a b k]
    rw [hdiff]
    rfl
  constructor
  · intro ha
    cases hb : sptLookup k b with
    | none =>
        rw [hb] at hlk
        simp at hlk
        unfold sptMem sptDomain at ha
        rw [hlk] at ha
        simp at ha
    | some v =>
        unfold sptMem sptDomain
        rw [hb]
        rfl
  · intro hb
    exact (hsub k hb).1

/-! ## Navigation: `spt_left`, `spt_right` and `spt_center` -/

/-- Original `spt_left_def`: the left subtree of a node, `LN` at a leaf. HOL's
`isEmpty t` is the overload for `t = LN`, so the first two clauses read
`sptLeft .ln = .ln` and `sptLeft (.ls _) = .ln`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spt_left_def"]
def sptLeft {α : Type} : Spt α → Spt α
  | .ln => .ln
  | .ls _ => .ln
  | .bn left _ => left
  | .bs left _ _ => left

@[simp] theorem sptLeft_ln {α : Type} : sptLeft (.ln : Spt α) = .ln := rfl

@[simp] theorem sptLeft_ls {α : Type} (value : α) : sptLeft (.ls value) = .ln := rfl

@[simp] theorem sptLeft_bn {α : Type} (left right : Spt α) :
    sptLeft (.bn left right) = left := rfl

@[simp] theorem sptLeft_bs {α : Type} (left : Spt α) (value : α) (right : Spt α) :
    sptLeft (.bs left value right) = left := rfl

/-- Original `spt_right_def`: the right subtree of a node, `LN` at a leaf
(`isEmpty t` is HOL's overload for `t = LN`). -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spt_right_def"]
def sptRight {α : Type} : Spt α → Spt α
  | .ln => .ln
  | .ls _ => .ln
  | .bn _ right => right
  | .bs _ _ right => right

@[simp] theorem sptRight_ln {α : Type} : sptRight (.ln : Spt α) = .ln := rfl

@[simp] theorem sptRight_ls {α : Type} (value : α) : sptRight (.ls value) = .ln := rfl

@[simp] theorem sptRight_bn {α : Type} (left right : Spt α) :
    sptRight (.bn left right) = right := rfl

@[simp] theorem sptRight_bs {α : Type} (left : Spt α) (value : α) (right : Spt α) :
    sptRight (.bs left value right) = right := rfl

/-- Original `spt_center_def`: the stored value of a leaf or a `BS` node, and
`NONE` at `LN` and `BN`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spt_center_def"]
def sptCenter {α : Type} : Spt α → Option α
  | .ls value => some value
  | .bs _ value _ => some value
  | _ => none

@[simp] theorem sptCenter_ln {α : Type} : sptCenter (.ln : Spt α) = none := rfl

@[simp] theorem sptCenter_ls {α : Type} (value : α) : sptCenter (.ls value) = some value := rfl

@[simp] theorem sptCenter_bn {α : Type} (left right : Spt α) :
    sptCenter (.bn left right) = none := rfl

@[simp] theorem sptCenter_bs {α : Type} (left : Spt α) (value : α) (right : Spt α) :
    sptCenter (.bs left value right) = some value := rfl

/-- Original `lookup_0_spt_center`: looking up the root address is exactly the
centre value. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_0_spt_center"]
theorem sptLookup_zero_eq_sptCenter {α : Type} (tree : Spt α) :
    sptLookup 0 tree = sptCenter tree := by
  cases tree
  all_goals rfl

/-- Original `lookup_spt_right`: the right subtree stores the odd child address
`2 * i + 1`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_spt_right"]
theorem sptLookup_sptRight {α : Type} (i : Nat) (tree : Spt α) :
    sptLookup i (sptRight tree) = sptLookup (i * 2 + 1) tree := by
  have hne : i * 2 + 1 ≠ 0 := by omega
  cases tree with
  | ln => rfl
  | ls value => simp only [sptRight, sptLookup, hne, if_false]
  | bn left right =>
      have hmod : (i * 2 + 1) % 2 = 1 := by omega
      simp [sptRight, sptLookup, hmod]
  | bs left value right =>
      have hmod : (i * 2 + 1) % 2 = 1 := by omega
      simp [sptRight, sptLookup, hmod]

/-- Original `lookup_spt_left`: the left subtree stores the even child address
`2 * i + 2`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "lookup_spt_left"]
theorem sptLookup_sptLeft {α : Type} (i : Nat) (tree : Spt α) :
    sptLookup i (sptLeft tree) = sptLookup (i * 2 + 2) tree := by
  have hne : i * 2 + 2 ≠ 0 := by omega
  cases tree with
  | ln => rfl
  | ls value => simp only [sptLeft, sptLookup, hne, if_false]
  | bn left right =>
      have hmod : (i * 2 + 2) % 2 = 0 := by omega
      have hdiv : (i * 2 + 1) / 2 = i := by omega
      simp [sptLeft, sptLookup, hmod, hdiv]
  | bs left value right =>
      have hmod : (i * 2 + 2) % 2 = 0 := by omega
      have hdiv : (i * 2 + 1) / 2 = i := by omega
      simp [sptLeft, sptLookup, hmod, hdiv]

/-! ## `spts_to_alist`: the sorted association-list enumeration -/

/-- Original `spts_to_alist_add_pause_def`: shift the pending subtree keys by
`j`, adding an `LN` pause when the pending list is empty. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spts_to_alist_add_pause_def"]
def sptsToAListAddPause {α : Type} (j : Nat) (q : List (Nat × Spt α)) :
    List (Nat × Spt α) :=
  match q with
  | [] => [(j, .ln)]
  | (i, spt) :: rest => (i + j, spt) :: rest

/-- Original `SUM_add_pause` (a `[local]` theorem): the pending key sum grows
by `j`. HOL's `SUM` over a `num list` is Lean's `List.sum` and `FST` is
`Prod.fst`; the keys do not affect the pending subtree sizes. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "SUM_add_pause"]
theorem sptsToAListAddPause_sum {α : Type} (j : Nat) (q : List (Nat × Spt α)) :
    ((sptsToAListAddPause j q).map Prod.fst).sum = j + (q.map Prod.fst).sum := by
  cases q with
  | nil => simp [sptsToAListAddPause]
  | cons head tail =>
    obtain ⟨i, spt⟩ := head
    simp [sptsToAListAddPause, Nat.add_assoc, Nat.add_comm]

/-- Original `spts_to_alist_aux_def`: one pass over the pending subtrees,
accumulating the centre entries and the left/right children with their key
offsets. HOL's `isEmpty spt` is `sptIsEmpty spt` (the `spt = LN` overload),
the `case spt_center spt of` is a `match` on the tagged `sptCenter`, and the
boolean `repeat` flag is `repeatFlag`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spts_to_alist_aux_def"]
def sptsToAListAux {α : Type} (i : Nat) (xs : List (Nat × Spt α))
    (accCent : List (Nat × α)) (accRight accLeft : List (Nat × Spt α))
    (repeatFlag : Bool) : Nat × List (Nat × Spt α) × List (Nat × α) × Bool :=
  match xs with
  | [] => (i, accRight.reverse ++ accLeft.reverse, accCent, repeatFlag)
  | (j, spt) :: ys =>
    if sptIsEmpty spt then
      sptsToAListAux (i + j) ys accCent (sptsToAListAddPause j accRight)
        (sptsToAListAddPause j accLeft) repeatFlag
    else
      sptsToAListAux (i + j) ys
        ((match sptCenter spt with
          | none => []
          | some c => [(i, c)]) ++ accCent)
        ((j, sptRight spt) :: accRight) ((j, sptLeft spt) :: accLeft) true

/-- Lean-only rendering of HOL's datatype size `spt_size (K 0)` (the value
size fixed at 0): 0 at `LN`, 1 at `LS`, and one plus the subtree sizes at
`BN`/`BS`. Used by the `spts_to_alist` termination measure. -/
def sptHOLSize {α : Type} : Spt α → Nat
  | .ln => 0
  | .ls _ => 1
  | .bn left right => 1 + sptHOLSize left + sptHOLSize right
  | .bs left _ right => 1 + sptHOLSize left + sptHOLSize right

@[simp] theorem sptHOLSize_ln {α : Type} : sptHOLSize (.ln : Spt α) = 0 := rfl

@[simp] theorem sptHOLSize_ls {α : Type} (value : α) : sptHOLSize (.ls value) = 1 := rfl

@[simp] theorem sptHOLSize_bn {α : Type} (left right : Spt α) :
    sptHOLSize (.bn left right) = 1 + sptHOLSize left + sptHOLSize right := rfl

@[simp] theorem sptHOLSize_bs {α : Type} (left : Spt α) (value : α) (right : Spt α) :
    sptHOLSize (.bs left value right) = 1 + sptHOLSize left + sptHOLSize right := rfl

/-- The pending-subtree size sum `let sz = SUM o MAP (spt_size (K 0) o SND)`
of HOL's `spts_to_alist_aux_size`. -/
def pendingSize {α : Type} (q : List (Nat × Spt α)) : Nat :=
  (q.map (fun p => sptHOLSize p.2)).sum

private theorem pendingSize_append {α : Type} (a b : List (Nat × Spt α)) :
    pendingSize (a ++ b) = pendingSize a + pendingSize b := by
  simp [pendingSize, List.map_append, List.sum_append]

private theorem pendingSize_reverse {α : Type} (q : List (Nat × Spt α)) :
    pendingSize q.reverse = pendingSize q := by
  simp [pendingSize, List.map_reverse, List.sum_reverse]

private theorem pendingSize_addPause {α : Type} (j : Nat) (q : List (Nat × Spt α)) :
    pendingSize (sptsToAListAddPause j q) = pendingSize q := by
  cases q with
  | nil => simp [sptsToAListAddPause, pendingSize]
  | cons head tail =>
    obtain ⟨i, spt⟩ := head
    simp [sptsToAListAddPause, pendingSize]

private theorem pendingSize_cons {α : Type} (k : Nat) (spt : Spt α)
    (q : List (Nat × Spt α)) :
    pendingSize ((k, spt) :: q) = sptHOLSize spt + pendingSize q := by
  simp [pendingSize]

/-- A pending `LN` contributes nothing to the pending size. -/
private theorem pendingSize_ln_cons {α : Type} (j : Nat) (q : List (Nat × Spt α)) :
    pendingSize ((j, .ln) :: q) = pendingSize q := by
  rw [pendingSize_cons, sptHOLSize_ln, Nat.zero_add]

private theorem sptIsEmpty_eq_true {α : Type} {spt : Spt α}
    (h : sptIsEmpty spt = true) : spt = .ln := by
  cases spt
  all_goals simp [sptIsEmpty] at h ⊢

private theorem sptHOLSize_children {α : Type} (spt : Spt α)
    (h : sptIsEmpty spt = false) :
    sptHOLSize (sptLeft spt) + sptHOLSize (sptRight spt) + 1 = sptHOLSize spt := by
  cases spt with
  | ln => simp [sptIsEmpty] at h
  | ls value => simp [sptHOLSize, sptLeft, sptRight]
  | bn left right =>
      simp [sptHOLSize, sptLeft, sptRight, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | bs left value right =>
      simp [sptHOLSize, sptLeft, sptRight, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Expanding a pending list with the two children of a non-empty subtree does
not grow the pending size. -/
private theorem pendingSize_step_le {α : Type} (j : Nat) (spt : Spt α)
    (h : sptIsEmpty spt = false) (tail accRight accLeft : List (Nat × Spt α)) :
    pendingSize (tail ++ ((j, sptRight spt) :: accRight) ++ ((j, sptLeft spt) :: accLeft)) ≤
      pendingSize ((j, spt) :: (tail ++ accRight ++ accLeft)) := by
  have hchildren := sptHOLSize_children spt h
  simp only [pendingSize, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- Expanding a pending list with the two children of a non-empty subtree
strictly shrinks the pending size. -/
private theorem pendingSize_step_lt {α : Type} (j : Nat) (spt : Spt α)
    (h : sptIsEmpty spt = false) (tail accRight accLeft : List (Nat × Spt α)) :
    pendingSize (tail ++ ((j, sptRight spt) :: accRight) ++ ((j, sptLeft spt) :: accLeft)) <
      pendingSize ((j, spt) :: (tail ++ accRight ++ accLeft)) := by
  have hchildren := sptHOLSize_children spt h
  simp only [pendingSize, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- Original `spts_to_alist_aux_size`: one pass never grows the pending
subtree size, and a pass that added a pending subtree strictly shrinks it
unless the walk was already repeating. HOL proves it by the
`spts_to_alist_aux` induction with `MAP_REVERSE`/`SUM_APPEND`/`SUM_REVERSE`
and `spt_size_def` case splits in about 26 lines; the Lean proof uses the same
induction with the private pending-size lemmas. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spts_to_alist_aux_size"]
theorem sptsToAListAux_size {α : Type} (i : Nat) (xs : List (Nat × Spt α))
    (accCent : List (Nat × α)) (accRight accLeft : List (Nat × Spt α))
    (repeatFlag : Bool) (j : Nat) (ys : List (Nat × Spt α)) (acc2 : List (Nat × α))
    (repeat2 : Bool)
    (h : sptsToAListAux i xs accCent accRight accLeft repeatFlag = (j, ys, acc2, repeat2)) :
    pendingSize ys ≤ pendingSize (xs ++ accRight ++ accLeft) ∧
      (repeat2 = true → repeatFlag = false →
        pendingSize ys < pendingSize (xs ++ accRight ++ accLeft)) := by
  induction xs generalizing i accCent accRight accLeft repeatFlag j ys acc2 repeat2 with
  | nil =>
    simp only [sptsToAListAux, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    constructor
    · rw [List.nil_append, pendingSize_append, pendingSize_append, pendingSize_reverse,
        pendingSize_reverse]
      omega
    · intro h2 h3
      rw [h2] at h3
      simp at h3
  | cons head tail ih =>
    obtain ⟨j0, spt⟩ := head
    simp only [sptsToAListAux] at h
    cases hs : sptIsEmpty spt
    case false =>
      simp only [hs, Bool.false_eq_true, if_false] at h
      have h' := ih (i + j0) ((match sptCenter spt with
            | none => []
            | some c => [(i, c)]) ++ accCent)
        ((j0, sptRight spt) :: accRight) ((j0, sptLeft spt) :: accLeft) true
        j ys acc2 repeat2 h
      obtain ⟨hle, _⟩ := h'
      constructor
      · calc pendingSize ys
            ≤ pendingSize (tail ++ ((j0, sptRight spt) :: accRight)
                ++ ((j0, sptLeft spt) :: accLeft)) := hle
          _ ≤ pendingSize ((j0, spt) :: (tail ++ accRight ++ accLeft)) :=
              pendingSize_step_le j0 spt hs tail accRight accLeft
      · intro _ _
        calc pendingSize ys
            ≤ pendingSize (tail ++ ((j0, sptRight spt) :: accRight)
                ++ ((j0, sptLeft spt) :: accLeft)) := hle
          _ < pendingSize ((j0, spt) :: (tail ++ accRight ++ accLeft)) :=
              pendingSize_step_lt j0 spt hs tail accRight accLeft
    case true =>
      simp only [hs, if_true] at h
      have h' := ih (i + j0) accCent (sptsToAListAddPause j0 accRight)
        (sptsToAListAddPause j0 accLeft) repeatFlag j ys acc2 repeat2 h
      obtain ⟨hle, hlt⟩ := h'
      have hspt : spt = .ln := sptIsEmpty_eq_true hs
      subst hspt
      constructor
      · calc pendingSize ys
            ≤ pendingSize (tail ++ sptsToAListAddPause j0 accRight
                ++ sptsToAListAddPause j0 accLeft) := hle
          _ = pendingSize (tail ++ accRight ++ accLeft) := by
              simp only [pendingSize_append, pendingSize_addPause]
          _ = pendingSize ((j0, .ln) :: (tail ++ accRight ++ accLeft)) := by
              rw [pendingSize_ln_cons]
      · intro h2 h3
        have hstrict := hlt h2 h3
        calc pendingSize ys
            < pendingSize (tail ++ sptsToAListAddPause j0 accRight
                ++ sptsToAListAddPause j0 accLeft) := hstrict
          _ = pendingSize (tail ++ accRight ++ accLeft) := by
              simp only [pendingSize_append, pendingSize_addPause]
          _ = pendingSize ((j0, .ln) :: (tail ++ accRight ++ accLeft)) := by
              rw [pendingSize_ln_cons]

/-- Original `spts_to_alist_def`: repeat `spts_to_alist_aux` while it added a
pending subtree, then reverse the centre accumulator. HOL's termination
measure `SUM (MAP (spt_size (K 0) o SND) xs)` is `pendingSize xs`, and its
`WF_REL_TAC` decreasing proof is `spts_to_alist_aux_size`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spts_to_alist_def"]
def sptsToAList {α : Type} (i : Nat) (xs : List (Nat × Spt α))
    (accCent : List (Nat × α)) : List (Nat × α) :=
  match _h : sptsToAListAux i xs accCent [] [] false with
  | (i', xs', accCent', repeatFlag') =>
      if repeatFlag' then sptsToAList i' xs' accCent' else accCent'.reverse
termination_by pendingSize xs
decreasing_by
  have hsz := sptsToAListAux_size i xs accCent [] [] false i' xs' accCent' repeatFlag' _h
  have hstrict := hsz.2 (by assumption) rfl
  simpa using hstrict

/-- Original `toSortedAList_def`: enumerate a tree as a key-sorted association
list by the `spts_to_alist` walk starting from address 1. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "toSortedAList_def"]
def sptToSortedAList {α : Type} (spt : Spt α) : List (Nat × α) :=
  sptsToAList 0 [(1, spt)] []

/-! ## `gather_inclist_offsets`: pending-list offsets -/

/-- Original `gather_inclist_offsets_def`: prefix every pending entry's offset
with the accumulated one, resetting the head to `0`. HOL's `(+) inc ## I` is
`fun p => (inc + p.1, p.2)`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "gather_inclist_offsets_def"]
def gatherInclistOffsets {α : Type} : List (Nat × α) → List (Nat × α)
  | [] => []
  | (inc, x) :: xs =>
      (0, x) :: (gatherInclistOffsets xs).map (fun p => (inc + p.1, p.2))

/-- Original `gather_inclist_offsets_append`: gathering a concatenation adds the
first list's key sum to every offset of the second. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "gather_inclist_offsets_append"]
theorem gatherInclistOffsets_append {α : Type} (xs ys : List (Nat × α)) :
    gatherInclistOffsets (xs ++ ys) =
      gatherInclistOffsets xs ++
        (gatherInclistOffsets ys).map
          (fun p => ((xs.map Prod.fst).sum + p.1, p.2)) := by
  induction xs with
  | nil => simp [gatherInclistOffsets]
  | cons head tail ih =>
    obtain ⟨inc, x⟩ := head
    simp [gatherInclistOffsets, ih, List.map_append, List.map_map, Function.comp_def,
      Nat.add_assoc]

/-- Original `MAP_SND_gather_inclist_offsets`: gathering offsets leaves the
payload order unchanged. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "MAP_SND_gather_inclist_offsets"]
theorem gatherInclistOffsets_map_snd {α : Type} (xs : List (Nat × α)) :
    (gatherInclistOffsets xs).map Prod.snd = xs.map Prod.snd := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨inc, x⟩ := head
    simp [gatherInclistOffsets, ih, List.map_map, Function.comp_def]

end Flapjack
