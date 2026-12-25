module

public import Flapjack.Misc.Sptree.ToAList
public import Flapjack.FiniteMap.AlistExact.Lookup
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# HOL sptree `spts_to_alist` membership characterization

Ports of `spts_to_alist_aux_MEM` (`hol4/src/finite_maps/sptreeScript.sml:2532`)
and its `[local]` prerequisites `gather_inclist_offsets_MAP_I` and `bit_cases`:
membership in the `spts_to_alist_aux` centre accumulator corresponds exactly to
a lookup in the original tree, with the pending-offset arithmetic made
explicit. The pending children are reached through the reviewed `inclistStable`
rendering of HOL's `[local]` `inclist_stable` overload.
-/

namespace Flapjack

/-- Original `gather_inclist_offsets_MAP_I` (`sptreeScript.sml:2527`, a
`[local]` theorem): mapping the payload of every pending entry commutes with
gathering its offsets. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "gather_inclist_offsets_MAP_I"]
theorem gatherInclistOffsets_map {α β : Type} (f : α → β) (xs : List (Nat × α)) :
    gatherInclistOffsets (xs.map (fun p => (p.1, f p.2))) =
      (gatherInclistOffsets xs).map (fun p => (p.1, f p.2)) := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨inc, x⟩ := head
    simp [gatherInclistOffsets, ih, List.map_map, Function.comp_def]

/-- A tree whose lookup returns a value is non-empty. Lean-only helper for the
membership characterization. -/
theorem sptIsEmpty_of_lookup {α : Type} (i : Nat) (spt : Spt α) (v : α)
    (h : sptLookup i spt = some v) : sptIsEmpty spt = false := by
  cases spt with
  | ln => simp [sptLookup] at h
  | ls _ => rfl
  | bn _ _ => rfl
  | bs _ _ _ => rfl

/-- A non-empty right child implies a non-empty parent. Lean-only helper. -/
theorem sptIsEmpty_sptRight {α : Type} (x : Spt α) (h : sptIsEmpty (sptRight x) = false) :
    sptIsEmpty x = false := by
  cases x with
  | ln => simp [sptRight, sptIsEmpty] at h
  | ls _ => rfl
  | bn _ _ => rfl
  | bs _ _ _ => rfl

/-- A non-empty left child implies a non-empty parent. Lean-only helper. -/
theorem sptIsEmpty_sptLeft {α : Type} (x : Spt α) (h : sptIsEmpty (sptLeft x) = false) :
    sptIsEmpty x = false := by
  cases x with
  | ln => simp [sptLeft, sptIsEmpty] at h
  | ls _ => rfl
  | bn _ _ => rfl
  | bs _ _ _ => rfl

/-- Members of `inclistStable` over a list whose payload is mapped by `f` are
exactly the non-empty images of the stable entries of the original list.
Lean-only helper for the membership characterization. -/
theorem inclistStable_map_child {α : Type} (xs : List (Nat × Spt α))
    (f : Spt α → Spt α)
    (hf : ∀ x : Spt α, sptIsEmpty (f x) = false → sptIsEmpty x = false) :
    ∀ (j : Nat) (spt : Spt α),
      ((j, spt) ∈ inclistStable (xs.map (fun p => (p.1, f p.2))) ↔
        sptIsEmpty spt = false ∧ ∃ p, p ∈ inclistStable xs ∧ p.1 = j ∧ f p.2 = spt) := by
  intro j spt
  unfold inclistStable
  rw [gatherInclistOffsets_map]
  rw [List.filter_map]
  simp only [Function.comp_def]
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, hag⟩
    rw [List.mem_filter] at ha
    have hane : sptIsEmpty (f a.2) = false := by simpa using ha.2
    simp only [Prod.mk.injEq] at hag
    obtain ⟨ha1, ha2⟩ := hag
    refine ⟨?_, a, ?_, ha1, ha2⟩
    · rw [← ha2]
      exact hane
    · rw [List.mem_filter]
      refine ⟨ha.1, ?_⟩
      rw [hf a.2 hane]
      rfl
  · rintro ⟨hne, p, hp, hp1, hp2⟩
    rw [List.mem_filter] at hp
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨hp.1, ?_⟩
      rw [hp2, hne]
      rfl
    · simp only [Prod.mk.injEq]
      exact ⟨hp1, hp2⟩

/-- Original `bit_cases` (`sptreeScript.sml:599`, a `[local]` theorem): every
number is zero, odd, or even and non-zero, written with HOL's `2 * m + 1` and
`2 * m + 2` shapes. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "bit_cases"]
theorem nat_bit_cases (n : Nat) :
    n = 0 ∨ (∃ m, n = 2 * m + 1) ∨ ∃ m, n = 2 * m + 2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr (Or.inl ⟨0, by omega⟩)
    · exact Or.inr (Or.inr ⟨m, by omega⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by omega⟩)

/-- `bit_cases` with the multiplication written as `m * 2`, matching the
`sptLookup_sptRight`/`sptLookup_sptLeft` index shapes. Lean-only helper. -/
private theorem nat_bit_cases' (n : Nat) :
    n = 0 ∨ (∃ m, n = m * 2 + 1) ∨ ∃ m, n = m * 2 + 2 := by
  rcases nat_bit_cases n with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨m, by omega⟩)
  · exact Or.inr (Or.inr ⟨m, by omega⟩)

/-- Membership in the stable form of the concatenated right/left child lists,
expressed through stable entries of the parent list. Lean-only helper. -/
theorem mem_inclistStable_children {α : Type} (xs : List (Nat × Spt α)) (j1 : Nat)
    (spt : Spt α) :
    ((j1, spt) ∈ inclistStable (xs.map (fun p => (p.1, sptRight p.2)) ++
        xs.map (fun p => (p.1, sptLeft p.2))) ↔
      sptIsEmpty spt = false ∧
        ((∃ p, p ∈ inclistStable xs ∧ p.1 = j1 ∧ sptRight p.2 = spt) ∨
         ∃ p, p ∈ inclistStable xs ∧ (xs.map Prod.fst).sum + p.1 = j1 ∧
           sptLeft p.2 = spt)) := by
  rw [inclistStable_append]
  rw [List.mem_append]
  have hR := inclistStable_map_child xs sptRight (fun x h => sptIsEmpty_sptRight x h)
  have hL := inclistStable_map_child xs sptLeft (fun x h => sptIsEmpty_sptLeft x h)
  have hS : ((xs.map (fun p => (p.1, sptRight p.2))).map Prod.fst).sum =
      (xs.map Prod.fst).sum := by
    rw [List.map_map]
    rfl
  constructor
  · rintro (h | h)
    · rw [hR] at h
      exact ⟨h.1, Or.inl h.2⟩
    · rw [List.mem_map] at h
      obtain ⟨q, hq, hq2⟩ := h
      rw [hL] at hq
      obtain ⟨hqne, p, hpx, hp1, hp2⟩ := hq
      simp only [Prod.mk.injEq] at hq2
      obtain ⟨hq1, hq2'⟩ := hq2
      refine ⟨?_, Or.inr ⟨p, hpx, ?_, ?_⟩⟩
      · rw [← hq2']
        exact hqne
      · rw [← hq1, ← hp1, ← hS]
      · rw [hp2, hq2']
  · rintro ⟨hne, h | h⟩
    · left
      rw [hR]
      exact ⟨hne, h⟩
    · right
      obtain ⟨p, hp, hp1, hp2⟩ := h
      rw [List.mem_map]
      refine ⟨(p.1, sptLeft p.2), ?_, ?_⟩
      · rw [hL]
        refine ⟨?_, p, hp, rfl, rfl⟩
        rw [hp2]
        exact hne
      · simp only [Prod.mk.injEq]
        refine ⟨?_, hp2⟩
        rw [← hp1, ← hS]

/-- Odd-index arithmetic of the right-child step. Lean-only helper. -/
private theorem index_right {i S j1 j2 k : Nat} (hk : k = i + S + j1 + j2 * (2 * S)) :
    k = i + j1 + (j2 * 2 + 1) * S := by
  rw [hk]
  have e1 : j2 * (2 * S) = j2 * 2 * S := by rw [Nat.mul_assoc]
  have e2 : (j2 * 2 + 1) * S = j2 * 2 * S + S := by rw [Nat.add_mul, Nat.one_mul]
  rw [e1, e2]
  omega

/-- Even-index arithmetic of the left-child step. Lean-only helper. -/
private theorem index_left {i S j1 j2 k : Nat} (hk : k = i + S + (S + j1) + j2 * (2 * S)) :
    k = i + j1 + (j2 * 2 + 2) * S := by
  rw [hk]
  have e1 : j2 * (2 * S) = j2 * 2 * S := by rw [Nat.mul_assoc]
  have e2 : (j2 * 2 + 2) * S = j2 * 2 * S + 2 * S := by rw [Nat.add_mul]
  rw [e1, e2]
  omega

/-- Inverse odd-index arithmetic of the right-child step. Lean-only helper. -/
private theorem index_right' {i S j1 m k : Nat} (hk : k = i + j1 + (m * 2 + 1) * S) :
    k = i + S + j1 + m * (2 * S) := by
  rw [hk]
  have e1 : (m * 2 + 1) * S = m * 2 * S + S := by rw [Nat.add_mul, Nat.one_mul]
  have e2 : m * (2 * S) = m * 2 * S := by rw [Nat.mul_assoc]
  rw [e1, e2]
  omega

/-- Inverse even-index arithmetic of the left-child step. Lean-only helper. -/
private theorem index_left' {i S j1 m k : Nat} (hk : k = i + j1 + (m * 2 + 2) * S) :
    k = i + S + (S + j1) + m * (2 * S) := by
  rw [hk]
  have e1 : (m * 2 + 2) * S = m * 2 * S + 2 * S := by rw [Nat.add_mul]
  have e2 : m * (2 * S) = m * 2 * S := by rw [Nat.mul_assoc]
  rw [e1, e2]
  omega

/-- The pending-child existentials of `spts_to_alist_aux_MEM` correspond to the
parent-tree existentials with a non-zero subtree index. Lean-only helper. -/
private theorem sptsToAListAux_mem_ys {α : Type} (i j : Nat) (xs ys : List (Nat × Spt α))
    (hj : j = i + (xs.map Prod.fst).sum)
    (hsum : (ys.map Prod.fst).sum = 2 * (xs.map Prod.fst).sum)
    (hst : inclistStable ys = inclistStable (xs.map (fun p => (p.1, sptRight p.2)) ++
        xs.map (fun p => (p.1, sptLeft p.2)))) :
    ∀ k v,
      (∃ (j1 : Nat) (j2 : Nat) (spt : Spt α), (j1, spt) ∈ inclistStable ys ∧
        k = j + j1 + j2 * (ys.map Prod.fst).sum ∧ sptLookup j2 spt = some v) ↔
      ∃ (j1 : Nat) (j2 : Nat) (spt : Spt α), (j1, spt) ∈ inclistStable xs ∧
        k = i + j1 + j2 * (xs.map Prod.fst).sum ∧ sptLookup j2 spt = some v ∧ j2 ≠ 0 := by
  intro k v
  constructor
  · rintro ⟨j1, j2, spt, hp, hk, hl⟩
    rw [hst, mem_inclistStable_children] at hp
    obtain ⟨hne, hcase⟩ := hp
    rcases hcase with ⟨p, hpx, hp1, hp2⟩ | ⟨p, hpx, hp1, hp2⟩
    · refine ⟨p.1, j2 * 2 + 1, p.2, hpx, ?_, ?_, by omega⟩
      · exact index_right (by rw [hk, hj, hsum, hp1])
      · rw [← sptLookup_sptRight, hp2]
        exact hl
    · refine ⟨p.1, j2 * 2 + 2, p.2, hpx, ?_, ?_, by omega⟩
      · exact index_left (by rw [hk, hj, hsum, hp1])
      · rw [← sptLookup_sptLeft, hp2]
        exact hl
  · rintro ⟨j1, j2, spt, hp, hk, hl, hj2⟩
    rcases nat_bit_cases' j2 with rfl | ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact absurd rfl hj2
    · refine ⟨j1, m, sptRight spt, ?_, ?_, ?_⟩
      · rw [hst, mem_inclistStable_children]
        refine ⟨sptIsEmpty_of_lookup m (sptRight spt) v ?_,
          Or.inl ⟨(j1, spt), hp, rfl, rfl⟩⟩
        rw [sptLookup_sptRight]
        exact hl
      · rw [hj, hsum]
        exact index_right' hk
      · rw [sptLookup_sptRight]
        exact hl
    · refine ⟨(xs.map Prod.fst).sum + j1, m, sptLeft spt, ?_, ?_, ?_⟩
      · rw [hst, mem_inclistStable_children]
        refine ⟨sptIsEmpty_of_lookup m (sptLeft spt) v ?_,
          Or.inr ⟨(j1, spt), hp, rfl, rfl⟩⟩
        rw [sptLookup_sptLeft]
        exact hl
      · rw [hj, hsum]
        exact index_left' hk
      · rw [sptLookup_sptLeft]
        exact hl

/-- Original `spts_to_alist_aux_MEM` (`sptreeScript.sml:2532`, a `[local]`
theorem): a `(key, value)` pair is in the centre accumulator of the walk exactly
when it is already in the input accumulator or is a lookup at the offset index
`j2` of a stable pending subtree. HOL proves it by rewriting with the invariant,
`MEM_FLAT`/`MEM_MAP`/`MEM_FILTER`, `gather_inclist_offsets_append`,
`gather_inclist_offsets_MAP_I` and `bit_cases` in 48 lines, while the Lean proof is
about 200 lines (about 4x, disclosed) with the same decomposition, explicit
offset arithmetic (`index_right`/`index_left` and their inverses) and the
`inclistStable` child correspondence. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "spts_to_alist_aux_MEM"]
theorem sptsToAListAux_mem {α : Type} (i : Nat) (xs : List (Nat × Spt α))
    (accCent : List (Nat × α)) (repeatFlag : Bool) (j : Nat) (ys : List (Nat × Spt α))
    (acc2 : List (Nat × α)) (repeat2 : Bool)
    (h : sptsToAListAux i xs accCent [] [] repeatFlag = (j, ys, acc2, repeat2)) :
    ∀ k v,
      ((k, v) ∈ acc2 ∨ ∃ (j1 : Nat) (j2 : Nat) (spt : Spt α),
        (j1, spt) ∈ inclistStable ys ∧ k = j + j1 + j2 * (ys.map Prod.fst).sum ∧
          sptLookup j2 spt = some v) ↔
      ((k, v) ∈ accCent ∨ ∃ (j1 : Nat) (j2 : Nat) (spt : Spt α),
        (j1, spt) ∈ inclistStable xs ∧ k = i + j1 + j2 * (xs.map Prod.fst).sum ∧
          sptLookup j2 spt = some v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    sptsToAListAux_properties i xs accCent [] [] repeatFlag j ys acc2 repeat2 h
  have hsum : (ys.map Prod.fst).sum = 2 * (xs.map Prod.fst).sum := by
    rw [h2]
    simp only [List.nil_append, List.map_append, List.sum_append]
    omega
  have hst : inclistStable ys = inclistStable (xs.map (fun p => (p.1, sptRight p.2)) ++
      xs.map (fun p => (p.1, sptLeft p.2))) := by
    rw [h3]
    simp
  intro k v
  have hacc2 : (k, v) ∈ acc2 ↔
      ((k, v) ∈ accCent ∨ ∃ j1 spt, (j1, spt) ∈ inclistStable xs ∧
        sptCenter spt = some v ∧ k = i + j1) := by
    rw [h4]
    rw [List.mem_append, List.mem_reverse]
    constructor
    · rintro (h | h)
      · right
        rw [List.mem_flatten] at h
        obtain ⟨l, hl, hvl⟩ := h
        rw [List.mem_map] at hl
        obtain ⟨p, hp, rfl⟩ := hl
        cases hc : sptCenter p.2 with
        | none => simp only [hc, List.not_mem_nil] at hvl
        | some c =>
          simp only [hc, List.mem_singleton, Prod.mk.injEq] at hvl
          refine ⟨p.1, p.2, hp, ?_, ?_⟩
          · rw [hvl.2]
            exact hc
          · omega
      · exact Or.inl h
    · rintro (h | ⟨j1, spt, hp, hc, hk⟩)
      · exact Or.inr h
      · left
        rw [List.mem_flatten]
        refine ⟨[(k, v)], ?_, by simp⟩
        rw [List.mem_map]
        refine ⟨(j1, spt), hp, ?_⟩
        simp only [hc, List.singleton_inj, Prod.mk.injEq]
        exact ⟨hk.symm, trivial⟩
  rw [hacc2]
  constructor
  · rintro ((h | ⟨j1, spt, hp, hc, hk⟩) | ⟨j1, j2, spt, hp, hk, hl⟩)
    · exact Or.inl h
    · right
      refine ⟨j1, 0, spt, hp, ?_, ?_⟩
      · omega
      · rw [sptLookup_zero_eq_sptCenter, hc]
    · right
      obtain ⟨a, b, t, hpx, hk', hl', _⟩ :=
        (sptsToAListAux_mem_ys i j xs ys h1 hsum hst k v).mp ⟨j1, j2, spt, hp, hk, hl⟩
      exact ⟨a, b, t, hpx, hk', hl'⟩
  · rintro (h | ⟨j1, j2, spt, hp, hk, hl⟩)
    · exact Or.inl (Or.inl h)
    · cases hz : j2 with
      | zero =>
        left
        right
        refine ⟨j1, spt, hp, ?_, ?_⟩
        · rw [hz, sptLookup_zero_eq_sptCenter] at hl
          exact hl
        · rw [hz] at hk
          simp only [Nat.zero_mul, Nat.add_zero] at hk
          exact hk
      | succ m =>
        right
        have hne : j2 ≠ 0 := by omega
        exact (sptsToAListAux_mem_ys i j xs ys h1 hsum hst k v).mpr
          ⟨j1, j2, spt, hp, hk, hl, hne⟩
/-- If the stable form of a pending list is empty then so is the stable form of
its concatenated right/left child lists. Lean-only helper. -/
private theorem inclistStable_children_nil {α : Type} (xs : List (Nat × Spt α))
    (h : inclistStable xs = []) :
    inclistStable (xs.map (fun p => (p.1, sptRight p.2)) ++
      xs.map (fun p => (p.1, sptLeft p.2))) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨j1, spt⟩ := x
  rw [mem_inclistStable_children] at hx
  obtain ⟨-, ⟨p, hp, -, -⟩ | ⟨p, hp, -, -⟩⟩ := hx
  · rw [h] at hp
    simp at hp
  · rw [h] at hp
    simp at hp

/-- Original `MEM_spts_to_alist` (`sptreeScript.sml:2592`, a `[local]`
theorem): a `(key, value)` pair is in the `spts_to_alist` result exactly when it
is in the input accumulator or a lookup at the offset index of a stable pending
subtree. HOL proves it by `ho_match_mp_tac spts_to_alist_ind` in 18 lines with
the invariant and `spts_to_alist_aux_MEM`, while the Lean proof is about 45 lines
(2.5x) by `fun_induction`, applying `sptsToAListAux_mem` in both branches and
using the empty-stable-form case of the terminal branch. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "MEM_spts_to_alist"]
theorem mem_sptsToAList {α : Type} (i : Nat) (xs : List (Nat × Spt α))
    (accCent : List (Nat × α)) (k : Nat) (v : α) :
    ((k, v) ∈ sptsToAList i xs accCent) ↔
      ((k, v) ∈ accCent ∨ ∃ (j1 : Nat) (j2 : Nat) (spt : Spt α),
        (j1, spt) ∈ inclistStable xs ∧ k = i + j1 + j2 * (xs.map Prod.fst).sum ∧
          sptLookup j2 spt = some v) := by
  fun_induction sptsToAList i xs accCent with
  | case1 i xs accCent i' xs' accCent' hrep ih =>
    have hm := sptsToAListAux_mem i xs accCent false i' xs' accCent' true hrep k v
    rw [hrep]
    simp only [ite_true]
    rw [ih]
    exact hm
  | case2 i xs accCent i' xs' accCent' repeatFlag' hrep hne =>
    have hm := sptsToAListAux_mem i xs accCent false i' xs' accCent' repeatFlag' hrep k v
    obtain ⟨-, -, h3, -, h5⟩ :=
      sptsToAListAux_properties i xs accCent [] [] false i' xs' accCent' repeatFlag' hrep
    have h5' : (!(inclistStable xs).isEmpty) = false := by
      rw [h5] at hne
      simpa using hne
    have hempty : inclistStable xs = [] := by
      cases hxs' : inclistStable xs with
      | nil => rfl
      | cons a b =>
        rw [hxs'] at h5'
        simp at h5'
    have hysnil : inclistStable xs' = [] := by
      rw [h3]
      simp only [List.reverse_nil, List.nil_append, List.append_nil]
      exact inclistStable_children_nil xs hempty
    rw [hrep]
    simp only [hne, Bool.false_eq_true, ite_false]
    rw [List.mem_reverse]
    have hYSfalse : ¬ (∃ (j1 : Nat) (j2 : Nat) (spt : Spt α),
        (j1, spt) ∈ inclistStable xs' ∧ k = i' + j1 + j2 * (xs'.map Prod.fst).sum ∧
          sptLookup j2 spt = some v) := by
      rintro ⟨j1, j2, spt, hp, -, -⟩
      rw [hysnil] at hp
      simp at hp
    constructor
    · intro h
      exact hm.mp (Or.inl h)
    · intro h
      rcases hm.mpr h with h' | hYS
      · exact h'
      · exact absurd hYS hYSfalse
/-- Original `MEM_toSortedAList` (`sptreeScript.sml:2661`): the key-sorted
enumeration holds exactly the tree's lookups. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "MEM_toSortedAList"]
theorem mem_sptToSortedAList {α : Type} (spt : Spt α) (x : α) (i : Nat) :
    ((i, x) ∈ sptToSortedAList spt) ↔ sptLookup i spt = some x := by
  unfold sptToSortedAList
  rw [mem_sptsToAList]
  rw [inclistStable_single]
  cases hs : sptIsEmpty spt with
  | true =>
    have hspt : spt = .ln := by
      cases spt with
      | ln => rfl
      | ls _ => simp [sptIsEmpty] at hs
      | bn _ _ => simp [sptIsEmpty] at hs
      | bs _ _ _ => simp [sptIsEmpty] at hs
    rw [hspt] at *
    simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_or,
      List.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨j1, j2, spt', ⟨h1, h2⟩, hk, hl⟩
      rw [h2] at hl
      rw [h1] at hk
      simp at hk
      rw [hk]
      exact hl
    · intro h
      refine ⟨0, i, spt, ⟨rfl, rfl⟩, ?_, h⟩
      simp

/-- Original `ALOOKUP_toAList` (`sptreeScript.sml:928`): association-list
lookup over `toAList` agrees with the tree lookup. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "ALOOKUP_toAList"]
theorem alookup_sptToAList {α : Type} (t : Spt α) (x : Nat) :
    holALookup (sptToAList t) x = sptLookup x t := by
  cases h : sptLookup x t with
  | none =>
    rw [holALookup_fails]
    intro k v hk hkx
    rw [hkx] at hk
    have hm := (sptMemToAList t x v).mp hk
    rw [h] at hm
    simp at hm
  | some val =>
    have hmem : (x, val) ∈ sptToAList t := (sptMemToAList t x val).mpr h
    exact holALookup_of_distinct_member _ x val ⟨sptAllDistinctMapFstToAList t, hmem⟩

/-- Original `ALOOKUP_toSortedAList` (`sptreeScript.sml:2672`): association-list
lookup over the key-sorted enumeration agrees with the tree lookup. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "ALOOKUP_toSortedAList"]
theorem alookup_sptToSortedAList {α : Type} (i : Nat) (spt : Spt α) :
    holALookup (sptToSortedAList spt) i = sptLookup i spt := by
  cases h : sptLookup i spt with
  | none =>
    rw [holALookup_fails]
    intro k v hk hkx
    rw [hkx] at hk
    have hm := (mem_sptToSortedAList spt v i).mp hk
    rw [h] at hm
    simp at hm
  | some val =>
    have hmem : (i, val) ∈ sptToSortedAList spt := (mem_sptToSortedAList spt val i).mpr h
    exact holALookup_of_distinct_member _ i val ⟨sptAllDistinctMapFstToSortedAList spt, hmem⟩
/-- Exact HOL `PERM_ALL_DISTINCT` (`HOL/src/sort/sortingScript.sml:1004`):
two lists with distinct elements and the same members are permutations. The
three-conjunct HOL premise is kept as one Lean hypothesis. It lives here
rather than in `Flapjack/Misc/Sorting.lean` because its `List.count` proof
needs `Mathlib.Data.List.Nodup`, whose simp lemmas would slow the existing
`instSelect_labPres` proof downstream. -/
@[hol "HOL/src/sort/sortingScript.sml" "PERM_ALL_DISTINCT"]
theorem holPerm_of_nodup {α : Type} (l1 l2 : List α)
    (h : l1.Nodup ∧ l2.Nodup ∧ ∀ x, x ∈ l1 ↔ x ∈ l2) :
    holPerm l1 l2 := by
  obtain ⟨h1, h2, hx⟩ := h
  classical
  rw [holPerm_iff, List.perm_iff_count]
  intro a
  by_cases ha : a ∈ l1
  · have ha2 : a ∈ l2 := (hx a).mp ha
    rw [List.count_eq_one_of_mem h1 ha, List.count_eq_one_of_mem h2 ha2]
  · have ha2 : a ∉ l2 := fun h => ha ((hx a).mpr h)
    rw [List.count_eq_zero_of_not_mem ha, List.count_eq_zero_of_not_mem ha2]

/-- Original `PERM_toAList_toSortedAList` (`sptreeScript.sml:2774`): the
pre-order enumeration and the key-sorted enumeration of a tree are
permutations, by `PERM_ALL_DISTINCT`. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "PERM_toAList_toSortedAList"]
theorem holPerm_toAList_toSortedAList {α : Type} (t : Spt α) :
    holPerm (sptToAList t) (sptToSortedAList t) := by
  refine holPerm_of_nodup _ _ ⟨?_, ?_, ?_⟩
  · exact List.Nodup.of_map Prod.fst (sptAllDistinctMapFstToAList t)
  · exact List.Nodup.of_map Prod.fst (sptAllDistinctMapFstToSortedAList t)
  · intro x
    obtain ⟨k, v⟩ := x
    rw [sptMemToAList, mem_sptToSortedAList]
/-- Original `set_MAP_FST_toAList_domain` (`sptreeScript.sml:2786`): the keys
of `toAList` are exactly the tree's domain. HOL's `set` is rendered as the set
of keys and `domain t` as the reviewed `sptDomain` predicate. -/
@[hol "hol4/src/finite_maps/sptreeScript.sml" "set_MAP_FST_toAList_domain"]
theorem setMapFstToAListDomain {α : Type} (t : Spt α) :
    {x : Nat | x ∈ (sptToAList t).map Prod.fst} = Set.ofPred (sptDomain t) := by
  apply Set.ext
  intro x
  change (x ∈ (sptToAList t).map Prod.fst) ↔ sptDomain t x
  rw [sptDomain_iff_lookup]
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, hp1⟩
    obtain ⟨k, v⟩ := p
    simp at hp1
    subst hp1
    exact ⟨v, (sptMemToAList t k v).mp hp⟩
  · rintro ⟨v, hv⟩
    exact ⟨(x, v), (sptMemToAList t x v).mpr hv, rfl⟩

end Flapjack
