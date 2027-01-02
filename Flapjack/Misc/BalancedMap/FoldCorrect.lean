module

public import Flapjack.Misc.BalancedMap.UnionCorrect
public import Flapjack.Pancake.Semantics.PanCommonProps.MaxSetAlist
public import Flapjack.Misc.Sorting
public import Flapjack.FiniteMap.AlistExact.Lookup

@[expose] public section

/-!
# Balanced-map `toAscList` correctness

Ports `toAscList_thm`, `MAP_FST_toAscList`, `MEM_toAscList` and
`ALOOKUP_toAscList` from
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml:3164-3232`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison

/-- Exact HOL `lift_key_def`: map each binding to its comparator key class. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "lift_key_def"]
def liftKey {ι κ ν : Type} (cmp : ι → κ → Ordering) (kvs : Set (ι × ν)) :
    Set (Set κ × ν) :=
  Set.image (fun p : ι × ν => (keySet cmp p.1, p.2)) kvs

private theorem mem_fmapToAlist {α β : Type} (fm : HolFiniteMapExact α β)
    (p : α × β) :
    p ∈ Flapjack.fmapToAlist fm ↔ fm.lookup p.1 = some p.2 := by
  obtain ⟨keys, hkeys⟩ := fm.finiteSupport
  have hfin : ({k : α | fm.lookup k ≠ none} : Set α).Finite :=
    (List.finite_toSet keys).subset (fun k hk => hkeys k hk)
  constructor
  · intro hp
    unfold Flapjack.fmapToAlist at hp
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨k, hk, hmap⟩
    have hdom : fm.lookup k ≠ none :=
      (Flapjack.mem_setToList _ hfin k).mp hk
    cases hv : fm.lookup k with
    | none => exact absurd hv hdom
    | some v =>
        simp only [hv, Option.map_some, Option.some.injEq] at hmap
        rw [← hmap]
        exact hv
  · intro hlook
    unfold Flapjack.fmapToAlist
    rw [List.mem_filterMap]
    have hdom : p.1 ∈ {k : α | fm.lookup k ≠ none} := by
      simp [hlook]
    have hmem : p.1 ∈ Flapjack.setToList {k : α | fm.lookup k ≠ none} :=
      (Flapjack.mem_setToList _ hfin p.1).mpr hdom
    refine ⟨p.1, hmem, ?_⟩
    simp [hlook]

private theorem foldrWithKey_cons {κ ν : Type} (t : Map κ ν)
    (z : List (κ × ν)) :
    foldrWithKey (fun k x xs => (k, x) :: xs) z t = toAscList t ++ z := by
  induction t generalizing z with
  | tip => simp [foldrWithKey, toAscList]
  | bin s k x l r ihl ihr =>
      have h1 := ihl ((k, x) :: foldrWithKey (fun k x xs => (k, x) :: xs) z r)
      have h2 := ihr z
      have h3 := ihl ((k, x) :: toAscList r)
      have hbin : toAscList (.bin s k x l r) =
          toAscList l ++ (k, x) :: toAscList r := by
        simpa [toAscList, foldrWithKey] using h3
      calc
        foldrWithKey (fun k x xs => (k, x) :: xs) z (.bin s k x l r)
            = foldrWithKey (fun k x xs => (k, x) :: xs)
                ((k, x) :: foldrWithKey (fun k x xs => (k, x) :: xs) z r) l :=
              rfl
        _ = toAscList l ++
              ((k, x) :: foldrWithKey (fun k x xs => (k, x) :: xs) z r) := h1
        _ = toAscList l ++ ((k, x) :: (toAscList r ++ z)) := by rw [h2]
        _ = (toAscList l ++ (k, x) :: toAscList r) ++ z := by
              simp [List.append_assoc]
        _ = toAscList (.bin s k x l r) ++ z := by rw [hbin]

private theorem toAscList_bin {κ ν : Type} (s : Nat) (kx : κ) (x : ν)
    (l r : Map κ ν) :
    toAscList (.bin s kx x l r) =
      toAscList l ++ (kx, x) :: toAscList r := by
  have h := foldrWithKey_cons l ((kx, x) :: toAscList r)
  simpa [toAscList, foldrWithKey] using h

private theorem holSorted_append {α : Type} (R : α → α → Prop)
    (htrans : Flapjack.holTransitive R) (xs ys : List α) :
    Flapjack.holSorted R (xs ++ ys) ↔
      Flapjack.holSorted R xs ∧ Flapjack.holSorted R ys ∧
        ∀ a ∈ xs, ∀ b ∈ ys, R a b := by
  constructor
  · intro h
    have hp := Flapjack.pairwise_of_holSorted R htrans (xs ++ ys) h
    obtain ⟨hpx, hpy, hall⟩ := List.pairwise_append.mp hp
    exact ⟨Flapjack.holSorted_of_pairwise R xs hpx,
      Flapjack.holSorted_of_pairwise R ys hpy, hall⟩
  · rintro ⟨hxs, hys, hall⟩
    apply Flapjack.holSorted_of_pairwise R (xs ++ ys)
    exact List.pairwise_append.mpr
      ⟨Flapjack.pairwise_of_holSorted R htrans xs hxs,
        Flapjack.pairwise_of_holSorted R htrans ys hys, hall⟩

private theorem holSorted_cons {α : Type} {R : α → α → Prop} (x : α)
    {xs : List α} (hxs : Flapjack.holSorted R xs)
    (hall : ∀ y ∈ xs, R x y) :
    Flapjack.holSorted R (x :: xs) := by
  cases xs with
  | nil => trivial
  | cons y ys =>
      simp only [Flapjack.holSorted] at hxs ⊢
      exact ⟨hall y List.mem_cons_self, hxs⟩

private theorem toAscList_spec {κ ν : Type} (cmp : κ → κ → Ordering)
    (t : Map κ ν) :
    goodCmp cmp → invariant cmp t →
      Flapjack.holSorted (fun p q : κ × ν => cmp p.1 q.1 = .lt) (toAscList t) ∧
      liftKey cmp {p | p ∈ toAscList t} =
        {p | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} := by
  induction t with
  | tip =>
      intro hgood _hinv
      constructor
      · simp [toAscList, foldrWithKey, Flapjack.holSorted]
      · ext p
        simp [liftKey, toAscList, foldrWithKey, mem_fmapToAlist, toFmap,
          HolFiniteMapExact.lookup_empty]
  | bin s kx x l r ihl ihr =>
      intro hgood hinv
      rcases hinv with ⟨_hs, hlo, hro, _hbal, hil, hir⟩
      have hL := ihl hgood hil
      have hR := ihr hgood hir
      let Rel : (κ × ν) → (κ × ν) → Prop := fun p q => cmp p.1 q.1 = .lt
      have htrans : Flapjack.holTransitive Rel := by
        intro p q r hpqr
        exact hgood.2.2.2.2.2.2 p.1 q.1 r.1 hpqr
      have lookup_l : ∀ p ∈ toAscList l,
          (toFmap cmp l).lookup (keySet cmp p.1) = some p.2 := by
        intro p hp
        have hmem : (keySet cmp p.1, p.2) ∈
            liftKey cmp {q | q ∈ toAscList l} := by
          exact Set.mem_image_of_mem
            (fun q : κ × ν => (keySet cmp q.1, q.2)) hp
        rw [hL.2] at hmem
        exact (mem_fmapToAlist _ _).mp hmem
      have lookup_r : ∀ p ∈ toAscList r,
          (toFmap cmp r).lookup (keySet cmp p.1) = some p.2 := by
        intro p hp
        have hmem : (keySet cmp p.1, p.2) ∈
            liftKey cmp {q | q ∈ toAscList r} := by
          exact Set.mem_image_of_mem
            (fun q : κ × ν => (keySet cmp q.1, q.2)) hp
        rw [hR.2] at hmem
        exact (mem_fmapToAlist _ _).mp hmem
      have hrel_l_root : ∀ p ∈ toAscList l, Rel p (kx, x) := by
        intro p hp
        have hlook := lookup_l p hp
        have hko := (keyOrderedToFmap cmp kx l .gt hgood).mp hlo
          (keySet cmp p.1) (by simp [hlook])
        have hkgt : cmp kx p.1 = .gt :=
          (keySetCmpThm cmp kx p.1 .gt hgood).mp hko
        exact (hgood.2.2.1 kx p.1).mp hkgt
      have hrel_root_r : ∀ q ∈ toAscList r, Rel (kx, x) q := by
        intro q hq
        have hlook := lookup_r q hq
        have hko := (keyOrderedToFmap cmp kx r .lt hgood).mp hro
          (keySet cmp q.1) (by simp [hlook])
        have hklt : cmp kx q.1 = .lt :=
          (keySetCmpThm cmp kx q.1 .lt hgood).mp hko
        exact hklt
      have hrel_l_r : ∀ p ∈ toAscList l, ∀ q ∈ toAscList r, Rel p q := by
        intro p hp q hq
        exact htrans p (kx, x) q ⟨hrel_l_root p hp, hrel_root_r q hq⟩
      have hroot_sorted : Flapjack.holSorted Rel ((kx, x) :: toAscList r) :=
        holSorted_cons (kx, x) hR.1 hrel_root_r
      have hsorted_bin :
          Flapjack.holSorted Rel (toAscList (.bin s kx x l r)) := by
        rw [toAscList_bin, holSorted_append Rel htrans]
        refine ⟨hL.1, hroot_sorted, ?_⟩
        intro a ha b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hbR
        · exact hrel_l_root a ha
        · exact hrel_l_r a ha b hbR
      refine ⟨hsorted_bin, ?_⟩
      ext ⟨ks, v⟩
      constructor
      · intro hmem
        simp only [liftKey, Set.mem_image] at hmem
        rcases hmem with ⟨⟨k, val⟩, hp, hpeq⟩
        simp only [Set.mem_ofPred_eq] at hp
        simp only [Prod.mk.injEq] at hpeq
        rcases hpeq with ⟨hks, rfl⟩
        have hlook : (toFmap cmp (.bin s kx x l r)).lookup (keySet cmp k) =
            some val := by
          rw [toAscList_bin] at hp
          simp only [List.mem_append, List.mem_cons] at hp
          rcases hp with hpL | hpRoot | hpR
          · have hlk := lookup_l (k, val) hpL
            have hrel := hrel_l_root (k, val) hpL
            have hne : keySet cmp k ≠ keySet cmp kx := by
              intro hsame
              have heq := (keySetEq cmp k kx hgood).mp hsame
              cases hrel.symm.trans heq
            rw [toFmap_bin_lookup cmp s kx x l r (keySet cmp k),
              ite_eq_right hne]
            simp [hlk]
          · rcases hpRoot with hpRoot
            rcases hpRoot with ⟨rfl, rfl⟩
            rw [toFmap_bin_lookup cmp s kx x l r (keySet cmp kx),
              ite_eq_left rfl]
          · have hrk := lookup_r (k, val) hpR
            have hrel := hrel_root_r (k, val) hpR
            have hne : keySet cmp k ≠ keySet cmp kx := by
              intro hsame
              have heq := (keySetEq cmp k kx hgood).mp hsame
              have hrev : cmp kx k = .eq := hgood.2.1 k kx heq
              cases hrel.symm.trans hrev
            have hleftnone : (toFmap cmp l).lookup (keySet cmp k) = none := by
              cases hl : (toFmap cmp l).lookup (keySet cmp k) with
              | none => rfl
              | some w =>
                  have hko := (keyOrderedToFmap cmp kx l .gt hgood).mp hlo
                    (keySet cmp k) (by simp [hl])
                  have hkgt := (keySetCmpThm cmp kx k .gt hgood).mp hko
                  cases hrel.symm.trans hkgt
            rw [toFmap_bin_lookup cmp s kx x l r (keySet cmp k),
              ite_eq_right hne, hleftnone]
            simpa using hrk
        rw [← hks]
        change (keySet cmp k, val) ∈
          Flapjack.fmapToAlist (toFmap cmp (.bin s kx x l r))
        exact (mem_fmapToAlist _ _).mpr hlook
      · intro hmem
        change (ks, v) ∈ Flapjack.fmapToAlist
          (toFmap cmp (.bin s kx x l r)) at hmem
        rw [mem_fmapToAlist] at hmem
        change (toFmap cmp (.bin s kx x l r)).lookup ks = some v at hmem
        by_cases hroot : ks = keySet cmp kx
        · have hv : v = x := by
            rw [hroot] at hmem
            rw [toFmap_bin_lookup cmp s kx x l r (keySet cmp kx),
              ite_eq_left rfl] at hmem
            exact (Option.some.inj hmem).symm
          subst v
          subst hroot
          simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq]
          exact ⟨(kx, x), by simp [toAscList_bin], rfl⟩
        · have hlook := hmem
          rw [toFmap_bin_lookup cmp s kx x l r ks, ite_eq_right hroot] at hlook
          cases hleft : (toFmap cmp l).lookup ks with
          | some w =>
              have hwv : w = v := by
                have h1 := hlook
                rw [hleft] at h1
                simpa using Option.some.inj h1
              subst w
              have hmemL : (ks, v) ∈ liftKey cmp {p | p ∈ toAscList l} := by
                rw [hL.2]
                change (ks, v) ∈ Flapjack.fmapToAlist (toFmap cmp l)
                exact (mem_fmapToAlist _ _).mpr hleft
              rcases (Set.mem_image _ _ _).mp hmemL with
                ⟨entry, hpEntry, hEqEntry⟩
              have hpBin : entry ∈ toAscList (.bin s kx x l r) := by
                rw [toAscList_bin]
                simp only [List.mem_append, List.mem_cons]
                exact Or.inl hpEntry
              simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq]
              exact ⟨entry, hpBin, hEqEntry⟩
          | none =>
              have hrlook : (toFmap cmp r).lookup ks = some v := by
                have h1 := hlook
                rw [hleft] at h1
                simpa using h1
              have hmemR : (ks, v) ∈ liftKey cmp {p | p ∈ toAscList r} := by
                rw [hR.2]
                change (ks, v) ∈ Flapjack.fmapToAlist (toFmap cmp r)
                exact (mem_fmapToAlist _ _).mpr hrlook
              rcases (Set.mem_image _ _ _).mp hmemR with
                ⟨entry, hpEntry, hEqEntry⟩
              have hpBin : entry ∈ toAscList (.bin s kx x l r) := by
                rw [toAscList_bin]
                simp only [List.mem_append, List.mem_cons]
                exact Or.inr (Or.inr hpEntry)
              simp only [liftKey, Set.mem_image, Set.mem_ofPred_eq]
              exact ⟨entry, hpBin, hEqEntry⟩

private theorem holSorted_map_fst {κ ν : Type} (cmp : κ → κ → Ordering) :
    ∀ l : List (κ × ν),
      Flapjack.holSorted (fun p q : κ × ν => cmp p.1 q.1 = .lt) l →
      Flapjack.holSorted (fun x y : κ => cmp x y = .lt) (l.map Prod.fst) := by
  intro l
  induction l with
  | nil =>
      intro _
      trivial
  | cons p rest ih =>
      intro h
      cases rest with
      | nil => trivial
      | cons q rest =>
          simp only [List.map_cons, Flapjack.holSorted] at h ⊢
          exact ⟨h.1, ih h.2⟩

/-- HOL `toAscList_thm`: the ascending traversal is sorted and its key-class
image is exactly the semantic map's association list.
Length note: HOL is 13 lines (3164-3176). Lean is 297 lines including the
shared helper block (about 23x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "toAscList_thm"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem toAscListThm {κ ν : Type} (cmp : κ → κ → Ordering) (t : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t) :
    Flapjack.holSorted (fun p q : κ × ν => cmp p.1 q.1 = .lt) (toAscList t) ∧
      liftKey cmp {p | p ∈ toAscList t} =
        {p | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} :=
  toAscList_spec cmp t premise.1 premise.2

/-- HOL `MEM_toAscList`: every ascending-list binding is a defined binding
of the semantic map.
Length note: HOL is 10 lines (3198-3207). Lean is 306 lines including the
shared helper block (about 31x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "MEM_toAscList"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem mem_toAscList {κ ν : Type} (cmp : κ → κ → Ordering) (t : Map κ ν)
    (k : κ) (v : ν)
    (premise : goodCmp cmp ∧ invariant cmp t ∧ (k, v) ∈ toAscList t) :
    (toFmap cmp t).lookup (keySet cmp k) = some v := by
  rcases premise with ⟨hgood, hinv, hmemList⟩
  have hspec := toAscList_spec cmp t hgood hinv
  have hmem' : (k, v) ∈ ({p : κ × ν | p ∈ toAscList t}) := by
    simpa using hmemList
  have hmem : (keySet cmp k, v) ∈ liftKey cmp {p | p ∈ toAscList t} := by
    simpa [liftKey] using
      Set.mem_image_of_mem (fun q : κ × ν => (keySet cmp q.1, q.2)) hmem'
  rw [hspec.2] at hmem
  change (keySet cmp k, v) ∈
    Flapjack.fmapToAlist (toFmap cmp t) at hmem
  exact (mem_fmapToAlist _ _).mp hmem

/-- HOL `MAP_FST_toAscList`: the ascending key projection is sorted and its
key-class image is the semantic map domain.
Length note: HOL is 17 lines (3180-3196). Lean is 336 lines including the
shared helper block (about 20x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "MAP_FST_toAscList"
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem map_fst_toAscList {κ ν : Type} (cmp : κ → κ → Ordering)
    (t : Map κ ν) (premise : goodCmp cmp ∧ invariant cmp t) :
    Flapjack.holSorted (fun x y : κ => cmp x y = .lt)
        (List.map Prod.fst (toAscList t)) ∧
      (toFmap cmp t).domain =
        Set.image (keySet cmp) {x : κ | x ∈ List.map Prod.fst (toAscList t)} := by
  rcases premise with ⟨hgood, hinv⟩
  have hspec := toAscList_spec cmp t hgood hinv
  constructor
  · exact holSorted_map_fst cmp (toAscList t) hspec.1
  · ext ks
    constructor
    · intro hdom
      simp only [HolFiniteMapExact.domain, Set.mem_ofPred_eq] at hdom
      cases hv : (toFmap cmp t).lookup ks with
      | none => exact absurd hv hdom
      | some v =>
          have hmem : (ks, v) ∈ Flapjack.fmapToAlist (toFmap cmp t) :=
            (mem_fmapToAlist _ _).mpr hv
          have hmemSet : (ks, v) ∈
              {p | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} := hmem
          rw [← hspec.2] at hmemSet
          rcases (Set.mem_image _ _ _).mp hmemSet with
            ⟨⟨x, w⟩, hxw, hpair⟩
          simp only [Set.mem_ofPred_eq] at hxw
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨hks, rfl⟩
          have hxMap : x ∈ List.map Prod.fst (toAscList t) :=
            List.mem_map.mpr ⟨(x, w), hxw, rfl⟩
          exact ⟨x, by simpa using hxMap, hks⟩
    · intro hmemImg
      rcases (Set.mem_image _ _ _).mp hmemImg with ⟨x, hx, hks⟩
      simp only [Set.mem_ofPred_eq] at hx
      rcases List.mem_map.mp hx with ⟨entry, hentry, hfst⟩
      have hentry' : (entry.1, entry.2) ∈ toAscList t := by
        simpa using hentry
      have hlookX := mem_toAscList cmp t entry.1 entry.2
        ⟨hgood, hinv, hentry'⟩
      have h1 : entry.1 = x := by simpa [Prod.fst] using hfst
      have hlook : (toFmap cmp t).lookup ks = some entry.2 := by
        rw [← hks, ← h1]
        exact hlookX
      change (toFmap cmp t).lookup ks ≠ none
      rw [hlook]
      simp

/-- HOL `ALOOKUP_toAscList`: with a key-injective comparator, association-list
lookup of the ascending traversal equals tree lookup.
Length note: HOL is 22 lines (3209-3230). Lean is 345 lines including the
shared helper block (about 16x, disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "ALOOKUP_toAscList"]
theorem alookup_toAscList {κ ν : Type} (cmp : κ → κ → Ordering)
    (t : Map κ ν) (k : κ)
    (premise : goodCmp cmp ∧ invariant cmp t ∧
      (∀ x y : κ, cmp x y = .eq ↔ x = y)) :
    holALookup (toAscList t) k = lookup cmp k t := by
  rcases premise with ⟨hgood, hinv, hinj⟩
  by_cases hlook : lookup cmp k t = none
  · rw [hlook]
    cases hA : holALookup (toAscList t) k with
    | none => rfl
    | some v =>
        have hmem := holALookup_member (toAscList t) k v hA
        have hlookup := mem_toAscList cmp t k v ⟨hgood, hinv, hmem⟩
        have hnone : (toFmap cmp t).lookup (keySet cmp k) = none := by
          rw [← lookupThm cmp k t ⟨hgood, hinv⟩]
          exact hlook
        rw [hnone] at hlookup
        cases hlookup
  · cases hval : lookup cmp k t with
    | none => exact absurd hval hlook
    | some v =>
        have hlookFM : (toFmap cmp t).lookup (keySet cmp k) = some v := by
          rw [← lookupThm cmp k t ⟨hgood, hinv⟩]
          exact hval
        have hmemSet : (keySet cmp k, v) ∈
            {p | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} := by
          change (keySet cmp k, v) ∈
            Flapjack.fmapToAlist (toFmap cmp t)
          exact (mem_fmapToAlist _ _).mpr hlookFM
        have hspec := toAscList_spec cmp t hgood hinv
        rw [← hspec.2] at hmemSet
        rcases (Set.mem_image _ _ _).mp hmemSet with
          ⟨⟨x, w⟩, hxw, hpair⟩
        simp only [Set.mem_ofPred_eq] at hxw
        simp only [Prod.mk.injEq] at hpair
        rcases hpair with ⟨hkeys, hwv⟩
        have hxeq : x = k := by
          exact (hinj x k).mp ((keySetEq cmp x k hgood).mp hkeys)
        have hmemList : (k, v) ∈ toAscList t := by
          rw [hxeq] at hxw
          simpa [hwv] using hxw
        have hmapFstSorted := (map_fst_toAscList cmp t ⟨hgood, hinv⟩).1
        have htransQ : Flapjack.holTransitive
            (fun x y : κ => cmp x y = .lt) := by
          intro a b c habc
          exact hgood.2.2.2.2.2.2 a b c habc
        have hirrQ : Flapjack.holIrreflexive
            (fun x y : κ => cmp x y = .lt) := by
          intro x hx
          have hEq : cmp x x = .eq := hgood.1 x
          cases hEq.symm.trans hx
        have hnodup := Flapjack.holSorted_all_distinct
          (List.map Prod.fst (toAscList t)) (fun x y : κ => cmp x y = .lt)
          ⟨hirrQ, htransQ⟩ hmapFstSorted
        exact holALookup_of_distinct_member (toAscList t) k v
          ⟨hnodup, hmemList⟩

/-- HOL `toAscList_helper` (`balanced_mapScript.sml:3076-3162`): folding a
    sorted, ordered accumulator into the ascending traversal preserves
    sortedness and unions the key-class images. -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "toAscList_helper" 3076
  (fmap_as_finite_support_result_observations :=
    [Flapjack.Misc.BalancedMap.toFmap])]
theorem toAscList_helper {κ ν : Type} (cmp : κ → κ → Ordering)
    (l : List (κ × ν)) (t : Map κ ν)
    (premise : goodCmp cmp ∧ invariant cmp t ∧
      Flapjack.holSorted (fun p q : κ × ν => cmp p.1 q.1 = .lt) l ∧
      (∀ (k1 : κ) (v1 : ν) (k2 : κ) (v2 : ν),
        (k1, v1) ∈ l ∧ (toFmap cmp t).lookup (keySet cmp k2) = some v2 →
          cmp k2 k1 = .lt)) :
    Flapjack.holSorted (fun p q : κ × ν => cmp p.1 q.1 = .lt)
        (foldrWithKey (fun k x xs => (k, x) :: xs) l t) ∧
      liftKey cmp
          {p : κ × ν | p ∈ foldrWithKey (fun k x xs => (k, x) :: xs) l t} =
        {p : Set κ × ν | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} ∪
          liftKey cmp {p : κ × ν | p ∈ l} := by
  rcases premise with ⟨hgood, hinv, hlsorted, hmem⟩
  let R : (κ × ν) → (κ × ν) → Prop := fun p q => cmp p.1 q.1 = .lt
  have hspec := toAscList_spec cmp t hgood hinv
  have hcons := foldrWithKey_cons t l
  have htrans : Flapjack.holTransitive R := by
    intro p q r hpqr
    exact hgood.2.2.2.2.2.2 p.1 q.1 r.1 hpqr
  have hadd : ∀ a ∈ toAscList t, ∀ b ∈ l, R a b := by
    intro a ha b hb
    cases b with
    | mk kb vb =>
        have hlook := mem_toAscList cmp t a.1 a.2 ⟨hgood, hinv, ha⟩
        exact hmem kb vb a.1 a.2 ⟨hb, hlook⟩
  have hfoldSorted : Flapjack.holSorted R
      (foldrWithKey (fun k x xs => (k, x) :: xs) l t) := by
    rw [hcons]
    exact (holSorted_append R htrans (toAscList t) l).mpr
      ⟨hspec.1, hlsorted, hadd⟩
  have hfoldSet : liftKey cmp
      {p : κ × ν | p ∈ foldrWithKey (fun k x xs => (k, x) :: xs) l t} =
      {p : Set κ × ν | p ∈ Flapjack.fmapToAlist (toFmap cmp t)} ∪
        liftKey cmp {p : κ × ν | p ∈ l} := by
    have hset : ({p : κ × ν | p ∈ foldrWithKey (fun k x xs => (k, x) :: xs) l t} :
        Set (κ × ν)) = {p | p ∈ toAscList t} ∪ {p | p ∈ l} := by
      ext p
      rw [hcons]
      simp [List.mem_append]
    rw [hset, ← hspec.2]
    simp only [liftKey, Set.image_union]
  exact ⟨hfoldSorted, hfoldSet⟩

/-- HOL `every_thm`: under a comparator-respecting predicate, the tree Boolean
walk is true exactly when every defined lookup satisfies the predicate.
Length note: HOL is 33 lines (3984-4016), Lean is 85 lines (about 2.6x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "every_thm"]
theorem everyThm {κ ν : Type} (f : κ → ν → Bool) (tree : Map κ ν)
    (cmp : κ → κ → Ordering)
    (h : goodCmp cmp ∧ invariant cmp tree ∧ respEquiv cmp f) :
    every f tree = true ↔
      ∀ (key : κ) (value : ν), lookup cmp key tree = some value →
        f key value = true := by
  obtain ⟨hgood, hinv, hresp⟩ := h
  have hresp' : ∀ k1 k2 v, cmp k1 k2 = .eq → f k1 v = f k2 v := hresp
  induction tree with
  | tip => simp [every, lookup]
  | bin n root value left right ihL ihR =>
    have hil : invariant cmp left := hinv.2.2.2.2.1
    have hir : invariant cmp right := hinv.2.2.2.2.2
    have hPL := ihL hil
    have hPR := ihR hir
    have hlookLeft : ∀ key val, lookup cmp key left = some val →
        cmp key root = .lt := by
      intro key val hlook
      rw [lookupThm cmp key left ⟨hgood, hil⟩] at hlook
      have hneq : (toFmap cmp left).lookup (keySet cmp key) ≠ none := by
        rw [hlook]
        simp
      have hclass := (keyOrderedToFmap cmp root left .gt hgood).mp
        hinv.2.1 (keySet cmp key) hneq
      have hrootKey : cmp root key = .gt := hclass key (hgood.1 key)
      exact (hgood.2.2.1 root key).mp hrootKey
    have hlookRight : ∀ key val, lookup cmp key right = some val →
        cmp key root = .gt := by
      intro key val hlook
      rw [lookupThm cmp key right ⟨hgood, hir⟩] at hlook
      have hneq : (toFmap cmp right).lookup (keySet cmp key) ≠ none := by
        rw [hlook]
        simp
      have hclass := (keyOrderedToFmap cmp root right .lt hgood).mp
        hinv.2.2.1 (keySet cmp key) hneq
      have hrootKey : cmp root key = .lt := hclass key (hgood.1 key)
      exact (hgood.2.2.1 key root).mpr hrootKey
    have heveryBin : every f (.bin n root value left right) = true ↔
        f root value = true ∧ every f left = true ∧ every f right = true := by
      cases hfr : f root value with
      | false => simp [every, hfr]
      | true => simp [every, hfr]
    simp only [heveryBin]
    constructor
    · rintro ⟨hfroot, hfl, hfr⟩ key val hlook
      by_cases hc : cmp key root = .lt
      · have hlookL : lookup cmp key left = some val := by
          simpa [lookup, hc] using hlook
        exact (hPL.mp hfl) key val hlookL
      · by_cases hcg : cmp key root = .gt
        · have hlookR : lookup cmp key right = some val := by
            simpa [lookup, hcg] using hlook
          exact (hPR.mp hfr) key val hlookR
        · have hceq : cmp key root = .eq := by
            cases hrc : cmp key root with
            | lt => exact absurd hrc hc
            | gt => exact absurd hrc hcg
            | eq => rfl
          have hrootLook : lookup cmp key
              (.bin n root value left right) = some value := by
            simp [lookup, hceq]
          have hval : value = val :=
            Option.some.inj (hrootLook.symm.trans hlook)
          have hsame : f key value = f root value := hresp' key root value hceq
          rw [← hval, hsame, hfroot]
    · intro hP
      refine ⟨?_, ?_, ?_⟩
      · have hrootLook : lookup cmp root
            (.bin n root value left right) = some value := by
          simp [lookup, hgood.1 root]
        exact hP root value hrootLook
      · apply hPL.mpr
        intro key val hlookL
        have hlt := hlookLeft key val hlookL
        have htree : lookup cmp key
            (.bin n root value left right) = some val := by
          simpa [lookup, hlt] using hlookL
        exact hP key val htree
      · apply hPR.mpr
        intro key val hlookR
        have hgt := hlookRight key val hlookR
        have htree : lookup cmp key
            (.bin n root value left right) = some val := by
          simpa [lookup, hgt] using hlookR
        exact hP key val htree

/-- HOL `exists_thm`: under a comparator-respecting predicate, the tree Boolean
walk is true exactly when some defined lookup satisfies the predicate.
Length note: HOL is 39 lines (4031-4069), Lean is 87 lines (about 2.2x,
disclosed over 2x). -/
@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "exists_thm"]
theorem existsThm {κ ν : Type} (f : κ → ν → Bool) (tree : Map κ ν)
    (cmp : κ → κ → Ordering)
    (h : goodCmp cmp ∧ invariant cmp tree ∧ respEquiv cmp f) :
    «exists» f tree = true ↔
      ∃ (key : κ) (value : ν), lookup cmp key tree = some value ∧
        f key value = true := by
  obtain ⟨hgood, hinv, hresp⟩ := h
  have hresp' : ∀ k1 k2 v, cmp k1 k2 = .eq → f k1 v = f k2 v := hresp
  induction tree with
  | tip => simp [«exists», lookup]
  | bin n root value left right ihL ihR =>
    have hil : invariant cmp left := hinv.2.2.2.2.1
    have hir : invariant cmp right := hinv.2.2.2.2.2
    have hPL := ihL hil
    have hPR := ihR hir
    have hlookLeft : ∀ key val, lookup cmp key left = some val →
        cmp key root = .lt := by
      intro key val hlook
      rw [lookupThm cmp key left ⟨hgood, hil⟩] at hlook
      have hneq : (toFmap cmp left).lookup (keySet cmp key) ≠ none := by
        rw [hlook]
        simp
      have hclass := (keyOrderedToFmap cmp root left .gt hgood).mp
        hinv.2.1 (keySet cmp key) hneq
      have hrootKey : cmp root key = .gt := hclass key (hgood.1 key)
      exact (hgood.2.2.1 root key).mp hrootKey
    have hlookRight : ∀ key val, lookup cmp key right = some val →
        cmp key root = .gt := by
      intro key val hlook
      rw [lookupThm cmp key right ⟨hgood, hir⟩] at hlook
      have hneq : (toFmap cmp right).lookup (keySet cmp key) ≠ none := by
        rw [hlook]
        simp
      have hclass := (keyOrderedToFmap cmp root right .lt hgood).mp
        hinv.2.2.1 (keySet cmp key) hneq
      have hrootKey : cmp root key = .lt := hclass key (hgood.1 key)
      exact (hgood.2.2.1 key root).mpr hrootKey
    have hexistsBin : «exists» f (.bin n root value left right) = true ↔
        f root value = true ∨ «exists» f left = true ∨
          «exists» f right = true := by
      cases hfr : f root value with
      | false => simp [«exists», hfr]
      | true => simp [«exists», hfr]
    simp only [hexistsBin]
    constructor
    · intro h
      rcases h with hfroot | hlex | hrex
      · refine ⟨root, value, ?_, hfroot⟩
        simp [lookup, hgood.1 root]
      · rcases hPL.mp hlex with ⟨key, val, hlook, hf⟩
        have hlt := hlookLeft key val hlook
        have htree : lookup cmp key
            (.bin n root value left right) = some val := by
          simpa [lookup, hlt] using hlook
        exact ⟨key, val, htree, hf⟩
      · rcases hPR.mp hrex with ⟨key, val, hlook, hf⟩
        have hgt := hlookRight key val hlook
        have htree : lookup cmp key
            (.bin n root value left right) = some val := by
          simpa [lookup, hgt] using hlook
        exact ⟨key, val, htree, hf⟩
    · rintro ⟨key, val, hlook, hf⟩
      by_cases hc : cmp key root = .lt
      · have hlookL : lookup cmp key left = some val := by
          simpa [lookup, hc] using hlook
        exact Or.inr (Or.inl (hPL.mpr ⟨key, val, hlookL, hf⟩))
      · by_cases hcg : cmp key root = .gt
        · have hlookR : lookup cmp key right = some val := by
            simpa [lookup, hcg] using hlook
          exact Or.inr (Or.inr (hPR.mpr ⟨key, val, hlookR, hf⟩))
        · have hceq : cmp key root = .eq := by
            cases hrc : cmp key root with
            | lt => exact absurd hrc hc
            | gt => exact absurd hrc hcg
            | eq => rfl
          have hrootLook : lookup cmp key
              (.bin n root value left right) = some value := by
            simp [lookup, hceq]
          have hval : value = val :=
            Option.some.inj (hrootLook.symm.trans hlook)
          have hkeyValue : f key value = true := by
            rwa [← hval] at hf
          have hsame : f key value = f root value := hresp' key root value hceq
          have hfroot : f root value = true := by
            rw [← hsame]
            exact hkeyValue
          exact Or.inl hfroot

end Flapjack.Misc.BalancedMap
