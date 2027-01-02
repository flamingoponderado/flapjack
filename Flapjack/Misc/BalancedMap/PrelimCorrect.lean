module

public import Flapjack.FiniteMap.CardinalityExact
public import Flapjack.FiniteMap.DrestrictExact
public import Flapjack.FiniteMap.Comparison
public import Flapjack.Misc.Disjoint
public import Flapjack.Misc.ListEl
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Balanced-map preliminary helper lemmas

Ports the local set, list, cardinality and comparator lemmas at the start of
`HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml`.
-/

namespace Flapjack.Misc.BalancedMap
open FiniteMap.Comparison
open Flapjack.HolFiniteMapExact

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "list_rel_lem1"
  (total_function_inhabitants := [α, β])]
theorem listRelLem1 {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Bool) :
    ∀ (l : List α) (l' : List β),
      ¬ List.Forall₂ (fun a b => f a b = true) l l' →
      ∃ n, n ≤ l.length ∧ n ≤ l'.length ∧
        List.Forall₂ (fun a b => f a b = true) (l.take n) (l'.take n) ∧
        ((n = l.length ∧ n ≠ l'.length) ∨
          (n ≠ l.length ∧ n = l'.length) ∨
          (n ≠ l.length ∧ n ≠ l'.length ∧
            f (holEl n l) (holEl n l') = false)) := by
  intro l
  induction l with
  | nil =>
    intro l' h
    cases l' with
    | nil => exact (h List.Forall₂.nil).elim
    | cons b l2 =>
      refine ⟨0, by simp, by simp, by simp, Or.inl ⟨rfl, by simp⟩⟩
  | cons a l1 ih =>
    intro l' h
    cases l' with
    | nil =>
      refine ⟨0, by simp, by simp, by simp, Or.inr (Or.inl ⟨by simp, rfl⟩)⟩
    | cons b l2 =>
      by_cases hf : f a b = true
      · have hnot : ¬ List.Forall₂ (fun x y => f x y = true) l1 l2 := by
          intro htail
          exact h (List.Forall₂.cons hf htail)
        rcases ih l2 hnot with ⟨m, hm1, hm2, htake, hdisj⟩
        have htake' : List.Forall₂ (fun x y => f x y = true)
            ((a :: l1).take (m + 1)) ((b :: l2).take (m + 1)) := by
          rw [List.take_succ_cons, List.take_succ_cons]
          exact List.Forall₂.cons (R := fun x y => f x y = true) hf htake
        refine ⟨m + 1, ?_, ?_, htake', ?_⟩
        · simp only [List.length_cons]
          omega
        · simp only [List.length_cons]
          omega
        · rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
          · left
            refine ⟨?_, ?_⟩
            · simp [List.length_cons, h1]
            · intro heq
              simp only [List.length_cons] at heq
              exact h2 (Nat.succ.inj heq)
          · right
            left
            refine ⟨?_, ?_⟩
            · intro heq
              simp only [List.length_cons] at heq
              exact h1 (Nat.succ.inj heq)
            · simp [List.length_cons, h2]
          · right
            right
            refine ⟨?_, ?_, ?_⟩
            · intro heq
              simp only [List.length_cons] at heq
              exact h1 (Nat.succ.inj heq)
            · intro heq
              simp only [List.length_cons] at heq
              exact h2 (Nat.succ.inj heq)
            · rw [holEl_cons_succ, holEl_cons_succ]
              exact h3
      · have hfb : f a b = false := by
          cases hval : f a b with
          | false => rfl
          | true => exact absurd hval hf
        refine ⟨0, by simp, by simp, by simp, ?_⟩
        right
        right
        refine ⟨by simp, by simp, ?_⟩
        simpa [holEl, holHd] using hfb

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "list_rel_lem2"
  (total_function_inhabitants := [α, β])]
theorem listRelLem2 {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Bool) :
    ∀ (l : List α) (l' : List β),
      List.Forall₂ (fun a b => f a b = true) l l' →
      ¬ ∃ n, n ≤ l.length ∧ n ≤ l'.length ∧
        List.Forall₂ (fun a b => f a b = true) (l.take n) (l'.take n) ∧
        ((n = l.length ∧ n ≠ l'.length) ∨
          (n ≠ l.length ∧ n = l'.length) ∨
          (n ≠ l.length ∧ n ≠ l'.length ∧
            f (holEl n l) (holEl n l') = false)) := by
  intro l l' hrel
  induction hrel with
  | nil =>
    rintro ⟨n, hn1, _, _, hdisj⟩
    simp only [List.length_nil] at hn1
    have hn : n = 0 := by omega
    rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _, _⟩
    · exact h2 h1
    · exact h1 h2
    · exact h1 hn
  | @cons a b l1 l2 hf htail ih =>
    rintro ⟨n, hn1, hn2, htake, hdisj⟩
    cases n with
    | zero =>
      rcases hdisj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, hf0⟩
      · simp only [List.length_cons] at h1
        omega
      · simp only [List.length_cons] at h2
        omega
      · simp only [holEl, holHd] at hf0
        rw [hf] at hf0
        cases hf0
    | succ m =>
      have hm1 : m ≤ l1.length := by
        simp only [List.length_cons] at hn1
        omega
      have hm2 : m ≤ l2.length := by
        simp only [List.length_cons] at hn2
        omega
      have htake' : List.Forall₂ (fun x y => f x y = true)
          (l1.take m) (l2.take m) := by
        simp only [List.take_succ_cons] at htake
        cases htake with
        | cons _ hrest => exact hrest
      have hdisj' : (m = l1.length ∧ m ≠ l2.length) ∨
          (m ≠ l1.length ∧ m = l2.length) ∨
          (m ≠ l1.length ∧ m ≠ l2.length ∧
            f (holEl m l1) (holEl m l2) = false) := by
        rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · left
          simp only [List.length_cons] at h1 h2
          exact ⟨Nat.succ.inj h1, fun h => h2 (congrArg Nat.succ h)⟩
        · right
          left
          simp only [List.length_cons] at h1 h2
          exact ⟨fun h => h1 (congrArg Nat.succ h), Nat.succ.inj h2⟩
        · right
          right
          simp only [List.length_cons] at h1 h2
          refine ⟨fun h => h1 (congrArg Nat.succ h),
            fun h => h2 (congrArg Nat.succ h), ?_⟩
          rw [holEl_cons_succ, holEl_cons_succ] at h3
          exact h3
      exact ih ⟨m, hm1, hm2, htake', hdisj'⟩

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "list_rel_thm0"
  (total_function_inhabitants := [α, β])]
theorem listRelThm0 {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Bool) :
    ∀ (l : List α) (l' : List β),
      List.Forall₂ (fun a b => f a b = true) l l' ↔
      ∀ n : Nat,
        ¬ (n ≤ l.length) ∨ ¬ (n ≤ l'.length) ∨
          ¬ List.Forall₂ (fun a b => f a b = true) (l.take n) (l'.take n) ∨
          ((n ≠ l.length ∨ n = l'.length) ∧
            (n = l.length ∨ n ≠ l'.length) ∧
            (n = l.length ∨ n = l'.length ∨ f (holEl n l) (holEl n l') = true)) := by
  intro l l'
  constructor
  · intro hrel n
    by_cases h1 : n ≤ l.length
    · by_cases h2 : n ≤ l'.length
      · by_cases h3 : List.Forall₂ (fun a b => f a b = true)
            (l.take n) (l'.take n)
        · right
          right
          right
          have hbad := listRelLem2 f l l' hrel
          have hnot1 : ¬ (n = l.length ∧ n ≠ l'.length) := by
            intro hd
            exact hbad ⟨n, h1, h2, h3, Or.inl hd⟩
          have hnot2 : ¬ (n ≠ l.length ∧ n = l'.length) := by
            intro hd
            exact hbad ⟨n, h1, h2, h3, Or.inr (Or.inl hd)⟩
          have hnot3 : ¬ (n ≠ l.length ∧ n ≠ l'.length ∧
              f (holEl n l) (holEl n l') = false) := by
            intro hd
            exact hbad ⟨n, h1, h2, h3, Or.inr (Or.inr hd)⟩
          refine ⟨?_, ?_, ?_⟩
          · by_cases hnl : n = l.length
            · right
              by_contra hne
              exact hnot1 ⟨hnl, hne⟩
            · left
              exact hnl
          · by_cases hnl : n = l.length
            · left
              exact hnl
            · right
              by_contra hne
              exact hnot2 ⟨hnl, hne⟩
          · by_cases hnl : n = l.length
            · left
              exact hnl
            · by_cases hnl' : n = l'.length
              · right
                left
                exact hnl'
              · right
                right
                cases hv : f (holEl n l) (holEl n l') with
                | false => exact absurd ⟨hnl, hnl', hv⟩ hnot3
                | true => rfl
        · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · intro hall
    by_contra hnot
    rcases listRelLem1 f l l' hnot with ⟨n, hn1, hn2, htake, hdisj⟩
    rcases hall n with hA | hB | hC | hrest
    · exact hA hn1
    · exact hB hn2
    · exact hC htake
    · rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, hf⟩
      · rcases hrest.1 with h | h
        · exact h h1
        · exact h2 h
      · rcases hrest.2.1 with h | h
        · exact h1 h
        · exact h h2
      · rcases hrest.2.2 with h | h | h
        · exact h1 h
        · exact h2 h
        · rw [hf] at h
          cases h

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "list_rel_thm"
  (total_function_inhabitants := [α, β])]
theorem listRelThm {α β : Type} [Nonempty α] [Nonempty β]
    (f : α → β → Bool) :
    ∀ (l : List α) (l' : List β),
      List.Forall₂ (fun a b => f a b = true) l l' ↔
      ∀ n : Nat,
        (n ≤ l.length ∧ n ≤ l'.length ∧
          List.Forall₂ (fun a b => f a b = true) (l.take n) (l'.take n) ∧
          (n ≠ l.length ∨ n ≠ l'.length)) →
          (n ≠ l.length ∧ n ≠ l'.length ∧
            f (holEl n l) (holEl n l') = true) := by
  intro l l'
  rw [listRelThm0 f l l']
  constructor
  · intro h n hn
    rcases hn with ⟨hle1, hle2, htake, hneqs⟩
    rcases h n with hA | hB | hC | hrest
    · exact absurd hle1 hA
    · exact absurd hle2 hB
    · exact absurd htake hC
    · rcases hrest with ⟨h1, h2, h3⟩
      rcases hneqs with hn1 | hn2
      · have hn2 : n ≠ l'.length := by
          rcases h2 with hS1 | hn2'
          · exact absurd hS1 hn1
          · exact hn2'
        refine ⟨hn1, hn2, ?_⟩
        rcases h3 with hS1 | hS2 | hf
        · exact absurd hS1 hn1
        · exact absurd hS2 hn2
        · exact hf
      · have hn1 : n ≠ l.length := by
          rcases h1 with hn1' | hS2
          · exact hn1'
          · exact absurd hS2 hn2
        refine ⟨hn1, hn2, ?_⟩
        rcases h3 with hS1 | hS2 | hf
        · exact absurd hS1 hn1
        · exact absurd hS2 hn2
        · exact hf
  · intro h n
    by_cases hA : n ≤ l.length
    · by_cases hB : n ≤ l'.length
      · by_cases hC : List.Forall₂ (fun a b => f a b = true)
            (l.take n) (l'.take n)
        · by_cases hneqs : n ≠ l.length ∨ n ≠ l'.length
          · have hconcl := h n ⟨hA, hB, hC, hneqs⟩
            rcases hconcl with ⟨hn1, hn2, hf⟩
            exact Or.inr (Or.inr (Or.inr
              ⟨Or.inl hn1, Or.inr hn2, Or.inr (Or.inr hf)⟩))
          · have hS1 : n = l.length := by
              by_contra hne
              exact hneqs (Or.inl hne)
            have hS2 : n = l'.length := by
              by_contra hne
              exact hneqs (Or.inr hne)
            exact Or.inr (Or.inr (Or.inr
              ⟨Or.inr hS2, Or.inl hS1, Or.inl hS1⟩))
        · exact Or.inr (Or.inr (Or.inl hC))
      · exact Or.inr (Or.inl hB)
    · exact Or.inl hA

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml" "TIMES_MIN"]
theorem timesMin (x y z : Nat) : x * min y z = min (x * y) (x * z) := by
  by_cases h : y ≤ z
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left x h)]
  · have h' : z ≤ y := Nat.le_of_not_le h
    rw [min_eq_right h', min_eq_right (Nat.mul_le_mul_left x h')]

theorem holFmapAsFiniteSupportParamWitness_fcardDisjointUnion_m1 {α β : Type}
    (m1 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m1) m1.finiteSupport = m1 := by
  cases m1
  rfl

theorem holFmapAsFiniteSupportParamWitness_fcardDisjointUnion_m2 {α β : Type}
    (m2 : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m2) m2.finiteSupport = m2 := by
  cases m2
  rfl

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "FCARD_DISJOINT_UNION"
  (fmap_as_finite_support_parameters := [m1, m2])]
theorem fcardDisjointUnion {α β : Type}
    (m1 : HolFiniteMapExact α β) (m2 : HolFiniteMapExact α β)
    (h : holDisjoint m1.domain m2.domain ∨ holDisjoint m2.domain m1.domain) :
    (m1.union m2).card = m1.card + m2.card := by
  rcases h with hd | hd
  · have hdisj : Disjoint m1.domain m2.domain :=
      Set.disjoint_iff_inter_eq_empty.mpr hd
    exact card_union_disjoint m1 m2 hdisj
  · have hdisj : Disjoint m2.domain m1.domain :=
      Set.disjoint_iff_inter_eq_empty.mpr hd
    have hpoint : ∀ key, m1.lookup key ≠ none → m2.lookup key ≠ none → False := by
      intro key hk1 hk2
      have hinter : key ∈ m2.domain ∩ m1.domain := ⟨hk2, hk1⟩
      have hempty : m2.domain ∩ m1.domain = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp hdisj
      rw [hempty] at hinter
      simp at hinter
    rw [union_comm m1 m2 hpoint]
    rw [card_union_disjoint m2 m1 hdisj]
    omega

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "CARD_DISJOINT_UNION"]
theorem cardDisjointUnion {α : Type} (s1 s2 : Set α)
    (hfin : s1.Finite ∧ s2.Finite)
    (hdisj : holDisjoint s1 s2 ∨ holDisjoint s2 s1) :
    (s1 ∪ s2).ncard = s1.ncard + s2.ncard := by
  rcases hdisj with hd | hd
  · have hdisj' : Disjoint s1 s2 := Set.disjoint_iff_inter_eq_empty.mpr hd
    exact Set.ncard_union_eq hdisj' hfin.1 hfin.2
  · have hdisj' : Disjoint s2 s1 := Set.disjoint_iff_inter_eq_empty.mpr hd
    rw [Set.union_comm]
    rw [Set.ncard_union_eq hdisj' hfin.2 hfin.1]
    omega

theorem holFmapAsFiniteSupportParamWitness_fcardDrestrict_m {α β : Type}
    (m : HolFiniteMapExact α β) :
    holFiniteMapofBroad (holFiniteMaptoBroadlookup m) m.finiteSupport = m := by
  cases m
  rfl

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "FCARD_DRESTRICT"
  (fmap_as_finite_support_parameters := [m])]
theorem fcardDrestrict {α β : Type} (m : HolFiniteMapExact α β) (s : Set α) :
    (drestrict m s).card = (m.domain ∩ s).ncard := by
  have hdom : (drestrict m s).domain = m.domain ∩ s := by
    ext k
    show (drestrict m s).lookup k ≠ none ↔ k ∈ m.domain ∩ s
    rw [flookupDrestrict]
    by_cases hk : k ∈ s
    · rw [ite_eq_left hk]
      simp [HolFiniteMapExact.domain, hk]
    · rw [ite_eq_right hk]
      simp [HolFiniteMapExact.domain, hk]
  rw [card, ← Set.ncard_eq_toFinset_card _ (drestrict m s).domain_finite, hdom]

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "DELETE_INTER2"]
theorem deleteInter2 {α : Type} (s t : Set α) (x : α) :
    t ∩ (s \ {x}) = (s ∩ t) \ {x} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hs, hx⟩
    exact ⟨⟨hs, ht⟩, hx⟩
  · rintro ⟨⟨hs, ht⟩, hx⟩
    exact ⟨ht, hs, hx⟩

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "POS_CARD_HAS_MEM"]
theorem posCardHasMem {α : Type} (s : Set α)
    (hfin : s.Finite) (hpos : 0 < s.ncard) : ∃ x, x ∈ s := by
  have hne : s.Nonempty := (Set.ncard_pos hfin).mp hpos
  rcases hne with ⟨x, hx⟩
  exact ⟨x, hx⟩

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "good_cmp_same"]
theorem goodCmpSame {κ : Type} (cmp : κ → κ → Ordering) (x : κ)
    (h : goodCmp cmp) : cmp x x = .eq :=
  h.1 x

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "good_cmp_eq_sym"]
theorem goodCmpEqSym {κ : Type} (cmp : κ → κ → Ordering) (x y : κ)
    (h : goodCmp cmp ∧ cmp x y = .eq) : cmp y x = .eq :=
  h.1.2.1 x y h.2

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "good_cmp_eq_trans"]
theorem goodCmpEqTrans {κ : Type} (cmp : κ → κ → Ordering) (x y z : κ)
    (h : goodCmp cmp ∧ cmp x y = .eq ∧ cmp y z = .eq) : cmp x z = .eq := by
  rcases h with ⟨hgood, hxy, hyz⟩
  exact hgood.2.2.2.2.2.1 x y z ⟨hxy, hyz⟩

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "good_cmp_greater_antisym"]
theorem goodCmpGreaterAntisym {κ : Type} (cmp : κ → κ → Ordering) (x y : κ)
    (h : goodCmp cmp ∧ cmp x y = .gt ∧ cmp y x = .gt) : False := by
  rcases h with ⟨hgood, hxy, hyx⟩
  have hlt : cmp y x = .lt := (hgood.2.2.1 x y).mp hxy
  rw [hyx] at hlt
  cases hlt

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "good_cmp_less_antisym"]
theorem goodCmpLessAntisym {κ : Type} (cmp : κ → κ → Ordering) (x y : κ)
    (h : goodCmp cmp ∧ cmp x y = .lt ∧ cmp y x = .lt) : False := by
  rcases h with ⟨hgood, hxy, hyx⟩
  have hgt : cmp y x = .gt := (hgood.2.2.1 y x).mpr hxy
  rw [hyx] at hgt
  cases hgt

@[hol "HOL/examples/data-structures/balanced_bst/balanced_mapScript.sml"
  "if_some_none_eq"]
theorem ifSomeNoneEq {α : Type} (b1 : Bool) (x1 : α) (b2 : Bool) (x2 : α) :
    (if b1 then some x1 else (none : Option α)) =
      (if b2 then some x2 else (none : Option α)) ↔
      (b1 = b2) ∧ (b1 = true ∧ b2 = true → x1 = x2) := by
  cases b1 with
  | false =>
    cases b2 with
    | false => simp
    | true => simp
  | true =>
    cases b2 with
    | false => simp
    | true => simp

end Flapjack.Misc.BalancedMap
