module

public import Flapjack.HolRef

@[expose] public section

/-! The polymorphic HOL bag carrier and basic union laws. -/
namespace Flapjack

/-- HOL bags are functions from elements to natural multiplicities. -/
@[hol "HOL/src/bag/bagScript.sml" "bag"]
abbrev Bag (α : Type) := α → Nat

/-- Membership of an element with at least a given multiplicity. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_INN"]
def bagInn {α : Type} (e : α) (n : Nat) (b : Bag α) : Prop := n ≤ b e

/-- Every multiplicity in the first bag is present in the second. -/
@[hol "HOL/src/bag/bagScript.sml" "SUB_BAG"]
def subBag {α : Type} (b₁ b₂ : Bag α) : Prop :=
  ∀ x n, bagInn x n b₁ → bagInn x n b₂

/-- An element belongs to a bag when its multiplicity is at least one. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_IN"]
def bagIn {α : Type} (e : α) (b : Bag α) : Prop := bagInn e 1 b

/-- The set of elements occurring in a bag. -/
@[hol "HOL/src/bag/bagScript.sml" "SET_OF_BAG"]
def setOfBag {α : Type} (b : Bag α) : α → Prop := fun x => bagIn x b

/-- Turn a set predicate into its characteristic bag. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_OF_SET"]
noncomputable def bagOfSet {α : Type} (P : α → Prop) : Bag α := by
  classical
  exact fun x => if P x then 1 else 0

/-- Every element has multiplicity at most one. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_ALL_DISTINCT"]
def bagAllDistinct {α : Type} (b : Bag α) : Prop := ∀ e, b e ≤ 1

/-- A sub-bag of an all-distinct bag is all-distinct. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_ALL_DISTINCT_SUB_BAG"]
theorem bagAllDistinct_subBag {α : Type} (s t : Bag α)
    (premises : subBag s t ∧ bagAllDistinct t) : bagAllDistinct s := by
  intro e
  exact Nat.le_trans (premises.1 e (s e) (Nat.le_refl _)) (premises.2 e)

/-- The constant-zero bag. -/
@[hol "HOL/src/bag/bagScript.sml" "EMPTY_BAG"]
def emptyBag {α : Type} : Bag α := fun _ => 0

/-- Bag union adds multiplicities pointwise. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_UNION"]
def bagUnion {α : Type} (left right : Bag α) : Bag α := fun x => left x + right x

/-- Insert one occurrence of an element into a HOL bag. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_INSERT"]
noncomputable def bagInsert {α : Type} (element : α) (bag : Bag α) : Bag α := by
  classical
  exact fun x => if x = element then bag element + 1 else bag x

@[hol "HOL/src/bag/bagScript.sml" "BAG_INSERT_commutes"]
theorem bagInsertCommutes {α : Type} (b : Bag α) (e1 e2 : α) :
    bagInsert e1 (bagInsert e2 b) = bagInsert e2 (bagInsert e1 b) := by
  classical
  funext x
  by_cases h1 : x = e1 <;> by_cases h2 : x = e2 <;>
    simp_all [bagInsert, Nat.add_comm, Nat.add_left_comm]

/-- A finite bag belongs to every collection closed under insertion. -/
@[hol "HOL/src/bag/bagScript.sml" "FINITE_BAG"]
def finiteBag {α : Type} (bag : Bag α) : Prop :=
  ∀ P : Bag α → Prop, P emptyBag ∧ (∀ b, P b → ∀ e, P (bagInsert e b)) → P bag

/-- The empty bag is finite. -/
@[hol "HOL/src/bag/bagScript.sml" "FINITE_EMPTY_BAG"]
theorem finiteEmptyBag {α : Type} : finiteBag (emptyBag : Bag α) := by
  intro P h
  exact h.1

/-- Inserting an element preserves bag finiteness. -/
@[hol "HOL/src/bag/bagScript.sml" "FINITE_BAG_INSERT" 1262]
theorem finiteBagInsert {α : Type} (b : Bag α) (h : finiteBag b) :
    ∀ e, finiteBag (bagInsert e b) := by
  intro e P hP
  exact hP.2 b (h P hP) e

private theorem bagUnion_insert_left {α : Type} (e : α) (a b : Bag α) :
    bagUnion (bagInsert e a) b = bagInsert e (bagUnion a b) := by
  classical
  funext x
  by_cases h : x = e <;> simp [bagUnion, bagInsert, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[hol "HOL/src/bag/bagScript.sml" "BAG_UNION_INSERT"]
theorem bagUnionInsert {α : Type} (e : α) (b1 b2 : Bag α) :
    bagUnion (bagInsert e b1) b2 = bagInsert e (bagUnion b1 b2) ∧
    bagUnion b1 (bagInsert e b2) = bagInsert e (bagUnion b1 b2) := by
  refine ⟨bagUnion_insert_left e b1 b2, ?_⟩
  classical
  funext x
  by_cases h : x = e <;> simp [bagUnion, bagInsert, h, Nat.add_assoc]

/-- The union of two finite bags is finite. -/
@[hol "HOL/src/bag/bagScript.sml" "FINITE_BAG_UNION_1"]
theorem finiteBagUnion {α : Type} (a : Bag α) (ha : finiteBag a)
    (b : Bag α) (hb : finiteBag b) : finiteBag (bagUnion a b) := by
  apply ha (fun x => finiteBag (bagUnion x b))
  constructor
  · have eq : bagUnion emptyBag b = b := by
      funext x
      simp [bagUnion, emptyBag]
    rw [eq]
    exact hb
  · intro x hx e
    rw [bagUnion_insert_left]
    exact finiteBagInsert _ hx e

/-- The two union identities and the characterization of empty unions.
The three conjuncts have independently quantified element types, as in HOL. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_UNION_EMPTY"]
theorem bagUnion_empty {α β γ : Type} :
    (∀ b : Bag α, bagUnion b emptyBag = b) ∧
    (∀ b : Bag β, bagUnion emptyBag b = b) ∧
    (∀ b₁ b₂ : Bag γ, bagUnion b₁ b₂ = emptyBag ↔ b₁ = emptyBag ∧ b₂ = emptyBag) := by
  simp [bagUnion, emptyBag, funext_iff, Nat.add_eq_zero_iff, forall_and]

/-- Projection of the right-identity conjunct for a single bag. -/
theorem bagUnion_empty_right {α : Type} (b : Bag α) : bagUnion b emptyBag = b :=
  (bagUnion_empty (α := α) (β := α) (γ := α)).1 b

/-- Projection of the left-identity conjunct for a single bag. -/
theorem bagUnion_empty_left {α : Type} (b : Bag α) : bagUnion emptyBag b = b :=
  (bagUnion_empty (α := α) (β := α) (γ := α)).2.1 b

/-- HOL `BAG_DISJOINT`: two bags are disjoint when no element occurs in both.
    HOL writes `DISJOINT (SET_OF_BAG b1) (SET_OF_BAG b2)`; `DISJOINT s t` and
    `SET_OF_BAG b x = BAG_IN x b` are reviewed definitions, unfolded here. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT"]
def bagDisjoint {α : Type} (b₁ b₂ : Bag α) : Prop :=
  ∀ x, ¬ (bagIn x b₁ ∧ bagIn x b₂)

/-- The union of two bags is all-distinct exactly when both are all-distinct
    and they are disjoint. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_ALL_DISTINCT_BAG_UNION"]
theorem bagAllDistinctBagUnion {α : Type} (b₁ b₂ : Bag α) :
    bagAllDistinct (bagUnion b₁ b₂) ↔
      (bagAllDistinct b₁ ∧ bagAllDistinct b₂ ∧ bagDisjoint b₁ b₂) := by
  simp only [bagAllDistinct, bagUnion, bagDisjoint, bagIn, bagInn]
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e hboth => ?_⟩
    · have := h e
      omega
    · have := h e
      omega
    · obtain ⟨a, b⟩ := hboth
      have := h e
      omega
  · rintro ⟨h1, h2, hd⟩ e
    have h1e := h1 e
    have h2e := h2 e
    by_cases hb : b₁ e = 0
    · rw [hb]
      omega
    · by_cases hc : b₂ e = 0
      · rw [hc]
        omega
      · exfalso
        have hge1 : 1 ≤ b₁ e := by omega
        have hge2 : 1 ≤ b₂ e := by omega
        exact hd e ⟨hge1, hge2⟩

/-- Bag disjointness is symmetric. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_SYM"]
theorem bagDisjoint_sym {α : Type} (b₁ b₂ : Bag α) :
    bagDisjoint b₁ b₂ ↔ bagDisjoint b₂ b₁ := by
  simp only [bagDisjoint]
  exact ⟨fun h x hc => h x hc.symm, fun h x hc => h x hc.symm⟩

/-- A bag is disjoint from a union exactly when it is disjoint from both
    parts. -/
private theorem bagDisjoint_union {α : Type} (b x y : Bag α) :
    bagDisjoint b (bagUnion x y) ↔ bagDisjoint b x ∧ bagDisjoint b y := by
  simp only [bagDisjoint, bagUnion, bagIn, bagInn]
  constructor
  · intro h
    constructor
    · intro e hc
      exact h e ⟨hc.1, by omega⟩
    · intro e hc
      exact h e ⟨hc.1, by omega⟩
  · rintro ⟨hx, hy⟩ e hc
    by_cases hx0 : x e = 0
    · exact hy e ⟨hc.1, by omega⟩
    · exact hx e ⟨hc.1, by omega⟩

/-- HOL `BAG_DISJOINT_BAG_IN`: disjointness as the element-wise disjunction of
    non-membership. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_BAG_IN"]
theorem bagDisjoint_bagIn {α : Type} (b₁ b₂ : Bag α) :
    bagDisjoint b₁ b₂ ↔ ∀ e, ¬ bagIn e b₁ ∨ ¬ bagIn e b₂ := by
  simp only [bagDisjoint]
  constructor
  · intro h e
    by_cases h1 : bagIn e b₁
    · right
      intro h2
      exact h e ⟨h1, h2⟩
    · left
      exact h1
  · intro h e hc
    rcases h e with h1 | h2
    · exact h1 hc.1
    · exact h2 hc.2

/-- HOL `BAG_DIFF`: pointwise multiplicity subtraction. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DIFF"]
def bagDiff {α : Type} (b₁ b₂ : Bag α) : Bag α := fun x => b₁ x - b₂ x

/-- The empty bag is disjoint from every bag on both sides. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_EMPTY"]
theorem bagDisjoint_empty {α : Type} (b : Bag α) :
    bagDisjoint b emptyBag ∧ bagDisjoint emptyBag b := by
  simp [bagDisjoint, bagIn, bagInn, emptyBag]

/-- Two bags and their mutual differences are disjoint. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_DIFF"]
theorem bagDisjoint_bagDiff {α : Type} (b₁ b₂ : Bag α) :
    bagDisjoint (bagDiff b₁ b₂) (bagDiff b₂ b₁) := by
  intro x hc
  simp only [bagDiff, bagIn, bagInn] at hc
  omega

/-- HOL `BAG_IN_BAG_INSERT`: membership in an inserted bag is the inserted
    element or membership in the original bag. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_IN_BAG_INSERT"]
theorem bagIn_bagInsert {α : Type} (b : Bag α) (e₁ e₂ : α) :
    bagIn e₁ (bagInsert e₂ b) ↔ (e₁ = e₂ ∨ bagIn e₁ b) := by
  by_cases h : e₁ = e₂
  · subst h
    simp [bagIn, bagInn, bagInsert]
  · simp [bagIn, bagInn, bagInsert, h]

/-- HOL `BAG_DISJOINT_BAG_INSERT`: disjointness from an inserted bag on either
    side. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_BAG_INSERT"]
theorem bagDisjoint_bagInsert {α β : Type} :
    (∀ (b₁ b₂ : Bag α) (e₁ : α),
      bagDisjoint (bagInsert e₁ b₁) b₂ ↔ ¬ bagIn e₁ b₂ ∧ bagDisjoint b₁ b₂) ∧
    (∀ (b₁ b₂ : Bag β) (e₂ : β),
      bagDisjoint b₁ (bagInsert e₂ b₂) ↔ ¬ bagIn e₂ b₁ ∧ bagDisjoint b₁ b₂) := by
  constructor
  · intro b₁ b₂ e₁
    constructor
    · intro h
      constructor
      · intro hb
        have h' := h e₁
        rw [bagIn_bagInsert] at h'
        exact h' ⟨Or.inl rfl, hb⟩
      · intro x hc
        have h' := h x
        rw [bagIn_bagInsert] at h'
        exact h' ⟨Or.inr hc.1, hc.2⟩
    · rintro ⟨hne, hd⟩ x hc
      rw [bagIn_bagInsert] at hc
      rcases hc.1 with rfl | h1
      · exact hne hc.2
      · exact hd x ⟨h1, hc.2⟩
  · intro b₁ b₂ e₂
    constructor
    · intro h
      constructor
      · intro hb
        have h' := h e₂
        rw [bagIn_bagInsert] at h'
        exact h' ⟨hb, Or.inl rfl⟩
      · intro x hc
        have h' := h x
        rw [bagIn_bagInsert] at h'
        exact h' ⟨hc.1, Or.inr hc.2⟩
    · rintro ⟨hne, hd⟩ x hc
      rw [bagIn_bagInsert] at hc
      rcases hc.2 with rfl | h2
      · exact hne hc.1
      · exact hd x ⟨hc.1, h2⟩

/-- HOL `BAG_DISJOINT_BAG_UNION`: a bag is disjoint from a union on either
    side exactly when it is disjoint from both parts. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_BAG_UNION"]
theorem bagDisjoint_bagUnion {α : Type} (b₁ b₂ b₃ : Bag α) :
    (bagDisjoint b₁ (bagUnion b₂ b₃) ↔
      bagDisjoint b₁ b₂ ∧ bagDisjoint b₁ b₃) ∧
    (bagDisjoint (bagUnion b₁ b₂) b₃ ↔
      bagDisjoint b₁ b₃ ∧ bagDisjoint b₂ b₃) := by
  refine ⟨bagDisjoint_union b₁ b₂ b₃, ?_⟩
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (bagDisjoint_union b₃ b₁ b₂).mp ((bagDisjoint_sym _ _).mp h)
    exact ⟨(bagDisjoint_sym _ _).mp h1, (bagDisjoint_sym _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact (bagDisjoint_sym _ _).mpr
      ((bagDisjoint_union b₃ b₁ b₂).mpr
        ⟨(bagDisjoint_sym _ _).mpr h1, (bagDisjoint_sym _ _).mpr h2⟩)

/-- Disjointness from a right fold of unions: the folded bag is disjoint from
    `b₁` exactly when every bag in `b₀ :: ls` is. -/
@[hol "HOL/src/bag/bagScript.sml" "BAG_DISJOINT_FOLDR_BAG_UNION"]
theorem bagDisjoint_foldrBagUnion {α : Type} (ls : List (Bag α)) (b₀ b₁ : Bag α) :
    bagDisjoint b₁ (ls.foldr bagUnion b₀) ↔
      ∀ x ∈ b₀ :: ls, bagDisjoint b₁ x := by
  induction ls with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldr_cons, bagDisjoint_union, ih, List.forall_mem_cons]
    exact ⟨fun ⟨hb, h0, ht⟩ => ⟨h0, hb, ht⟩,
      fun ⟨h0, hb, ht⟩ => ⟨hb, h0, ht⟩⟩

/-- Decompose the index-form condition at a cons: the head's disjointness
    from the initial bag and from every later bag, plus the tail condition. -/
private theorem foldrIndex_cons {α : Type} (h : Bag α) (t : List (Bag α)) (b₀ : Bag α) :
    ((∀ n, n < (h :: t).length →
        bagDisjoint ((h :: t)[n]!) b₀ ∧ bagAllDistinct ((h :: t)[n]!) ∧
          ∀ m, m < n → bagDisjoint ((h :: t)[n]!) ((h :: t)[m]!)) ↔
      (bagDisjoint h b₀ ∧ bagAllDistinct h ∧
        (∀ x ∈ t, bagDisjoint h x) ∧
        ∀ n, n < t.length →
          bagDisjoint (t[n]!) b₀ ∧ bagAllDistinct (t[n]!) ∧
            ∀ m, m < n → bagDisjoint (t[n]!) (t[m]!))) := by
  rw [List.length_cons]
  constructor
  · intro H
    have h0 := H 0 (by omega)
    simp only [List.getElem!_cons_zero] at h0
    obtain ⟨hb, hall, -⟩ := h0
    refine ⟨hb, hall, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      have hget : t[k]! = t[k] := by simp [List.getElem?_eq_getElem hk]
      have hstep := (H (k + 1) (by omega)).2.2 0 (by omega)
      simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at hstep
      rw [hget, hkx] at hstep
      exact (bagDisjoint_sym _ _).mp hstep
    · intro n hn
      have hstep := H (n + 1) (by omega)
      simp only [List.getElem!_cons_succ] at hstep
      refine ⟨hstep.1, hstep.2.1, ?_⟩
      intro m hm
      have hm' := hstep.2.2 (m + 1) (by omega)
      simp only [List.getElem!_cons_succ] at hm'
      exact hm'
  · rintro ⟨hb0, hall, hx, H⟩ n hn
    cases n with
    | zero =>
      simp only [List.getElem!_cons_zero]
      exact ⟨hb0, hall, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
    | succ k =>
      have hk : k < t.length := by omega
      have hget : t[k]! = t[k] := by simp [List.getElem?_eq_getElem hk]
      have hkQ := H k hk
      simp only [List.getElem!_cons_succ]
      refine ⟨hkQ.1, hkQ.2.1, ?_⟩
      intro m hm
      cases m with
      | zero =>
        simp only [List.getElem!_cons_zero]
        rw [hget]
        exact (bagDisjoint_sym _ _).mpr (hx (t[k]) (List.getElem_mem hk))
      | succ j =>
        have hj := hkQ.2.2 j (by omega)
        simp only [List.getElem!_cons_succ]
        exact hj

/-- HOL `BAG_ALL_DISTINCT_FOLDR_BAG_UNION`: a right fold of bag unions is
    all-distinct exactly when the initial bag and every listed bag are
    all-distinct and pairwise disjoint. -/
@[hol "cakeml/misc/miscScript.sml" "BAG_ALL_DISTINCT_FOLDR_BAG_UNION"]
theorem bagAllDistinct_foldrBagUnion {α : Type} (ls : List (Bag α)) (b₀ : Bag α) :
    bagAllDistinct (ls.foldr bagUnion b₀) ↔
      (bagAllDistinct b₀ ∧
        ∀ n, n < ls.length →
          bagDisjoint (ls[n]!) b₀ ∧ bagAllDistinct (ls[n]!) ∧
            ∀ m, m < n → bagDisjoint (ls[n]!) (ls[m]!)) := by
  induction ls with
  | nil => simp
  | cons h t ih =>
    rw [List.foldr_cons, bagAllDistinctBagUnion, ih, bagDisjoint_foldrBagUnion,
      List.forall_mem_cons, foldrIndex_cons]
    simp only [and_assoc, and_left_comm, and_comm]


end Flapjack
