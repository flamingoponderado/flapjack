module

public import Flapjack.HolRef
public import Mathlib.Data.Set.Basic
public import Flapjack.Misc.Location.Merge
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Counterpart for the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

Only the pair and list helpers that need no PEG machinery are ported here; the
`peg`/`ptree` statements of that script wait on the remaining pegComplete
prerequisites. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location

/-- HOL types are always inhabited; this instance lets the reviewed `holLast`
    stand for HOL's total `LAST` on spans. -/
instance : Nonempty Locs := ⟨.locs .unknownPt .unknownPt⟩

/-- Original `ALL_FST_NEQ`: a pair never equals `(x, y)` for any `y` exactly
    when its first component differs from `x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "ALL_FST_NEQ"]
theorem allFstNeq {α β : Type} (p : α × β) (x : α) :
    (∀ y, p ≠ (x, y)) ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NEQ`: the first component differs from `x` exactly when the
    pair is `(x0, y)` with `x0 ≠ x`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NEQ"]
theorem fstNeq {α β : Type} (p : α × β) (x : α) :
    p.1 ≠ x ↔ ∃ x0 y, p = (x0, y) ∧ x0 ≠ x := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `MAP_EQ_CONS` (source-local): a mapped list is a cons exactly when
    the source is a cons with matching head and mapped tail. This is HOL's
    `MAP_EQ_CONS` restated over the same variable order. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "MAP_EQ_CONS"]
theorem mapEqCons {α β : Type} (f : α → β) (l : List α) (h : β) (t : List β) :
    List.map f l = h :: t ↔ ∃ h0 t0, l = h0 :: t0 ∧ f h0 = h ∧ List.map f t0 = t :=
  List.map_eq_cons_iff

/-- Original `elim_disjineq` (source-local): a disjunction with an inequality is
    the implication from equality. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_disjineq"]
theorem elimDisjIneq {α : Type} (p : Prop) (x y : α) :
    (p ∨ x ≠ y) ↔ (x = y → p) := by
  by_cases h : x = y
  · simp [h]
  · simp [h]

/-- Original `FST_EQ`: a pair's first component equals `x` exactly when the pair
    is `(x, y)` for some `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_EQ"]
theorem fstEq {α β : Type} (p : α × β) (x : α) :
    p.1 = x ↔ ∃ y, p = (x, y) := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_IN`: membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_IN"]
theorem fstIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∈ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∈ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `FST_NOTIN`: non-membership of a pair's first component. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FST_NOTIN"]
theorem fstNotIn {α β : Type} (p : α × β) (s : Set α) :
    p.1 ∉ s ↔ ∃ tk l, p = (tk, l) ∧ tk ∉ s := by
  obtain ⟨p1, p2⟩ := p
  simp

/-- Original `disjImpI` (source-local): a disjunction with a negated left side is
    the implication. HOL's bool formulas are rendered as Lean Props. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "disjImpI"]
theorem disjImpI (p q : Prop) : (¬p ∨ q) ↔ (p → q) := by
  constructor
  · intro h hp
    cases h with
    | inl hn => exact absurd hp hn
    | inr hq => exact hq
  · intro h
    by_cases hp : p
    · exact Or.inr (h hp)
    · exact Or.inl hp

/-- Original `elim_det` (source-local): a predicate that holds exactly at `y`
    holds at `y`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "elim_det"]
theorem elimDet {α : Type} (P : α → Prop) (y : α) (h : ∀ x, P x ↔ x = y) : P y := by
  rw [h y]

/-- Original `pmap_EQ`: the pair map `f ## g` inverts on components. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "pmap_EQ"]
theorem pmapEq {α β γ δ : Type} (x : γ) (y : δ) (f : α → γ) (g : β → δ)
    (p : α × β) :
    (x, y) = Prod.map f g p ↔ ∃ x0 y0, p = (x0, y0) ∧ x = f x0 ∧ y = g y0 := by
  obtain ⟨p1, p2⟩ := p
  simp only [Prod.map]
  constructor
  · intro h
    injection h with hx hy
    exact ⟨p1, p2, rfl, hx, hy⟩
  · rintro ⟨x0, y0, h1, hx, hy⟩
    cases h1
    exact Prod.ext hx hy

/-- Original `leftLoc_def` (source-local definition): the left endpoint of a
    span. HOL defines it with a wildcard; the Lean equation quantifies both
    endpoints so the statement is the same universal equation. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftLoc_def"]
def leftLoc : Locs → Locn
  | .locs l1 _ => l1

/-- Original `rightLoc_def` (source-local definition): the right endpoint of a
    span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "rightLoc_def"]
def rightLoc : Locs → Locn
  | .locs _ l2 => l2

/-- Original `merge_locs_LR`: a span merge keeps the left endpoint of the first
    span and the right endpoint of the second. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "merge_locs_LR"]
theorem mergeLocsLR (l1 l2 : Locs) :
    mergeLocs l1 l2 = .locs (leftLoc l1) (rightLoc l2) := by
  cases l1 with
  | locs a b =>
    cases l2 with
    | locs c d => rfl

/-- Original `leftLoc_merge_locs`: merging does not change the left endpoint. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "leftLoc_merge_locs"]
theorem leftLoc_mergeLocs (l1 l2 : Locs) :
    leftLoc (mergeLocs l1 l2) = leftLoc l1 := by
  rw [mergeLocsLR]
  cases l1 with
  | locs a b => rfl

/-- Original `rightLoc_merge_locs`: merging does not change the right endpoint
    of the second span. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "rightLoc_merge_locs"]
theorem rightLoc_mergeLocs (l1 l2 : Locs) :
    rightLoc (mergeLocs l1 l2) = rightLoc l2 := by
  rw [mergeLocsLR]
  cases l2 with
  | locs c d => rfl

/-- Original `list_case_lemma` (source-local): a singleton list equals a case
    split on a list exactly when the list is a cons and the singleton matches the
    branch. HOL's `HD`/`TL` are rendered by the reviewed `holHd` (needs the
    `Nonempty` instance standing for HOL's always-inhabited types) and `List.tail`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "list_case_lemma"
  (total_function_inhabitants := [α])]
theorem listCaseLemma {α : Type} [Nonempty α] (x : α) (a : List α)
    (f : α → List α → List α) :
    ([x] = match a with | [] => [] | h :: t => f h t) ↔
      a ≠ [] ∧ [x] = f (holHd a) a.tail := by
  cases a with
  | nil => simp
  | cons h t => simp [holHd]

/-- Original `option_case_eq` (source-local): an option case split equals `v`
    exactly on the matching branch. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "option_case_eq"]
theorem optionCaseEq {α β : Type} (optv : Option α) (n v : β) (sf : α → β) :
    (Option.casesOn optv n sf = v) ↔
      (optv = none ∧ n = v) ∨ ∃ v0, optv = some v0 ∧ sf v0 = v := by
  cases optv with
  | none => simp
  | some a => simp

/-- Original `merge_list_locs_HDLAST`: merging a nonempty list of spans equals
    merging the head with the last span. HOL's `LAST` is rendered by the reviewed
    `holLast`, which needs the `Nonempty Locs` instance above. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "merge_list_locs_HDLAST"]
theorem mergeListLocsHDLAST :
    ∀ (t : List Locs) (h : Locs),
      mergeListLocs (h :: t) = mergeLocs h (holLast (h :: t)) := by
  intro t
  induction t with
  | nil =>
    intro h
    simp [mergeListLocs, holLast, mergeLocs]
  | cons y ys ih =>
    intro h
    cases ys with
    | nil =>
      simp [mergeListLocs, holLast]
    | cons z zs =>
      simp only [mergeListLocs]
      rw [ih h]
      rw [holLastCons.2 h z zs, holLastCons.2 h y (z :: zs), holLastCons.2 y z zs]

/-- Original `FLAT_EQ_CONS` (source-local): a flattened list of lists is a cons
    exactly when the list is a prefix of empty lists, then a list starting with
    the head, then a suffix whose flattening is the tail. HOL's `FLAT` is
    rendered by `List.flatten` and `EVERY ((=) [])` by `List.all`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "FLAT_EQ_CONS"]
theorem flatEqCons {α : Type} :
    ∀ (ll : List (List α)) (h : α) (t : List α),
      List.flatten ll = h :: t ↔
        ∃ p t0 s, ll = p ++ [h :: t0] ++ s ∧ p.all (fun l => l = []) = true ∧
          List.flatten (t0 :: s) = t := by
  intro ll
  induction ll with
  | nil =>
    intro h t
    simp
  | cons l0 ll' ih =>
    intro h t
    rw [List.flatten_cons]
    constructor
    · intro hf
      cases l0 with
      | nil =>
        simp only [List.nil_append] at hf
        obtain ⟨p, t0, s, hll, hp, hfl⟩ := ih h t |>.mp hf
        exact ⟨[] :: p, t0, s, by simp [hll], by simp [hp], hfl⟩
      | cons a l0' =>
        simp only [List.cons_append, List.cons.injEq] at hf
        obtain ⟨ha, ht⟩ := hf
        have hcons : (a :: l0') :: ll' = [] ++ [h :: l0'] ++ ll' := by
          rw [ha]
          simp
        have hfl : List.flatten (l0' :: ll') = t := by
          rw [← ht]
          rfl
        exact ⟨[], l0', ll', hcons, by simp, hfl⟩
    · rintro ⟨p, t0, s, hll, hp, hfl⟩
      cases p with
      | nil =>
        simp only [List.nil_append] at hll hp
        injection hll with hl0 hrest
        subst hl0 hrest
        rw [← hfl]
        rfl
      | cons q p' =>
        simp only [List.cons_append, List.all_cons, Bool.and_eq_true] at hll hp
        injection hll with hl0 hrest
        have hqnil : q = [] := by simpa using hp.1
        subst hl0 hrest
        rw [hqnil]
        simp only [List.nil_append]
        exact ih h t |>.mpr ⟨p', t0, s, rfl, hp.2, hfl⟩

end Flapjack.CakeParser
