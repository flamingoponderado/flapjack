module

public import Flapjack.SemanticPrimitivesHOL.PatternMatch

@[expose] public section

/-! The exact type-error characterisation of every `pmatch` clause.

HOL's `evaluatePropsTheory` states one conjunction covering all eight `pmatch`/
`pmatch_list` clauses (evaluatePropsScript 1120-1153). The private lemmas below
prove each clause; the tagged theorem conjoins them. -/
namespace Flapjack.EvaluateProps
open Flapjack.SemanticPrimitivesHOL Flapjack.AstHOL Flapjack.NamespaceHOL

set_option maxHeartbeats 400000

private theorem pmatchEQ_any (envC : Namespace ModN ConN (Nat × Stamp)) (store : Store Value)
    (value : Value) (acc : List (VarN × Value)) :
    (pmatch envC store .pany value acc ≠ .typeError ↔ True) := by
  simp [pmatch]

private theorem pmatchEQ_var (envC : Namespace ModN ConN (Nat × Stamp)) (store : Store Value)
    (value : Value) (acc : List (VarN × Value)) (n : VarN) :
    (pmatch envC store (.pvar n) value acc ≠ .typeError ↔ True) := by
  simp [pmatch]

private theorem pmatchEQ_con_some (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (value : Value) (acc : List (VarN × Value))
    (name : Ident ModN ConN) (xs : List Pat) :
    (pmatch envC store (.pcon (some name) xs) value acc ≠ .typeError ↔
      ∃ (ys : List Value) (t : Stamp) (l : Nat) (stamp : Stamp),
        value = .conv (some t) ys ∧ nsLookup envC name = some (l, stamp) ∧
        xs.length = l ∧ sameType stamp t = true ∧
        (t = stamp → l = ys.length ∧ pmatchList envC store xs ys acc ≠ .typeError)) := by
  cases value with
  | litv l => simp [pmatch]
  | conv so ys =>
    cases so with
    | none => simp [pmatch]
    | some t =>
      cases hl : nsLookup envC name with
      | none => simp [pmatch, hl]
      | some p =>
        obtain ⟨l, stamp⟩ := p
        simp only [pmatch, hl]
        constructor
        · intro h
          by_cases hst : sameType stamp t = true
          · by_cases hlen : xs.length = l
            · by_cases hctor : sameCtor stamp t = true
              · by_cases hylen : ys.length = l
                · refine ⟨ys, t, l, stamp, rfl, rfl, hlen, hst, ?_⟩
                  intro _
                  exact ⟨hylen.symm, by simpa [hst, hlen, hctor, hylen] using h⟩
                · simp [hst, hlen, hctor, hylen] at h
              · refine ⟨ys, t, l, stamp, rfl, rfl, hlen, hst, ?_⟩
                intro hts
                exact absurd (by simpa [sameCtor] using hts.symm) hctor
            · simp [hst, hlen] at h
          · simp [hst] at h
        · intro h
          obtain ⟨ys', t', l', stamp', hval, hns, hlen', hst', hrest⟩ := h
          cases hval
          simp only [Option.some.injEq] at hns
          obtain ⟨rfl, rfl⟩ := hns
          by_cases hctor : sameCtor stamp t = true
          · have hts : stamp = t := by simpa [sameCtor] using hctor
            have h1 := (hrest hts.symm).1
            have h2 := (hrest hts.symm).2
            simpa [hst', hlen', hctor, h1] using h2
          · simp [hst', hlen', hctor]
  | closure _ _ _ => simp [pmatch]
  | recclosure _ _ _ => simp [pmatch]
  | loc _ _ => simp [pmatch]
  | vectorv _ => simp [pmatch]
  | env _ _ => simp [pmatch]

private theorem pmatchEQ_con_none (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (value : Value) (acc : List (VarN × Value)) (xs : List Pat) :
    (pmatch envC store (.pcon none xs) value acc ≠ .typeError ↔
      ∃ ys : List Value, value = .conv none ys ∧ xs.length = ys.length ∧
        pmatchList envC store xs ys acc ≠ .typeError) := by
  cases value with
  | litv l => simp [pmatch]
  | conv so ys =>
    cases so with
    | none =>
      simp only [pmatch]
      by_cases hlen : xs.length = ys.length
      · simp only [hlen, beq_iff_eq, ite_true, ne_eq]
        constructor
        · intro h
          exact ⟨ys, rfl, rfl, h⟩
        · intro h
          obtain ⟨ys', hval, hlen', hpl⟩ := h
          cases hval
          exact hpl
      · simp only [hlen, beq_iff_eq, ite_false, ne_eq]
        constructor
        · intro h
          exact absurd h (by simp)
        · intro h
          obtain ⟨ys', hval, hlen', hpl⟩ := h
          cases hval
          exact absurd hlen' hlen
    | some t => simp [pmatch]
  | closure _ _ _ => simp [pmatch]
  | recclosure _ _ _ => simp [pmatch]
  | loc _ _ => simp [pmatch]
  | vectorv _ => simp [pmatch]
  | env _ _ => simp [pmatch]

private theorem pmatchEQ_nil_nil (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (acc : List (VarN × Value)) :
    (pmatchList envC store [] [] acc ≠ .typeError ↔ True) := by
  simp [pmatchList]

private theorem pmatchEQ_nil_cons (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (value : Value) (vs : List Value) (acc : List (VarN × Value)) :
    (pmatchList envC store [] (value :: vs) acc ≠ .typeError ↔ False) := by
  simp [pmatchList]

private theorem pmatchEQ_cons_nil (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (p : Pat) (ps : List Pat) (acc : List (VarN × Value)) :
    (pmatchList envC store (p :: ps) [] acc ≠ .typeError ↔ False) := by
  simp [pmatchList]

private theorem pmatchEQ_cons_cons (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (p : Pat) (ps : List Pat) (value : Value) (vs : List Value)
    (acc : List (VarN × Value)) :
    (pmatchList envC store (p :: ps) (value :: vs) acc ≠ .typeError ↔
      pmatch envC store p value acc ≠ .typeError ∧
      (pmatch envC store p value acc = .noMatch →
        pmatchList envC store ps vs acc ≠ .typeError) ∧
      ∀ (a : List (VarN × Value)), pmatch envC store p value acc = .match a →
        pmatchList envC store ps vs a ≠ .typeError) := by
  simp only [pmatchList]
  cases h : pmatch envC store p value acc with
  | noMatch =>
    cases hpl : pmatchList envC store ps vs acc with
    | typeError =>
      constructor
      · intro hc
        exact absurd rfl hc
      · intro hc
        exact hc.2.1 rfl
    | noMatch => simp
    | «match» e => simp
  | typeError =>
    constructor
    · intro hc
      exact absurd rfl hc
    · intro hc
      exact absurd rfl hc.1
  | «match» env' =>
    constructor
    · intro hpl
      refine ⟨by simp, by simp, ?_⟩
      intro a ha
      cases ha
      exact hpl
    · intro hc
      exact hc.2.2 env' rfl

/-- HOL's `pmatch_not_type_error_EQ` (evaluatePropsScript 1120-1153): the exact
type-error characterisation of every `pmatch`/`pmatch_list` clause. The
vacuous HOL binder `∀(a :α)` of the `No_match` conjunct (a fresh type variable
for an unused binder) is omitted, as it is equivalent to the bare implication
over HOL's inhabited types; the `Match a` conjunct keeps its binder. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "pmatch_not_type_error_EQ"]
theorem pmatchNotTypeErrorEQ (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (value : Value) (acc : List (VarN × Value)) (n : VarN)
    (name : Ident ModN ConN) (xs : List Pat) (vs : List Value) (p : Pat) (ps : List Pat) :
    (pmatch envC store .pany value acc ≠ .typeError ↔ True) ∧
    (pmatch envC store (.pvar n) value acc ≠ .typeError ↔ True) ∧
    (pmatch envC store (.pcon (some name) xs) value acc ≠ .typeError ↔
      ∃ (ys : List Value) (t : Stamp) (l : Nat) (stamp : Stamp),
        value = .conv (some t) ys ∧ nsLookup envC name = some (l, stamp) ∧
        xs.length = l ∧ sameType stamp t = true ∧
        (t = stamp → l = ys.length ∧
          pmatchList envC store xs ys acc ≠ .typeError)) ∧
    (pmatch envC store (.pcon none xs) value acc ≠ .typeError ↔
      ∃ ys : List Value, value = .conv none ys ∧ xs.length = ys.length ∧
        pmatchList envC store xs ys acc ≠ .typeError) ∧
    (pmatchList envC store [] [] acc ≠ .typeError ↔ True) ∧
    (pmatchList envC store [] (value :: vs) acc ≠ .typeError ↔ False) ∧
    (pmatchList envC store (p :: ps) [] acc ≠ .typeError ↔ False) ∧
    (pmatchList envC store (p :: ps) (value :: vs) acc ≠ .typeError ↔
      pmatch envC store p value acc ≠ .typeError ∧
      (pmatch envC store p value acc = .noMatch →
        pmatchList envC store ps vs acc ≠ .typeError) ∧
      ∀ (a : List (VarN × Value)), pmatch envC store p value acc = .match a →
        pmatchList envC store ps vs a ≠ .typeError) :=
  ⟨pmatchEQ_any envC store value acc, pmatchEQ_var envC store value acc n,
    pmatchEQ_con_some envC store value acc name xs,
    pmatchEQ_con_none envC store value acc xs, pmatchEQ_nil_nil envC store acc,
    pmatchEQ_nil_cons envC store value vs acc, pmatchEQ_cons_nil envC store p ps acc,
    pmatchEQ_cons_cons envC store p ps value vs acc⟩

end Flapjack.EvaluateProps
