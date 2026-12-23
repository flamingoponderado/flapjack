module

public import Flapjack.Compiler.Backend.BviTailrec.Proofs.Semantics

@[expose] public section

/-! The source term checks remain valid when their type context is extended.
The term-check extension theorems follow the original source statements. -/
namespace Flapjack.Compiler.Backend.BviTailrec
open Bvi BvlSem

/-- Extending a context preserves accepted integer terms. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_int_extend"]
theorem termInt_extend (ctx : List ValueType) (e : Bvi.Exp) (extra : List ValueType)
    (accepted : termInt ctx e = true) : termInt (ctx ++ extra) e = true := by
  cases e with
  | var n =>
    have found : ctx[n]? = some .int := by
      cases h : ctx[n]? with
      | none => simp [termInt, h] at accepted
      | some ty => cases ty <;> simp_all [termInt, BEq.beq, instBEqOption.beq,
          instBEqValueType.beq, ValueType.ctorIdx]
    have bound := (List.getElem?_eq_some_iff.mp found).1
    simp [termInt, List.getElem?_append_left bound, found, BEq.beq, instBEqOption.beq,
      instBEqValueType.beq, ValueType.ctorIdx]
  | op operation args =>
    cases args with
    | nil => simpa [termInt.eq_def] using accepted
    | cons x rest =>
      cases rest with
      | nil => simp [termInt.eq_def] at accepted
      | cons y tail =>
        cases tail with
        | cons z zs => simp [termInt.eq_def] at accepted
        | nil =>
          rw [termInt.eq_def] at accepted ⊢
          simp only [Bool.and_eq_true] at accepted ⊢
          exact ⟨⟨accepted.1.1, termInt_extend ctx x extra accepted.1.2⟩,
            termInt_extend ctx y extra accepted.2⟩
  | _ => simp [termInt.eq_def] at accepted
termination_by sizeOf e

/-- Extending a context preserves accepted list and arbitrary terms. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_any_extend"]
theorem termAny_extend (ctx : List ValueType) (list : Bool) (e : Bvi.Exp) (extra : List ValueType)
    (accepted : termAny ctx list e = true) : termAny (ctx ++ extra) list e = true := by
  cases e with
  | var n =>
    cases list with
    | false =>
      have bound : n < ctx.length := by simpa [termAny] using accepted
      simp [termAny, List.length_append, show n < ctx.length + extra.length by omega]
    | true =>
      have found : ctx[n]? = some .list := by
        cases h : ctx[n]? with
        | none => simp [termAny, h] at accepted
        | some ty => cases ty <;> simp_all [termAny, BEq.beq, instBEqOption.beq,
            instBEqValueType.beq, ValueType.ctorIdx]
      have bound := (List.getElem?_eq_some_iff.mp found).1
      simp [termAny, List.getElem?_append_left bound, found, BEq.beq, instBEqOption.beq,
        instBEqValueType.beq, ValueType.ctorIdx]
  | op operation args =>
    cases args with
    | nil =>
      cases operation with
      | blockOp block =>
        cases block with
        | cons tag => cases tag <;> simpa [termAny] using accepted
        | _ => simpa [termAny] using accepted
      | _ => simpa [termAny] using accepted
    | cons x rest =>
      cases rest with
      | nil => simp [termAny.eq_def] at accepted
      | cons y tail =>
        cases tail with
        | cons z zs => simp [termAny.eq_def] at accepted
        | nil =>
          cases operation with
          | blockOp block =>
            cases block with
            | listAppend =>
              rw [termAny.eq_def] at accepted ⊢
              simp only [Bool.and_eq_true] at accepted ⊢
              exact ⟨termAny_extend ctx true x extra accepted.1, termAny_extend ctx true y extra accepted.2⟩
            | cons tag =>
              cases tag with
              | zero =>
                rw [termAny.eq_def] at accepted ⊢
                simp only [Bool.and_eq_true] at accepted ⊢
                exact ⟨termAny_extend ctx true x extra accepted.1, termAny_extend ctx false y extra accepted.2⟩
              | succ tag => cases list <;> simp [termAny, isArith, isRel] at accepted
            | _ => cases list <;> simp [termAny, isArith, isRel] at accepted
          | intOp operation =>
            cases list with
            | true => simp [termAny] at accepted
            | false =>
              rw [termAny.eq_def] at accepted ⊢
              simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true] at accepted ⊢
              exact ⟨⟨accepted.1.1, termInt_extend ctx x extra accepted.1.2⟩,
                termInt_extend ctx y extra accepted.2⟩
          | _ => cases list <;> simp [termAny, isArith, isRel] at accepted
  | _ => simp [termAny.eq_def] at accepted
termination_by sizeOf e

/-- The type-directed term check is monotone under context extension. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_extend"]
theorem term_extend (ctx : List ValueType) (ty : ValueType) (e : Bvi.Exp) (extra : List ValueType)
    (accepted : term ctx ty e = true) : term (ctx ++ extra) ty e = true := by
  cases ty with
  | int => exact termInt_extend ctx e extra accepted
  | list => exact termAny_extend ctx true e extra accepted
  | any => exact termAny_extend ctx false e extra accepted

/-- Every list of values satisfies an equally long unknown-type context. -/
theorem tyRel_unknown (values : List Value) : tyRel values (List.replicate values.length .any) := by
  induction values with
  | nil => simp [tyRel]
  | cons value rest ih =>
    simp only [List.length_cons, List.replicate_succ]
    exact .cons (by simp) ih

/-- Extending a related value environment extends its type context with
unknown entries. -/
theorem tyRel_prefix_extend (env : List Value) (ctx : List ValueType) (suffix : List Value)
    (related : tyRel env ctx) :
    tyRel (env ++ suffix) (ctx ++ List.replicate suffix.length .any) := by
  exact tyRel_append suffix (List.replicate suffix.length .any) ctx env ⟨tyRel_unknown suffix, related⟩

/-- A recursive call and an accepted term are mutually exclusive. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "is_rec_term_ok"]
theorem isRec_term (e : Bvi.Exp) (ts : List ValueType) (loc : Nat) (ty : ValueType) :
    (isRec loc e = true → term ts ty e = false) ∧
      (term ts ty e = true → isRec loc e = false) := by
  cases e <;> cases ty <;> simp [isRec, term, termInt, termAny]

end Flapjack.Compiler.Backend.BviTailrec
