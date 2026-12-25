module

public import Flapjack.AltSemantics.BigSmallInvariants
public import Flapjack.AltSemantics.BigStepProps
public import Flapjack.AltSemantics.SmallStepProps
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: big-step and small-step equivalence

Counterpart of `cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `result_cases` (`bigSmallEquivScript.sml:12-16`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "result_cases" 12]
theorem resultCases {α : Type} :
    ∀ (r : State α × Result Value Value),
      (∃ (st : State α) (v : Value), r = (st, .val v)) ∨
      (∃ (st : State α) (v : Value), r = (st, .err (.raise v))) ∨
      ∃ (st : State α) (a : Abort), r = (st, .err (.abort a)) := by
  intro r
  rcases r with ⟨st, res⟩
  cases res with
  | val v => exact Or.inl ⟨st, v, rfl⟩
  | err err =>
      cases err with
      | raise v => exact Or.inr (Or.inl ⟨st, v, rfl⟩)
      | abort a => exact Or.inr (Or.inr ⟨st, a, rfl⟩)

/-- HOL `to_small_st_def` (`bigSmallEquivScript.sml:26-28`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "to_small_st_def" 26]
def toSmallSt {α : Type} (st : State α) : Store Value × HolFfiState α :=
  (st.refs, st.ffi)

/-- HOL `to_small_st_with_clock`
    (`bigSmallEquivScript.sml:30-34`, `[simp]`). -/
@[simp, hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "to_small_st_with_clock" 30]
theorem toSmallStWithClock {α : Type} (st : State α) (ck : Nat) :
    toSmallSt { st with clock := ck } = toSmallSt st := rfl

/-- HOL `to_small_res_def` (`bigSmallEquivScript.sml:36-38`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "to_small_res_def" 36]
def toSmallRes {α β : Type} (r : State α × β) :
    (Store Value × HolFfiState α) × β :=
  (toSmallSt r.1, r.2)

/-- Flapjack helper for `do_opapp_too_many`: `doOpApp` returns `none` on a list
    ending in three values. -/
private theorem doOpApp_append_three (l : List Value) (a b c : Value) :
    doOpApp (l ++ [a, b, c]) = none := by
  cases l with
  | nil => simp [doOpApp]
  | cons x xs =>
      cases xs with
      | nil => simp [doOpApp]
      | cons y ys =>
          cases ys with
          | nil => simp [doOpApp]
          | cons z zs =>
              change doOpApp (x :: y :: z :: (zs ++ [a, b, c])) = none
              simp [doOpApp]

/-- HOL `do_opapp_too_many`
    (`bigSmallEquivScript.sml:40-44`, `[local]`).
    Proof-length note: HOL's proof is 1 line; this port is about 15x that with
    the private doOpApp append-three helper counted, because the list shape
    cases are split explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "do_opapp_too_many" 40]
theorem doOpappTooMany (vs' : List Value) (v'' v' v : Value) :
    doOpApp (List.reverse (v'' :: vs') ++ [v'] ++ [v]) = none := by
  rw [List.reverse_cons]
  rw [show (List.reverse vs' ++ [v'']) ++ [v'] ++ [v] =
      List.reverse vs' ++ [v'', v', v] by simp [List.append_assoc]]
  exact doOpApp_append_three (List.reverse vs') v'' v' v

/-- HOL `opClass_op_Force`
    (`bigSmallEquivScript.sml:46-50`, `[local, simp]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "opClass_op_Force" 46]
theorem opClassOpForce (op : Op) :
    BigStepOpClass op .force ↔ op = .thunkOp .forceThunk := by
  cases op
  all_goals grind [BigStepOpClass]

end Flapjack.AltSemantics
