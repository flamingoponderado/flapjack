module

public import Flapjack.Compiler.Backend.Semantics.FlatSem.PatternMatch
public import Flapjack.Compiler.Backend.FlatLang.GeneratedSize
public import Flapjack.Misc.GeneratedSize
public import Flapjack.Misc.List.Size
public import Flapjack.Basis.Pure.MlString.Size
public import Flapjack.Compiler.Backend.BackendCommon.Trace.GeneratedSize

@[expose] public section

/-!
# The alternative flat expression size

Counterparts of `cakeml/compiler/backend/semantics/flatSemScript.sml`'s
`exp_alt_size` (with its `exp1_alt_size` to `exp6_alt_size` components),
`dec_alt_size`, and the two theorems `exp6_alt_size` and
`pmatch_rows_Match_exp_alt_size`. The alternative size charges an extra 100 for
`Src (ThunkOp ForceThunk)`, which is what makes the evaluator's termination
measure decrease there. HOL's `tra_size`, `lit_size`, `mlstring_size`,
`option_size`, `pair_size`, `op_size` and `pat_size` are the reviewed
generated-size renderings `traSizeHOL`, `litSizeHOL`, `mlstringSizeHOL`,
`optionSizeHOL`, `pairSizeHOL`, `opSizeHOL` and `patSizeHOL`.
-/
namespace Flapjack.Compiler.Backend.FlatSem
open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL

mutual

/-- Original `exp_alt_size_def`: the alternative expression size, with the
extra force-thunk weight. -/
@[hol "cakeml/compiler/backend/semantics/flatSemScript.sml" "exp_alt_size_def"]
def expAltSizeHOL : FlatLang.Exp → Nat
  | .raise tr body => 1 + (BackendCommon.traSizeHOL tr + expAltSizeHOL body)
  | .handle tr body rows =>
      1 + (BackendCommon.traSizeHOL tr + (expAltSizeHOL body + exp3AltSizeHOL rows))
  | .lit tr lit => 1 + (BackendCommon.traSizeHOL tr + litSizeHOL lit)
  | .con tr tag args =>
      1 + (BackendCommon.traSizeHOL tr +
        (optionSizeHOL (pairSizeHOL id (optionSizeHOL id)) tag + exp6AltSizeHOL args))
  | .varLocal tr name => 1 + (BackendCommon.traSizeHOL tr + mlstringSizeHOL name)
  | .fn name arg body =>
      1 + (mlstringSizeHOL name + (mlstringSizeHOL arg + expAltSizeHOL body))
  | .app tr op args =>
      1 + (BackendCommon.traSizeHOL tr + (FlatLang.opSizeHOL op + exp6AltSizeHOL args)) +
        (if op = .src (.thunkOp .forceThunk) then 100 else 0)
  | .if_ tr cond yes no =>
      1 + (BackendCommon.traSizeHOL tr +
        (expAltSizeHOL cond + (expAltSizeHOL yes + expAltSizeHOL no)))
  | .mat tr body rows =>
      1 + (BackendCommon.traSizeHOL tr + (expAltSizeHOL body + exp3AltSizeHOL rows))
  | .let_ tr name value body =>
      1 + (BackendCommon.traSizeHOL tr +
        (optionSizeHOL mlstringSizeHOL name + (expAltSizeHOL value + expAltSizeHOL body)))
  | .letrec name bindings body =>
      1 + (mlstringSizeHOL name + (exp1AltSizeHOL bindings + expAltSizeHOL body))

/-- The `exp1_alt_size` letrec-binding-list component. -/
def exp1AltSizeHOL : List (VarN × VarN × FlatLang.Exp) → Nat
  | [] => 0
  | pair :: rest => 1 + (exp2AltSizeHOL pair + exp1AltSizeHOL rest)

/-- The `exp2_alt_size` binding-triple component. -/
def exp2AltSizeHOL : (VarN × VarN × FlatLang.Exp) → Nat
  | (name, rest) => 1 + (mlstringSizeHOL name + exp4AltSizeHOL rest)

/-- The `exp3_alt_size` branch-list component. -/
def exp3AltSizeHOL : List (FlatLang.Pat × FlatLang.Exp) → Nat
  | [] => 0
  | pair :: rest => 1 + (exp5AltSizeHOL pair + exp3AltSizeHOL rest)

/-- The `exp4_alt_size` binding-pair component. -/
def exp4AltSizeHOL : (VarN × FlatLang.Exp) → Nat
  | (name, body) => 1 + (mlstringSizeHOL name + expAltSizeHOL body)

/-- The `exp5_alt_size` branch-pair component. -/
def exp5AltSizeHOL : (FlatLang.Pat × FlatLang.Exp) → Nat
  | (pat, body) => 1 + (FlatLang.patSizeHOL pat + expAltSizeHOL body)

/-- The `exp6_alt_size` expression-list component. -/
def exp6AltSizeHOL : List FlatLang.Exp → Nat
  | [] => 0
  | e :: rest => 1 + (expAltSizeHOL e + exp6AltSizeHOL rest)

end

/-- Original `dec_alt_size_def`: a declaration size is one plus the expression
    alternative size. -/
@[hol "cakeml/compiler/backend/semantics/flatSemScript.sml" "dec_alt_size_def"]
def decAltSizeHOL (e : FlatLang.Exp) : Nat := 1 + expAltSizeHOL e

/-- Original `exp6_alt_size`: the expression-list alternative size is the list
    length plus the sum of the element alternative sizes. -/
@[hol "cakeml/compiler/backend/semantics/flatSemScript.sml" "exp6_alt_size"]
theorem exp6AltSizeHOL_eq (xs : List FlatLang.Exp) :
    exp6AltSizeHOL xs = xs.length + (xs.map expAltSizeHOL).sum := by
  induction xs with
  | nil => simp [exp6AltSizeHOL]
  | cons x xs ih =>
    simp [exp6AltSizeHOL, ih]
    omega

/-- Original `pmatch_rows_Match_exp_alt_size`: a matched row body is smaller than
    the branch-list alternative size. HOL's `env` is unused and keeps its own
    independent type variable. -/
@[hol "cakeml/compiler/backend/semantics/flatSemScript.sml" "pmatch_rows_Match_exp_alt_size"]
theorem pmatchRows_match_expAltSizeHOL {C F γ : Type}
    (pes : List (FlatLang.Pat × FlatLang.Exp)) (s : State C F) (v : Value) (_env : γ)
    (env' : List (VarN × Value)) (p : FlatLang.Pat) (e : FlatLang.Exp) :
    pmatchRows pes s v = .match (env', p, e) → expAltSizeHOL e < exp3AltSizeHOL pes := by
  induction pes with
  | nil => simp [pmatchRows]
  | cons head tail ih =>
    obtain ⟨pattern, expr⟩ := head
    simp only [pmatchRows, exp3AltSizeHOL, exp5AltSizeHOL]
    cases hpm : pmatch s pattern v [] with
    | typeError => simp
    | noMatch =>
      intro h
      exact Nat.lt_of_lt_of_le (ih h) (by omega)
    | «match» bindings =>
      cases hr : pmatchRows tail s v with
      | typeError => simp
      | noMatch =>
        intro h
        simp only [MatchResult.match.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        omega
      | «match» inner =>
        intro h
        simp only [MatchResult.match.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, rfl⟩ := h
        omega

end Flapjack.Compiler.Backend.FlatSem
