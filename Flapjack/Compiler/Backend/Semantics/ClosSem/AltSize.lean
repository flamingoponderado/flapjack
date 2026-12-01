module

public import Flapjack.Compiler.Backend.Semantics.ClosSem
public import Flapjack.Compiler.Backend.ClosLang.GeneratedSize
public import Flapjack.Misc.GeneratedSize
public import Flapjack.Misc.List.Size
public import Flapjack.Basis.Pure.MlString.Size
public import Flapjack.Compiler.Backend.BackendCommon.Trace.GeneratedSize

@[expose] public section

/-!
# The alternative closure expression size

Counterparts of `cakeml/compiler/backend/semantics/closSemScript.sml`'s
`exp_alt_size` (with its `exp1_alt_size`, `exp2_alt_size` and
`exp3_alt_size` components) and its `[local,simp]` theorem `exp3_alt_size`.
The alternative size charges
an extra 100 for `ThunkOp ForceThunk`, which is what makes the evaluator's
termination measure decrease there. HOL's `tra_size`, `mlstring_size`,
`option_size`, `list_size` and `op_size` are the reviewed generated-size
renderings `traSizeHOL`, `mlstringSizeHOL`, `optionSizeHOL`, `listSizeHOL` and
`opSizeHOL`.
-/

namespace Flapjack.Compiler.Backend.ClosSem

mutual

/-- Original `exp_alt_size_def`: the alternative expression size, with the
extra force-thunk weight. -/
@[hol "cakeml/compiler/backend/semantics/closSemScript.sml" "exp_alt_size_def"]
def expAltSizeHOL : ClosLang.Exp → Nat
  | .var tr n => 1 + (BackendCommon.traSizeHOL tr + n)
  | .ifThenElse tr c t e =>
      1 + (BackendCommon.traSizeHOL tr +
        (expAltSizeHOL c + (expAltSizeHOL t + expAltSizeHOL e)))
  | .«let» tr es body =>
      1 + (BackendCommon.traSizeHOL tr + (exp3AltSizeHOL es + expAltSizeHOL body))
  | .raise tr body => 1 + (BackendCommon.traSizeHOL tr + expAltSizeHOL body)
  | .handle tr body handler =>
      1 + (BackendCommon.traSizeHOL tr + (expAltSizeHOL body + expAltSizeHOL handler))
  | .tick tr body => 1 + (BackendCommon.traSizeHOL tr + expAltSizeHOL body)
  | .call tr dest arity args =>
      1 + (BackendCommon.traSizeHOL tr + (dest + (arity + exp3AltSizeHOL args)))
  | .app tr loc fn args =>
      1 + (BackendCommon.traSizeHOL tr +
        (optionSizeHOL (fun x => x) loc + (expAltSizeHOL fn + exp3AltSizeHOL args)))
  | .fn name loc free arity body =>
      1 + (mlstringSizeHOL name +
        (optionSizeHOL (fun x => x) loc +
          (optionSizeHOL (listSizeHOL (fun x => x)) free +
            (arity + expAltSizeHOL body))))
  | .letrec names loc free funs body =>
      1 + (listSizeHOL mlstringSizeHOL names +
        (optionSizeHOL (fun x => x) loc +
          (optionSizeHOL (listSizeHOL (fun x => x)) free +
            (exp1AltSizeHOL funs + expAltSizeHOL body))))
  | .op tr op args =>
      1 + (BackendCommon.traSizeHOL tr + (ClosLang.opSizeHOL op + exp3AltSizeHOL args)) +
        (match op with | .thunkOp .forceThunk => 100 | _ => 0)

/-- The `exp1_alt_size` letrec-binding-list component. -/
def exp1AltSizeHOL : List (Nat × ClosLang.Exp) → Nat
  | [] => 0
  | pair :: rest => 1 + (exp2AltSizeHOL pair + exp1AltSizeHOL rest)

/-- The `exp2_alt_size` binding-pair component. -/
def exp2AltSizeHOL : Nat × ClosLang.Exp → Nat
  | (n, e) => 1 + (n + expAltSizeHOL e)

/-- The `exp3_alt_size` expression-list component. -/
def exp3AltSizeHOL : List ClosLang.Exp → Nat
  | [] => 0
  | e :: rest => 1 + (expAltSizeHOL e + exp3AltSizeHOL rest)

end

/-- The `[local,simp]` theorem `exp3_alt_size` of `closSemScript.sml`: the
expression-list alt size is the list size under `exp_alt_size`. HOL marks it
`[local]`, so it is not exported to `closSemTheory` and has no probe capture;
the Lean theorem is kept untagged. -/
theorem exp3AltSizeHOL_eq (xs : List ClosLang.Exp) :
    exp3AltSizeHOL xs = listSizeHOL expAltSizeHOL xs := by
  induction xs with
  | nil => simp [exp3AltSizeHOL, listSizeHOL]
  | cons x xs ih =>
    simp only [exp3AltSizeHOL, listSizeHOL]
    rw [ih]
    omega

end Flapjack.Compiler.Backend.ClosSem
