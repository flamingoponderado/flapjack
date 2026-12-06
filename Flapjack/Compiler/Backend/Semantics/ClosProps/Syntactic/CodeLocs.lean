module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.Syntactic.LabelsAndArity

@[expose] public section

/-! Source closure code locations and the every-Fn-SOME predicate. -/
namespace Flapjack.Compiler.Backend.ClosProps
open ClosLang

private theorem sizeOf_map_snd_le (functions : List (Nat × Exp)) :
    sizeOf (functions.map Prod.snd) ≤ sizeOf functions := by
  induction functions with
  | nil => simp
  | cons entry rest ih =>
    cases entry
    simp_wf
    omega

/-- Every function and recursive binding carries a known code location. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "every_Fn_SOME_def" 241]
def everyFnSome : List Exp → Prop
  | [] => True
  | x :: y :: xs => everyFnSome [x] ∧ everyFnSome (y :: xs)
  | [.var _ _] => True
  | [.ifThenElse _ a b c] => everyFnSome [a] ∧ everyFnSome [b] ∧ everyFnSome [c]
  | [.let _ xs body] => everyFnSome [body] ∧ everyFnSome xs
  | [.raise _ body] => everyFnSome [body]
  | [.tick _ body] => everyFnSome [body]
  | [.op _ _ xs] => everyFnSome xs
  | [.app _ _ fn args] => everyFnSome [fn] ∧ everyFnSome args
  | [.fn _ loc _ _ body] => loc.isSome ∧ everyFnSome [body]
  | [.letrec _ loc _ functions body] =>
    loc.isSome ∧ everyFnSome (functions.map Prod.snd) ∧ everyFnSome [body]
  | [.handle _ a b] => everyFnSome [a] ∧ everyFnSome [b]
  | [.call _ _ _ args] => everyFnSome args
termination_by xs => sizeOf xs
decreasing_by
  all_goals try simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
  all_goals simp_wf
  all_goals try omega
  all_goals try (cases y <;> simp_wf <;> omega)
  all_goals have bound := sizeOf_map_snd_le functions
  all_goals omega

/-- The code locations recorded in a source expression list, in order. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "code_locs_def" 117]
def codeLocs : List Exp → List Nat
  | [] => []
  | x :: y :: xs => codeLocs [x] ++ codeLocs (y :: xs)
  | [.var _ _] => []
  | [.ifThenElse _ a b c] => (codeLocs [a] ++ codeLocs [b]) ++ codeLocs [c]
  | [.let _ xs body] => codeLocs xs ++ codeLocs [body]
  | [.raise _ body] => codeLocs [body]
  | [.tick _ body] => codeLocs [body]
  | [.op _ _ xs] => codeLocs xs
  | [.app _ _ fn args] => codeLocs [fn] ++ codeLocs args
  | [.fn _ loc _ _ body] =>
    codeLocs [body] ++ [match loc with | some n => n | none => 0]
  | [.letrec _ loc _ functions body] =>
    codeLocs (functions.map Prod.snd) ++
      (List.range functions.length).map
        (fun n => (match loc with | some dest => dest | none => 0) + 2 * n) ++
      codeLocs [body]
  | [.handle _ a b] => codeLocs [a] ++ codeLocs [b]
  | [.call _ _ _ args] => codeLocs args
termination_by xs => sizeOf xs
decreasing_by
  all_goals try simp only [List.map_attach_eq_pmap, List.pmap_eq_map]
  all_goals simp_wf
  all_goals try omega
  all_goals try (cases y <;> simp_wf <;> omega)
  all_goals have bound := sizeOf_map_snd_le functions
  all_goals omega

end Flapjack.Compiler.Backend.ClosProps
