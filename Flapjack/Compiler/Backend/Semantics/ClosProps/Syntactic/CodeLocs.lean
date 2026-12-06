module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.Syntactic.LabelsAndArity
public import Mathlib.Data.Set.Lattice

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

/-- Location collection splits a cons cell at its head. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "code_locs_cons"]
theorem codeLocs_cons (x : Exp) (xs : List Exp) :
    codeLocs (x :: xs) = codeLocs [x] ++ codeLocs xs := by
  cases xs with
  | nil => simp [codeLocs]
  | cons y ys => simp [codeLocs]

/-- Location collection distributes over list append. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "code_locs_append"]
theorem codeLocs_append (l1 l2 : List Exp) :
    codeLocs (l1 ++ l2) = codeLocs l1 ++ codeLocs l2 := by
  induction l1 with
  | nil => simp [codeLocs]
  | cons x xs ih =>
    rw [List.cons_append]
    conv =>
      lhs
      rw [codeLocs_cons]
    conv =>
      rhs
      rw [codeLocs_cons]
    rw [ih, List.append_assoc]

/-- Location collection over a mapped list concatenates the per-element
locations. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "code_locs_map"]
theorem codeLocs_map {α : Type} (xs : List α) (f : α → Exp) :
    codeLocs (xs.map f) = (xs.map (fun x => codeLocs [f x])).flatten := by
  induction xs with
  | nil => simp [codeLocs]
  | cons x xs ih =>
    conv =>
      lhs
      rw [List.map_cons, codeLocs_cons]
    conv =>
      rhs
      rw [List.map_cons, List.flatten_cons]
    rw [ih]

/-- The union of a cons cell's element sets is the head set joined with the
tail's union. -/
private theorem sUnion_list_cons {α : Type} (a : Set α) (l : List (Set α)) :
    ⋃₀ {s | s ∈ a :: l} = a ∪ ⋃₀ {s | s ∈ l} := by
  ext n
  simp [Set.mem_sUnion, List.mem_cons, Set.mem_union]

/-- The union of the per-element location sets is the location set of the
mapped body list. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "BIGUNION_MAP_code_locs_SND_SND"]
theorem bigUnion_map_codeLocs_snd_snd {α β : Type} (xs : List (α × β × Exp)) :
    ⋃₀ {s | s ∈ xs.map (fun x => {n | n ∈ codeLocs [x.2.2]})} =
      {n | n ∈ codeLocs (xs.map fun x => x.2.2)} := by
  induction xs with
  | nil => simp [codeLocs]
  | cons x xs ih =>
    rw [List.map_cons, sUnion_list_cons]
    conv =>
      rhs
      rw [List.map_cons, codeLocs_cons]
    rw [ih]
    ext n
    simp [List.mem_append, Set.mem_union]

/-- The every-Fn-SOME predicate holds exactly for each element's singleton
form. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "every_Fn_SOME_EVERY"]
theorem everyFnSome_every (ls : List Exp) :
    everyFnSome ls ↔ ∀ e ∈ ls, everyFnSome [e] := by
  induction ls with
  | nil =>
    conv =>
      lhs
      unfold everyFnSome
    simp
  | cons e es ih =>
    cases es with
    | nil => simp
    | cons e' es' =>
      conv =>
        lhs
        unfold everyFnSome
      rw [ih]
      simp [List.mem_cons]

/-- The every-Fn-SOME predicate splits over list concatenation. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "every_Fn_SOME_APPEND"]
theorem everyFnSome_append (l1 l2 : List Exp) :
    everyFnSome (l1 ++ l2) ↔ everyFnSome l1 ∧ everyFnSome l2 := by
  rw [everyFnSome_every, everyFnSome_every, everyFnSome_every, List.forall_mem_append]

end Flapjack.Compiler.Backend.ClosProps
