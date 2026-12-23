module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.Syntactic.LabelsAndArity
public import Flapjack.Compiler.Backend.Semantics.ClosProps.CodeLabels
public import Flapjack.Compiler.Backend.Semantics.ClosProps.AppCallDests
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order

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
  all_goals try
    cases y
    all_goals simp_wf
    all_goals omega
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
  all_goals try
    cases y
    all_goals simp_wf
    all_goals omega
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

/-- The member set of a concatenation is the union of the member sets. -/
private theorem setOf_append {α : Type} (l1 l2 : List α) :
    {x | x ∈ l1 ++ l2} = {x | x ∈ l1} ∪ {x | x ∈ l2} := by
  ext x
  simp [List.mem_append]

/-- The member set of a cons cell's locations splits at the head. -/
private theorem setOf_codeLocs_cons (e : Exp) (es : List Exp) :
    {n | n ∈ codeLocs (e :: es)} = {n | n ∈ codeLocs [e]} ∪ {n | n ∈ codeLocs es} := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  rw [codeLocs_cons]
  simp only [List.mem_append]

/-- The member set of a mapped range is the image of the index set. -/
private theorem setOf_map_range {β : Type} (k : Nat) (f : Nat → β) :
    {x | x ∈ (List.range k).map f} = f '' Set.Iio k := by
  ext x
  simp [List.mem_map, List.mem_range, Set.mem_image, Set.mem_Iio]

/-- The union of the per-element label sets is the label set of the mapped
list. -/
private theorem getCodeLabelsList_eq_map (es : List Exp) :
    getCodeLabelsList es = ⋃₀ {s | s ∈ es.map getCodeLabels} := by
  induction es with
  | nil => simp [getCodeLabelsList]
  | cons e es ih =>
    conv =>
      lhs
      unfold getCodeLabelsList
    simp only [List.map_cons]
    rw [sUnion_list_cons, ih]

/-- The union of the per-entry label sets is the label set of the mapped
function bodies. -/
private theorem getCodeLabelsFuns_eq_map (funs : List (Nat × Exp)) :
    getCodeLabelsFuns funs = ⋃₀ {s | s ∈ (funs.map Prod.snd).map getCodeLabels} := by
  induction funs with
  | nil => simp [getCodeLabelsFuns]
  | cons entry funs ih =>
    obtain ⟨arity, body⟩ := entry
    conv =>
      lhs
      unfold getCodeLabelsFuns
    simp only [List.map_cons]
    rw [sUnion_list_cons, ih]

/-- The per-expression statement of the label-location correspondence. -/
private def motive1 (e : Exp) : Prop :=
  noLabels e → everyFnSome [e] →
    getCodeLabels e = {n | n ∈ codeLocs [e]} ∪ appCallDests none [e]

/-- The per-function-list statement of the label-location correspondence. -/
private def motive2 (funs : List (Nat × Exp)) : Prop :=
  noLabelsFuns funs → everyFnSome (funs.map Prod.snd) →
    ⋃₀ {s | s ∈ (funs.map Prod.snd).map getCodeLabels} =
      {n | n ∈ codeLocs (funs.map Prod.snd)} ∪ appCallDests none (funs.map Prod.snd)

/-- The per-expression-list statement of the label-location correspondence. -/
private def motive3 (es : List Exp) : Prop :=
  noLabelsList es → everyFnSome es →
    ⋃₀ {s | s ∈ es.map getCodeLabels} = {n | n ∈ codeLocs es} ∪ appCallDests none es

private theorem singleton_motive :
    ∀ e : Exp, motive1 e := by
  refine getCodeLabels.induct motive1 motive2 motive3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro a a_1 _ _
    simp [getCodeLabels, codeLocs, appCallDests]
  · intro a x y z ihX ihY ihZ hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have hX := ihX hNo.1 hFn.1
    have hY := ihY hNo.2.1 hFn.2.1
    have hZ := ihZ hNo.2.2 hFn.2.2
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [hX, hY, hZ, setOf_append, setOf_append]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro a es body ihEs ihBody hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have hEs := ihEs hNo.1 hFn.2
    have hBody := ihBody hNo.2 hFn.1
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [getCodeLabelsList_eq_map, hEs, hBody, setOf_append]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro a body ih hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have h := ih hNo hFn
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [h]
  · intro a body handler ihBody ihHandler hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have hB := ihBody hNo.1 hFn.1
    have hH := ihHandler hNo.2 hFn.2
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [hB, hH, setOf_append]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro a body ih hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have h := ih hNo hFn
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [h]
  · intro a a_1 loc es ihEs hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have hEs := ihEs hNo hFn
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [getCodeLabelsList_eq_map, hEs]
    rw [ite_eq_right (by simp : ¬ ((none : Option Bool) = some false))]
    simp only [Set.insert_eq, Set.union_assoc, Set.union_comm]
  · intro a loc body es ihBody ihEs hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    have hBody := ihBody hNo.1 hFn.1
    have hEs := ihEs hNo.2 hFn.2
    cases loc with
    | none =>
      simp only [getCodeLabels, codeLocs, appCallDests]
      rw [ite_eq_right (by simp : ¬ ((none : Option Bool) = some true))]
      rw [getCodeLabelsList_eq_map, hBody, hEs, setOf_append]
      simp only [Set.empty_union, Set.union_assoc, Set.union_left_comm, Set.union_comm]
    | some n =>
      simp only [getCodeLabels, codeLocs, appCallDests]
      rw [ite_eq_right (by simp : ¬ ((none : Option Bool) = some true))]
      rw [getCodeLabelsList_eq_map, hBody, hEs, setOf_append]
      simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro name loc a_1 a_2 body ih hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    obtain ⟨hSome, hFnBody⟩ := hFn
    have hBody := ih hNo hFnBody
    cases loc with
    | none => simp at hSome
    | some n =>
      simp only [getCodeLabels, codeLocs, appCallDests]
      rw [hBody, setOf_append]
      simp only [Set.union_left_comm, Set.union_comm]
      simp
  · intro a loc a_1 funs body ihBody ihFuns hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    obtain ⟨hSome, hFnFuns, hFnBody⟩ := hFn
    have hBody := ihBody hNo.2 hFnBody
    have hFuns := ihFuns hNo.1 hFnFuns
    cases loc with
    | none => simp at hSome
    | some n =>
      simp only [getCodeLabels, codeLocs, appCallDests]
      rw [getCodeLabelsFuns_eq_map, hBody, hFuns, setOf_append, setOf_append,
        setOf_map_range]
      simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro a op es ihEs hNo hFn
    simp only [noLabels, everyFnSome] at hNo hFn
    obtain ⟨hNotLabel, hNLs⟩ := hNo
    have hEs := ihEs hNLs hFn
    have hempty : assignGetCodeLabel op = ∅ := by
      cases op with
      | label n => exact absurd rfl (hNotLabel n)
      | _ => rfl
    simp only [getCodeLabels, codeLocs, appCallDests]
    rw [getCodeLabelsList_eq_map, hEs, hempty]
    simp only [Set.empty_union, Set.union_comm]
  · intro _ _
    simp [codeLocs, appCallDests]
  · intro fst body funs ihBody ihFuns hNo hFn
    simp only [noLabelsFuns] at hNo
    have hFnBody : everyFnSome [body] := (everyFnSome_every _).mp hFn _ (by simp)
    have hFnFuns : everyFnSome (funs.map Prod.snd) :=
      (everyFnSome_every _).mpr (fun a ha => (everyFnSome_every _).mp hFn a (by simp [ha]))
    have hBody := ihBody hNo.1 hFnBody
    have hFuns := ihFuns hNo.2 hFnFuns
    simp only [List.map_cons]
    conv_rhs => rw [appCallDests_cons, setOf_codeLocs_cons]
    conv_lhs => rw [sUnion_list_cons, hBody, hFuns]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]
  · intro _ _
    simp [codeLocs, appCallDests]
  · intro e es ihE ihEs hNL hFn
    have hFnE : everyFnSome [e] := (everyFnSome_every _).mp hFn e (by simp)
    have hFnEs : everyFnSome es :=
      (everyFnSome_every es).mpr (fun a ha => (everyFnSome_every _).mp hFn a (by simp [ha]))
    simp only [noLabelsList] at hNL
    have hE := ihE hNL.1 hFnE
    have hEs := ihEs hNL.2 hFnEs
    simp only [List.map_cons]
    conv_rhs => rw [appCallDests_cons, setOf_codeLocs_cons]
    conv_lhs => rw [sUnion_list_cons, hE, hEs]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]

private theorem list_motive (xs : List Exp) : motive3 xs := by
  induction xs with
  | nil =>
    intro _ _
    simp [codeLocs, appCallDests]
  | cons e es ih =>
    intro hNL hFn
    have hFnE : everyFnSome [e] := (everyFnSome_every _).mp hFn e (by simp)
    have hFnEs : everyFnSome es :=
      (everyFnSome_every es).mpr (fun a ha => (everyFnSome_every _).mp hFn a (by simp [ha]))
    simp only [noLabelsList] at hNL
    have hE := singleton_motive e hNL.1 hFnE
    have hEs := ih hNL.2 hFnEs
    simp only [List.map_cons]
    conv_rhs => rw [appCallDests_cons, setOf_codeLocs_cons]
    conv_lhs => rw [sUnion_list_cons, hE, hEs]
    simp only [Set.union_assoc, Set.union_left_comm, Set.union_comm]

/-- Label-free expressions with known function locations: the union of the
per-expression label sets is exactly the code locations plus the direct
application and call destinations.

Proof-length note: the Lean proof is about 8x the 24-line HOL proof because
HOL's `recInduct` plus `metis_tac[]` collapses the fourteen case splits and the
set-union normalisation that Lean must state explicitly. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "get_code_labels_code_locs"]
theorem getCodeLabels_codeLocs (xs : List Exp)
    (h : (∀ e ∈ xs, noLabels e) ∧ everyFnSome xs) :
    ⋃₀ {s | s ∈ xs.map getCodeLabels} = {n | n ∈ codeLocs xs} ∪ appCallDests none xs := by
  obtain ⟨hNoLabels, hFnSome⟩ := h
  exact list_motive xs ((noLabelsList_iff xs).mpr hNoLabels) hFnSome

end Flapjack.Compiler.Backend.ClosProps
