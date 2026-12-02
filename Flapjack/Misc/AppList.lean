module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL `misc$app_list` and `append`

Counterpart of the `app_list` datatype and `append_aux`/`append` helpers from
`cakeml/misc/miscScript.sml` (`append_aux_def`, `append_def`, `append_aux_thm`,
`append_thm`).  `misc$append` flattens an `app_list` (a small concatenation
tree) into a plain list and appears directly in the HOL
`stack_to_labProofScript.sml` `flatten_line_ok_pre` conclusion
`EVERY (line_ok_pre c) (append ls)`.

The datatype constructor names cannot be `List`/`Nil`/`Append` verbatim in the
`Flapjack` namespace (`List` is core), so they are named `AppList.list`,
`AppList.nil` and `AppList.append`.  The declaration tags carry the exact HOL
names.
-/

namespace Flapjack

/-- HOL `app_list = List ('a list) | Append app_list app_list | Nil`. -/
@[hol "cakeml/misc/miscScript.sml" "app_list"]
inductive AppList (α : Type) where
  /-- HOL `List ('a list)`. -/
  | list (values : List α) : AppList α
  /-- HOL `Append app_list app_list`. -/
  | append (left right : AppList α) : AppList α
  /-- HOL `Nil`. -/
  | nil : AppList α
  deriving Repr

deriving instance DecidableEq for AppList

/-- HOL `append_aux_def`. -/
@[hol "cakeml/misc/miscScript.sml" "append_aux_def"]
def appendAux {α : Type} : AppList α → List α → List α
  | .nil, aux => aux
  | .list values, aux => values ++ aux
  | .append left right, aux => appendAux left (appendAux right aux)

/-- HOL `append_def`: `append l = append_aux l []`. -/
@[hol "cakeml/misc/miscScript.sml" "append_def"]
def appListAppend {α : Type} (values : AppList α) : List α := appendAux values []

/-- Concatenate auxiliary-code trees while omitting empty tree nodes. -/
@[hol "cakeml/misc/miscScript.sml" "SmartAppend_def"]
def smartAppend {α : Type} : AppList α → AppList α → AppList α
  | .nil, right => right
  | left, .nil => left
  | left, right => .append left right

/-- HOL `append_aux_thm`: `!l xs. append_aux l xs = append_aux l [] ++ xs`. -/
@[hol "cakeml/misc/miscScript.sml" "append_aux_thm"]
theorem appendAux_thm {α : Type} (values : AppList α) (suffix : List α) :
    appendAux values suffix = appendAux values [] ++ suffix := by
  induction values generalizing suffix with
  | nil => rfl
  | list entries => simp [appendAux]
  | append left right ihLeft ihRight =>
      simp only [appendAux]
      rw [ihRight suffix, ihLeft (appendAux right [] ++ suffix), ihLeft (appendAux right []),
        List.append_assoc]

/-- HOL `append_thm`:
`append (Append l1 l2) = append l1 ++ append l2 /\ append (List xs) = xs /\
append Nil = []`. The typed capture `append_thm_typed`
(`misc_typed_probe.out`) shows the three conjuncts at independent types
(`α app_list`, `β list`, `γ app_list`), so the Lean statement binds three
type variables.

`appListAppend_thm_sameType` below is the same-type instance the compiler
proofs use; it has no standalone HOL declaration. -/
@[hol "cakeml/misc/miscScript.sml" "append_thm"]
theorem appListAppend_thm {α β γ : Type} (left right : AppList α) (entries : List β) :
    appListAppend (.append left right) = appListAppend left ++ appListAppend right ∧
      appListAppend (.list entries) = entries ∧
      appListAppend (.nil : AppList γ) = [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [appListAppend, appendAux, appendAux_thm]
    rfl
  · simp [appListAppend, appendAux]
  · rfl

/-- Flapjack-specific same-type instance of `appListAppend_thm` used by the
    compiler proofs. It has no standalone HOL declaration: HOL states the
    three conjuncts at independent types. -/
theorem appListAppend_thm_sameType {α : Type} (left right : AppList α) (entries : List α) :
    appListAppend (.append left right) = appListAppend left ++ appListAppend right ∧
      appListAppend (.list entries) = entries ∧
      appListAppend (.nil : AppList α) = [] :=
  appListAppend_thm left right entries

/-- Original `append_SmartAppend` (`miscScript.sml:249-254`): flattening a
smart append is the append of the flattenings. -/
@[simp, hol "cakeml/misc/miscScript.sml" "append_SmartAppend"]
theorem appListAppend_smartAppend {α : Type} (left right : AppList α) :
    appListAppend (smartAppend left right) = appListAppend left ++ appListAppend right := by
  cases left with
  | nil => simp [smartAppend, appListAppend, appendAux]
  | list values =>
    cases right with
    | nil => simp [smartAppend, appListAppend, appendAux]
    | list other => exact (appListAppend_thm_sameType (.list values) (.list other) []).1
    | append left right =>
      exact (appListAppend_thm_sameType (.list values) (.append left right) []).1
  | append first second =>
    cases right with
    | nil => simp [smartAppend, appListAppend, appendAux]
    | list values => exact (appListAppend_thm_sameType (.append first second) (.list values) []).1
    | append third fourth =>
      exact (appListAppend_thm_sameType (.append first second) (.append third fourth) []).1

/-- Original `SmartAppend_Nil`: a smart append with an empty tree is the
identity on either side. -/
@[hol "cakeml/misc/miscScript.sml" "SmartAppend_Nil"]
theorem smartAppend_nil {α : Type} (l : AppList α) :
    smartAppend l .nil = l ∧ smartAppend .nil l = l := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | list values => exact ⟨rfl, rfl⟩
  | append left right => exact ⟨rfl, rfl⟩

/-- Original `SmartAppend_thm`: smart append is the if-then-else chain over
empty trees, otherwise a plain `Append`. -/
@[hol "cakeml/misc/miscScript.sml" "SmartAppend_thm"]
theorem smartAppend_thm {α : Type} [DecidableEq α] (l1 l2 : AppList α) :
    smartAppend l1 l2 =
      if l1 = .nil then l2 else if l2 = .nil then l1 else .append l1 l2 := by
  cases l1 with
  | nil => simp [smartAppend]
  | list values =>
    cases l2 with
    | nil => simp [smartAppend]
    | list values' => simp [smartAppend]
    | append left right => simp [smartAppend]
  | append left right =>
    cases l2 with
    | nil => simp [smartAppend]
    | list values => simp [smartAppend]
    | append l r => simp [smartAppend]

/-- Flatten the leading `AppList` of a `(AppList α × Bool × Nat)` (the shape of
HOL `flatten`'s result) with `misc$append`. -/
def appListFlatten {α : Type} (result : AppList α × Bool × Nat) : List α × Bool × Nat :=
  (appListAppend result.1, result.2.1, result.2.2)

/-- Original `concat_with_def` (`cakeml/compiler/backend/jsonLangScript.sml:26`):
concatenate a list of `app_list`s, inserting the separator `c` between the
elements; the empty list yields `List []` and a singleton is itself. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "concat_with_def"]
def jsonConcatWith {α : Type} : List (AppList α) → AppList α → AppList α
  | [], _ => .list []
  | [s], _ => s
  | s :: ss, c => .append s (.append c (jsonConcatWith ss c))

end Flapjack
