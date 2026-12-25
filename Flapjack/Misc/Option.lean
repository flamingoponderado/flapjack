module

public import Flapjack.HolRef

@[expose] public section

/-! Counterpart for the pinned original HOL optionScript.sml. -/
namespace Flapjack

open Classical in
/-- HOL `some P = if ?x. P x then SOME (@x. P x) else NONE`
    (`optionScript.sml:794-796`); under the guard, `Classical.choose` is a
    witness of `P` as HOL's `@x. P x`. This is a definition-shape port:
    arbitrary choices among multiple witnesses are unspecified in both logics;
    no cross-assistant equality of such choices is asserted. -/
@[hol "hol4/src/coretypes/optionScript.sml" "some_def"]
noncomputable def holOptionSome {α : Type} (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some (Classical.choose h) else none

/-- Optional choice returns exactly the unique satisfying value. This
Flapjack helper has no separate HOL declaration. -/
theorem holOptionSome_eq_some_iff {α : Type} (P : α → Prop)
    (unique : ∀ x y, P x → P y → x = y) (value : α) :
    holOptionSome P = some value ↔ P value := by
  classical
  unfold holOptionSome
  by_cases existsValue : ∃ x, P x
  · simp only [existsValue, dite_eq_left, Option.some.injEq]
    constructor
    · intro same
      rw [← same]
      exact Classical.choose_spec existsValue
    · intro valid
      exact unique _ _ (Classical.choose_spec existsValue) valid
  · simp [existsValue]
    intro valid
    exact existsValue ⟨value, valid⟩

/-- Flapjack consequence of the guarded choice definition: selected values satisfy the predicate. -/
theorem holOptionSome_some {α : Type} {P : α → Prop} {x : α}
    (h : holOptionSome P = some x) : P x := by
  unfold holOptionSome at h
  split at h
  · rename_i hex; cases h; exact Classical.choose_spec hex
  · cases h

/-- Flapjack consequence of the guarded choice definition: NONE means no witness exists. -/
theorem holOptionSome_none {α : Type} {P : α → Prop}
    (h : holOptionSome P = none) : ∀ x, ¬ P x := by
  unfold holOptionSome at h
  split at h
  · cases h
  · rename_i hn; exact fun x hx => hn ⟨x, hx⟩

/-- HOL's value of `THE NONE`. `THE_DEF` (`optionScript.sml:176-180`) is a
`new_recursive_definition` with only the `SOME` clause, so HOL proves nothing
about `THE NONE`. An `opaque` constant is likewise a fixed value that no Lean
proof can unfold. The `Nonempty` binder is the inhabitedness every HOL type
has; it carries no other information. -/
noncomputable opaque holTheNone (α : Type) [Nonempty α] : α

/-- HOL `THE`: `THE (SOME x) = x`, with `THE NONE` the unspecified
`holTheNone`. -/
@[hol "hol4/src/coretypes/optionScript.sml" "THE_DEF"
  (total_function_inhabitants := [α])]
noncomputable def holThe {α : Type} [Nonempty α] : Option α → α
  | some x => x
  | none => holTheNone α

/-- Original `OPTION_CHOICE_EQUALS_OPTION` in `miscScript.sml`: the choice
operator succeeds on either side, as in the already-ported
`OPTION_CHOICE_EQ_SOME`. -/
@[hol "cakeml/misc/miscScript.sml" "OPTION_CHOICE_EQUALS_OPTION"]
theorem option_choice_equals_option {α : Type} (x y : Option α) (z : α) :
    ((x <|> y) = some z) ↔ x = some z ∨ (x = none ∧ y = some z) := by
  cases x with
  | none => simp
  | some val => simp

/-- Original `IN_option_rwt`: membership in the option-selected set. HOL's
    `α -> bool` set carrier is the predicate `α → Prop` and `∈` its application. -/
@[hol "cakeml/misc/miscScript.sml" "IN_option_rwt"]
theorem mem_option_set {α β : Type} (x : α) (opt : Option β) (Q : β → α → Prop) :
    (match opt with | none => (fun _ => False) | some y => Q y) x ↔
      ∃ y, opt = some y ∧ Q y x := by
  cases opt with
  | none => simp
  | some y => simp

/-- HOL `OPTION_BIND_def` (`hol4/src/coretypes/optionScript.sml:509-513`): the
monadic bind. HOL states the two defining clauses; Lean's `Option.bind` has
exactly those clauses, so the definition is the lambda form and the clauses
follow by `rfl`. -/
@[hol "hol4/src/coretypes/optionScript.sml" "OPTION_BIND_def"]
def holOptionBind {α β : Type} (p : Option α) (f : α → Option β) : Option β :=
  p.bind f

/-- HOL `OPTION_BIND_EQUALS_OPTION` (`optionScript.sml:523-528`): the two
clauses describing when a bind fails or succeeds. -/
@[hol "hol4/src/coretypes/optionScript.sml" "OPTION_BIND_EQUALS_OPTION"]
theorem option_bind_equals_option {α β : Type} (p : Option α) (f : α → Option β) (y : β) :
    (holOptionBind p f = none ↔ p = none ∨ ∃ x, p = some x ∧ f x = none) ∧
    (holOptionBind p f = some y ↔ ∃ x, p = some x ∧ f x = some y) := by
  cases p with
  | none => simp [holOptionBind]
  | some val => simp [holOptionBind]

/-- HOL `OPTION_IGNORE_BIND_def` (`optionScript.sml:551-553`): a bind that
discards the first option's value. HOL's type letters are kept: the first
argument carries HOL's `β` and the result HOL's `α`. -/
@[hol "hol4/src/coretypes/optionScript.sml" "OPTION_IGNORE_BIND_def"]
def holIgnoreBind {β α : Type} (m1 : Option β) (m2 : Option α) : Option α :=
  holOptionBind m1 (fun _ => m2)

/-- HOL `OPTION_IGNORE_BIND_EQUALS_OPTION` (`optionScript.sml:563-570`): the two
clauses describing when an ignoring bind fails or succeeds. -/
@[hol "hol4/src/coretypes/optionScript.sml" "OPTION_IGNORE_BIND_EQUALS_OPTION"]
theorem option_ignore_bind_equals_option {α β : Type} (m1 : Option α) (m2 : Option β)
    (y : β) :
    (holIgnoreBind m1 m2 = none ↔ m1 = none ∨ m2 = none) ∧
    (holIgnoreBind m1 m2 = some y ↔ ∃ x, m1 = some x ∧ m2 = some y) := by
  cases m1 with
  | none => simp [holIgnoreBind, holOptionBind]
  | some val => simp [holIgnoreBind, holOptionBind]

/-- HOL `option_eq_some` (`miscScript.sml:3210-3214`): `LIST_CONJ` of the three
`*_EQUALS_OPTION` theorems. HOL builds it from the named theorems rather than
by a new proof, so the Lean bundle is the conjunction of the three ported
statements; the inner `∀` in the third conjunct shadows HOL's outer `y`, which
is alpha-renamed here. -/
@[hol "cakeml/misc/miscScript.sml" "option_eq_some"]
theorem option_eq_some {α β : Type} (m1 : Option α) (m2 : Option β) (y : β)
    (p : Option α) (f : α → Option β) :
    (holIgnoreBind m1 m2 = none ↔ m1 = none ∨ m2 = none) ∧
      (holIgnoreBind m1 m2 = some y ↔ ∃ x, m1 = some x ∧ m2 = some y) ∧
    (holOptionBind p f = none ↔ p = none ∨ ∃ x, p = some x ∧ f x = none) ∧
      (holOptionBind p f = some y ↔ ∃ x, p = some x ∧ f x = some y) ∧
    (∀ (x y' : Option α) (z : α),
      (x <|> y') = some z ↔ x = some z ∨ (x = none ∧ y' = some z)) := by
  refine ⟨(option_ignore_bind_equals_option m1 m2 y).1,
    (option_ignore_bind_equals_option m1 m2 y).2,
    (option_bind_equals_option p f y).1,
    (option_bind_equals_option p f y).2, ?_⟩
  intro x y' z
  exact option_choice_equals_option x y' z

end Flapjack
