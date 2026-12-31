module

public import Flapjack.Compiler.Backend.Semantics.ClosSem
public import Flapjack.Compiler.Backend.ClosLang.Syntax

@[expose] public section

/-! Induction principle for closure-language values. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosSem Flapjack.Compiler.Backend.ClosLang

/-- Original `v_ind` (`closPropsScript.sml:536`): the value induction
principle with `EVERY P` on list fields rendered as membership universals.
HOL's `P : v -> bool` is `P : Value → Prop`; constructors keep HOL's binder
order and the seven conjuncts form one implication premise.
Length note: HOL is 9 lines (536-544); the Lean module is 56 lines including
docstring and proof (about 6.2x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "v_ind"]
theorem valueInd (P : Value → Prop) :
    (∀ (i : Int), P (.number i)) ∧
      (∀ (c : BitVec 64), P (.word64 c)) ∧
      (∀ (l : List Value), (∀ x ∈ l, P x) → ∀ (n : Nat), P (.block n l)) ∧
      (∀ (l : List (BitVec 8)), P (.byteVector l)) ∧
      (∀ (b : Bool) (n : Nat), P (.refPtr b n)) ∧
      (∀ (l l0 : List Value), (∀ x ∈ l, P x) ∧ (∀ x ∈ l0, P x) →
        ∀ (e : ClosLang.Exp) (n : Nat) (o : Option Nat), P (.closure o l l0 n e)) ∧
      (∀ (l l0 : List Value), (∀ x ∈ l, P x) ∧ (∀ x ∈ l0, P x) →
        ∀ (n : Nat) (l1 : List (Nat × ClosLang.Exp)) (o : Option Nat),
          P (.recclosure o l l0 l1 n)) →
      ∀ (v : Value), P v := by
  intro h v
  refine Value.rec (motive_1 := P)
    (motive_2 := fun l => ∀ x ∈ l, P x) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v
  · intro i
    exact h.1 i
  · intro c
    exact h.2.1 c
  · intro n l ih
    exact h.2.2.1 l ih n
  · intro l
    exact h.2.2.2.1 l
  · intro b n
    exact h.2.2.2.2.1 b n
  · intro o l l0 n e ih ih0
    exact h.2.2.2.2.2.1 l l0 ⟨ih, ih0⟩ e n o
  · intro o l l0 l1 n ih ih0
    exact h.2.2.2.2.2.2 l l0 ⟨ih, ih0⟩ n l1 o
  · intro x hx
    simp at hx
  · intro head tail ihHead ihTail x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ihHead
    · exact ihTail x hx

end Flapjack.Compiler.Backend.ClosProps
