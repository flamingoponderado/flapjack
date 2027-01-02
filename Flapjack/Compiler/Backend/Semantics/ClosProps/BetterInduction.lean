module

public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateExact
public import Flapjack.Compiler.Backend.Semantics.ClosSem.AltSize

@[expose] public section

/-! Better-founded induction principle for closure evaluation. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosSem Flapjack.Compiler.Backend.ClosLang

namespace BetterInductionPort
/-- The closure state uses the canonical finite-map representation. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : StateBroad C F, (State.ofBroad s).toBroad = s) ∧
      (∀ s : State C F, State.ofBroad s.toBroad = s) :=
  ClosSem.holFmapAsFiniteSupportWitness
end BetterInductionPort

/-- Original `evaluate_better_ind` (`closPropsScript.sml:69`): simultaneous
induction on the closure clock and expression/argument measure. P1 and P2 are
HOL's free variables. Their types follow the typed capture.
Length note: HOL is 32 lines (69-100). The Lean module is 120 lines including
docstring, proof and witness (about 3.8x, disclosed over 2x). -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "evaluate_better_ind"
  (fmap_as_finite_support := [refs, code])]
theorem evaluateBetterInd {C F : Type}
    (P1 : List ClosLang.Exp → State C F → Prop)
    (P2 : List Value → State C F → Prop) :
    (∀ (xs : List ClosLang.Exp) (s1 : State C F),
      (∀ (ys : List ClosLang.Exp) (s2 : State C F),
          s2.clock ≤ s1.clock ∧
            (s2.clock = s1.clock → exp3AltSizeHOL ys < exp3AltSizeHOL xs) →
          P1 ys s2) →
      (∀ (args : List Value) (s2 : State C F),
          s2.clock ≤ s1.clock ∧
            (s2.clock = s1.clock → args.length < exp3AltSizeHOL xs) →
          P2 args s2) →
      P1 xs s1) ∧
    (∀ (args : List Value) (s1 : State C F),
      (∀ (ys : List ClosLang.Exp) (s2 : State C F),
          s2.clock ≤ s1.clock ∧
            (s2.clock = s1.clock → exp3AltSizeHOL ys < args.length) →
          P1 ys s2) →
      (∀ (args' : List Value) (s2 : State C F),
          s2.clock ≤ s1.clock ∧
            (s2.clock = s1.clock → args'.length < args.length) →
          P2 args' s2) →
      P2 args s1) →
    (∀ (xs : List ClosLang.Exp) (s1 : State C F), P1 xs s1) ∧
      ∀ (args : List Value) (s1 : State C F), P2 args s1 := by
  intro h
  rcases h with ⟨h1, h2⟩
  let Q : List ClosLang.Exp ⊕ List Value → State C F → Prop := fun x s =>
    match x with
    | .inl xs => P1 xs s
    | .inr args => P2 args s
  let measure : List ClosLang.Exp ⊕ List Value → Nat := fun x =>
    match x with
    | .inl xs => exp3AltSizeHOL xs
    | .inr args => args.length
  have main : ∀ k : Nat, ∀ (s : State C F), s.clock = k →
      ∀ x : List ClosLang.Exp ⊕ List Value, Q x s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k clockIH =>
      have inner : ∀ m : Nat, ∀ (x : List ClosLang.Exp ⊕ List Value)
          (s : State C F), s.clock = k → measure x = m → Q x s := by
        intro m
        induction m using Nat.strongRecOn with
        | ind m measureIH =>
          intro x s clockEq hmeasure
          cases x with
          | inl xs =>
            dsimp only [Q]
            apply h1 xs s
            · intro ys s2 ⟨hle, hlt⟩
              rcases lt_or_eq_of_le hle with hclocklt | hclockeq
              · exact clockIH s2.clock (by omega) s2 rfl (.inl ys)
              · change Q (.inl ys) s2
                have hlt' : measure (.inl ys) < measure (.inl xs) := hlt hclockeq
                exact measureIH (measure (.inl ys))
                  (by simpa [measure, hmeasure] using hlt') (.inl ys) s2
                  (hclockeq.trans clockEq) rfl
            · intro args s2 ⟨hle, hlt⟩
              rcases lt_or_eq_of_le hle with hclocklt | hclockeq
              · exact clockIH s2.clock (by omega) s2 rfl (.inr args)
              · change Q (.inr args) s2
                have hlt' : measure (.inr args) < measure (.inl xs) := hlt hclockeq
                exact measureIH (measure (.inr args))
                  (by simpa [measure, hmeasure] using hlt') (.inr args) s2
                  (hclockeq.trans clockEq) rfl
          | inr args =>
            dsimp only [Q]
            apply h2 args s
            · intro ys s2 ⟨hle, hlt⟩
              rcases lt_or_eq_of_le hle with hclocklt | hclockeq
              · exact clockIH s2.clock (by omega) s2 rfl (.inl ys)
              · change Q (.inl ys) s2
                have hlt' : measure (.inl ys) < measure (.inr args) := hlt hclockeq
                exact measureIH (measure (.inl ys))
                  (by simpa [measure, hmeasure] using hlt') (.inl ys) s2
                  (hclockeq.trans clockEq) rfl
            · intro args' s2 ⟨hle, hlt⟩
              rcases lt_or_eq_of_le hle with hclocklt | hclockeq
              · exact clockIH s2.clock (by omega) s2 rfl (.inr args')
              · change Q (.inr args') s2
                have hlt' : measure (.inr args') < measure (.inr args) := hlt hclockeq
                exact measureIH (measure (.inr args'))
                  (by simpa [measure, hmeasure] using hlt') (.inr args') s2
                  (hclockeq.trans clockEq) rfl
      intro s clockEq x
      exact inner (measure x) x s clockEq rfl
  constructor
  · intro xs s1
    exact main s1.clock s1 rfl (.inl xs)
  · intro args s1
    exact main s1.clock s1 rfl (.inr args)

end Flapjack.Compiler.Backend.ClosProps
