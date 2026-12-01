import Flapjack.Pancake.Semantics.PanSem.StateExactFiniteMap

open Flapjack Pancake
open PanSemStateFiniteExact

set_option linter.unusedVariables false

example {width : Nat} [NeZero width] {σ : Type}
    (state : PanSemStateFiniteExact width σ) (kind : VarKind) (name : PanLang.MlS)
    (value : ValueHOL width) (handler : Option (PanLang.MlS × PanLang.MlS × Nat))
    (h : (match some (some (kind, name), handler) with
      | none => (0 : Nat)
      | some (none, _) => 1
      | some (some (k2, n2), _) =>
          if isValidValueHOLExact state.toExact k2 n2 value = true then 2 else 3) = 7) :
    True := by
  rw [← isValidValueHOLFinite_eq] at h
  trivial

example {width : Nat} [NeZero width] {σ : Type}
    (state : PanSemStateFiniteExact width σ) (kind : VarKind) (name : PanLang.MlS)
    (value : ValueHOL width) (handler : Option (PanLang.MlS × PanLang.MlS × Nat))
    (h : (match some (some (kind, name), handler) with
      | none => (0 : Nat)
      | some (none, _) => 1
      | some (some (kind, name), _) =>
          if isValidValueHOLExact state.toExact kind name value = true then 2 else 3) = 7) :
    True := by
  simp only [] at h
  rw [← isValidValueHOLFinite_eq] at h
  trivial
