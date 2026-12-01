import Flapjack.Pancake.Semantics.PanSem.StateExactFiniteMap

open Flapjack Pancake
open PanSemStateFiniteExact

example {width : Nat} [NeZero width] {σ : Type}
    (state : PanSemStateFiniteExact width σ) (kind : VarKind) (name : PanLang.MlS)
    (value : ValueHOL width)
    (h : isValidValueHOLExact state.toExact kind name value = true) :
    isValidValueHOLFinite state kind name value = true := by
  rw [← isValidValueHOLFinite_eq] at h
  exact h

example {width : Nat} [NeZero width] {σ : Type}
    (state : PanSemStateFiniteExact width σ) (kind : VarKind) (name : PanLang.MlS)
    (value : ValueHOL width) (b : Bool)
    (h : (if isValidValueHOLExact state.toExact kind name value = true then 2 else 3)
      = (7 : Nat)) :
    True := by
  rw [← isValidValueHOLFinite_eq] at h
  trivial

example {width : Nat} [NeZero width] {σ : Type}
    (state : PanSemStateFiniteExact width σ) (kind : VarKind) (name : PanLang.MlS)
    (value : ValueHOL width) (handler : Option (PanLang.MlS × PanLang.MlS × Nat))
    (h : (match handler with
      | none => (0 : Nat)
      | some (_, _) =>
          if isValidValueHOLExact state.toExact kind name value = true then 2 else 3) = 7) :
    True := by
  rw [← isValidValueHOLFinite_eq] at h
  trivial
