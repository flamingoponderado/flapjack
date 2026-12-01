module

public import Flapjack.Pancake.Semantics.PanItree.BState

@[expose] public section

namespace Flapjack

open Flapjack.Pancake.PanLang

theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

theorem holFmapAsFiniteSupportRelationWitness_PanBStateFiniteExact
    {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (PanBStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanBStateFiniteExact width,
        PanBStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanBStateFiniteExact.holFmapAsFiniteSupportWitness

theorem holEmptyLocalsDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.emptyLocalsHOLFinite s =
          { s with locals := HolFiniteMapExact.empty }) ∧
      ∀ (s : PanBStateFiniteExact width),
        emptyLocalsBState s = { s with locals := HolFiniteMapExact.empty } :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem holSetVarDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.setVarHOLFinite v value s =
          { s with locals := s.locals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setVarBState v value s = { s with locals := s.locals.update (v, value) } :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem holSetGlobalDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.setGlobalHOLFinite v value s =
          { s with globals := s.globals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setGlobalBState v value s = { s with globals := s.globals.update (v, value) } :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem holSetKvarDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (kind : VarKind) (v : MlS) (value : ValueHOL width)
        (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.setKvarHOLFinite kind v value s =
          match kind with
          | .local => PanSemStateFiniteExact.setVarHOLFinite v value s
          | .global => PanSemStateFiniteExact.setGlobalHOLFinite v value s) ∧
      ∀ (kind : VarKind) (v : MlS) (value : ValueHOL width)
        (s : PanBStateFiniteExact width),
        setKvarBState kind v value s =
          match kind with
          | .local => setVarBState v value s
          | .global => setGlobalBState v value s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem holLookupKvarDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (kind : VarKind) (v : MlS) (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.lookupKvarHOLFinite kind v s =
          match kind with
          | .local => s.locals.lookup v
          | .global => s.globals.lookup v) ∧
      ∀ (kind : VarKind) (v : MlS) (s : PanBStateFiniteExact width),
        lookupKvarBState kind v s =
          match kind with
          | .local => s.locals.lookup v
          | .global => s.globals.lookup v :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem holIsValidValueDefs {width : Nat} {σ : Type} [NeZero width]
    {panSemValueWidth : Nat} [NeZero panSemValueWidth]
    {bstateValueWidth : Nat} [NeZero bstateValueWidth] :
    (∀ (s : PanSemStateFiniteExact width σ) (kind : VarKind) (v : MlS)
        (value : ValueHOL panSemValueWidth),
        PanSemStateFiniteExact.isValidValueHOLFinite s kind v value =
          match PanSemStateFiniteExact.lookupKvarHOLFinite kind v s with
          | some existing => shapeEqHOL (shapeOfHOLExact value) (shapeOfHOLExact existing)
          | none => false) ∧
      ∀ (s : PanBStateFiniteExact width) (kind : VarKind) (v : MlS)
        (value : ValueHOL bstateValueWidth),
        isValidValueBState s kind v value =
          match lookupKvarBState kind v s with
          | some existing => shapeEqHOL (shapeOfHOLExact value) (shapeOfHOLExact existing)
          | none => false :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩


theorem holKvarDefs2 {width : Nat} {σ₁ : Type} {σ₂ : Type} [NeZero width]
    {panSemValueWidth : Nat} [NeZero panSemValueWidth]
    {bstateValueWidth : Nat} [NeZero bstateValueWidth] :
    ((∀ (s : PanSemStateFiniteExact width σ₁) (kind : VarKind) (v : MlS)
        (value : ValueHOL panSemValueWidth),
        PanSemStateFiniteExact.isValidValueHOLFinite s kind v value =
          match PanSemStateFiniteExact.lookupKvarHOLFinite kind v s with
          | some existing => shapeEqHOL (shapeOfHOLExact value) (shapeOfHOLExact existing)
          | none => false) ∧
      ∀ (s : PanBStateFiniteExact width) (kind : VarKind) (v : MlS)
        (value : ValueHOL bstateValueWidth),
        isValidValueBState s kind v value =
          match lookupKvarBState kind v s with
          | some existing => shapeEqHOL (shapeOfHOLExact value) (shapeOfHOLExact existing)
          | none => false) ∧
    ((∀ (kind : VarKind) (v : MlS) (value : ValueHOL width)
        (s : PanSemStateFiniteExact width σ₂),
        PanSemStateFiniteExact.setKvarHOLFinite kind v value s =
          match kind with
          | .local => PanSemStateFiniteExact.setVarHOLFinite v value s
          | .global => PanSemStateFiniteExact.setGlobalHOLFinite v value s) ∧
      ∀ (kind : VarKind) (v : MlS) (value : ValueHOL width)
        (s : PanBStateFiniteExact width),
        setKvarBState kind v value s =
          match kind with
          | .local => setVarBState v value s
          | .global => setGlobalBState v value s) ∧
    ((∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ₂),
        PanSemStateFiniteExact.setVarHOLFinite v value s =
          { s with locals := s.locals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setVarBState v value s = { s with locals := s.locals.update (v, value) }) ∧
    ((∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ₂),
        PanSemStateFiniteExact.setGlobalHOLFinite v value s =
          { s with globals := s.globals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setGlobalBState v value s = { s with globals := s.globals.update (v, value) }) ∧
    ((∀ (kind : VarKind) (v : MlS) (s : PanSemStateFiniteExact width σ₂),
        PanSemStateFiniteExact.lookupKvarHOLFinite kind v s =
          match kind with
          | .local => s.locals.lookup v
          | .global => s.globals.lookup v) ∧
      ∀ (kind : VarKind) (v : MlS) (s : PanBStateFiniteExact width),
        lookupKvarBState kind v s =
          match kind with
          | .local => s.locals.lookup v
          | .global => s.globals.lookup v) :=
  ⟨holIsValidValueDefs, holSetKvarDefs, holSetVarDefs, holSetGlobalDefs,
    holLookupKvarDefs⟩

end Flapjack
