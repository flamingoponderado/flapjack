module

public import Flapjack.Pancake.Semantics.PanItree.BState

@[expose] public section

/-!
# The `pan_itreeSem` accessor-definition bundles

HOL `pan_itreeSemScript.sml:37-76` states the accessor definitions of the
`bstate` carrier together with their `panSem` counterparts:
`empty_locals_defs = CONJ panSemTheory.empty_locals_def empty_locals_def` and
so on, and `kvar_defs2` is the `LIST_CONJ` of five of those bundles.  Each
conjunct is the body equation of an already tagged exact definition, so the
proofs here are the conjunction introduction of `rfl` facts.

HOL's `CONJ`/`LIST_CONJ` share only same-named type variables between the
conjuncts, which matters for two of the bundles.  In `is_valid_value_defs`
the `panSem` conjunct's free variables are `α` (state word width), `β` (its
FFI type) and `γ` (the candidate value width), while the `bstate` conjunct's
are `α` and `β` (its candidate value width); conjoining them makes the
`panSem` FFI type and the `bstate` candidate width the same variable `β`.
Since Lean renders HOL's `'ffi` as a host type `σ : Type` and HOL's word
dimensions as `Nat` widths, that single HOL variable cannot be shared, so the
Lean statement binds `σ` and `bstateValueWidth` independently (the rendering
is slightly more general, as the word qualifier's convention requires).
`kvar_defs2` likewise keeps its first bundle's FFI type (`σ₁`) apart from the
FFI type shared by the other four (`σ₂`), exactly as HOL's `LIST_CONJ` does.

The tagged theorems carry `fmap_as_finite_support_relation` because their
statements relate the four translated `|->` fields of `PanBStateFiniteExact`
and `PanSemStateFiniteExact` (both carriers are named), and
`words_as_type_indexed_bitvec` for HOL's type-indexed `'a word`/`'ffi`.
`h_prog_simple_defs` is deliberately not ported: it is a redundant
`LIST_CONJ` of equations that are already tagged individually.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang

/-- Canonical `PanSemStateFiniteExact` roundtrip for this module's
    `fmap_as_finite_support_relation` qualifiers. -/
theorem holFmapAsFiniteSupportRelationWitness_PanSemStateFiniteExact
    {width : Nat} {σ : Type} [NeZero width] :
    (∀ (state : PanSemStateExact width σ) (h : state.FiniteSupport),
        (PanSemStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanSemStateFiniteExact width σ,
        PanSemStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanSemStateFiniteExact.holFmapAsFiniteSupportWitness

/-- Canonical `PanBStateFiniteExact` roundtrip for this module's
    `fmap_as_finite_support_relation` qualifiers. -/
theorem holFmapAsFiniteSupportRelationWitness_PanBStateFiniteExact
    {width : Nat} [NeZero width] :
    (∀ (state : PanBStateExact width) (h : state.FiniteSupport),
        (PanBStateFiniteExact.ofExact state h).toExact = state) ∧
      (∀ state : PanBStateFiniteExact width,
        PanBStateFiniteExact.ofExact state.toExact state.toExact_finiteSupport = state) :=
  PanBStateFiniteExact.holFmapAsFiniteSupportWitness

/-- HOL `empty_locals_defs` (`pan_itreeSemScript.sml:37`): the `panSem` and
    `bstate` `empty_locals` equations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "empty_locals_defs" 37
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holEmptyLocalsDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.emptyLocalsHOLFinite s =
          { s with locals := HolFiniteMapExact.empty }) ∧
      ∀ (s : PanBStateFiniteExact width),
        emptyLocalsBState s = { s with locals := HolFiniteMapExact.empty } :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- HOL `set_var_defs` (`pan_itreeSemScript.sml:44`): the `panSem` and `bstate`
    `set_var` equations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_var_defs" 44
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holSetVarDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.setVarHOLFinite v value s =
          { s with locals := s.locals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setVarBState v value s = { s with locals := s.locals.update (v, value) } :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- HOL `set_global_defs` (`pan_itreeSemScript.sml:51`): the `panSem` and
    `bstate` `set_global` equations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_global_defs" 51
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
theorem holSetGlobalDefs {width : Nat} {σ : Type} [NeZero width] :
    (∀ (v : MlS) (value : ValueHOL width) (s : PanSemStateFiniteExact width σ),
        PanSemStateFiniteExact.setGlobalHOLFinite v value s =
          { s with globals := s.globals.update (v, value) }) ∧
      ∀ (v : MlS) (value : ValueHOL width) (s : PanBStateFiniteExact width),
        setGlobalBState v value s = { s with globals := s.globals.update (v, value) } :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- HOL `set_kvar_defs` (`pan_itreeSemScript.sml:58`): the `panSem` and
    `bstate` `set_kvar` equations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "set_kvar_defs" 58
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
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

/-- HOL `lookup_kvar_defs` (`pan_itreeSemScript.sml:65`): the `panSem` and
    `bstate` `lookup_kvar` equations. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "lookup_kvar_defs" 65
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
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

/-- HOL `is_valid_value_defs` (`pan_itreeSemScript.sml:74`): the `panSem` and
    `bstate` `is_valid_value` equations.  HOL's `CONJ` identifies the `panSem`
    FFI type variable with the `bstate` candidate-width variable (`β`); the
    Lean statement binds them as `σ` and `bstateValueWidth`, because the FFI
    carrier is a host type while a word dimension is a `Nat` (the standard
    word translation), and keeps the `panSem` candidate width `γ` separate as
    `panSemValueWidth`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "is_valid_value_defs" 74
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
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

/-- HOL `kvar_defs2` (`pan_itreeSemScript.sml:76`): `LIST_CONJ
    [is_valid_value_defs, set_kvar_defs, set_var_defs, set_global_defs,
    lookup_kvar_defs]` in that order.  HOL shares type variables across the
    conjuncts by name, so the first bundle keeps its own FFI type (`β`, here
    `σ₁`) while the other four share `'ffi` (`σ₂`); the nested conjunction is
    HOL's right-nested `LIST_CONJ` shape. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "kvar_defs2" 76
  (fmap_as_finite_support_relation :=
    [PanBStateFiniteExact.locals, PanBStateFiniteExact.globals,
      PanBStateFiniteExact.code, PanBStateFiniteExact.eshapes,
      PanSemStateFiniteExact.locals, PanSemStateFiniteExact.globals,
      PanSemStateFiniteExact.code, PanSemStateFiniteExact.eshapes])
  (words_as_type_indexed_bitvec)]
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
