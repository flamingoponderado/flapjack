module

public import Flapjack.Compiler.Backend.Semantics.BviSem.State
public import Flapjack.Compiler.Backend.Semantics.BviSem.Apply
public import Flapjack.Compiler.Backend.Semantics.BvlSem.State
public import Flapjack.FiniteMap.BroadCodec

@[expose] public section

/-!
# bviSem `bvl_to_bvi` and its component equations

Counterparts of `cakeml/compiler/backend/semantics/bviSemScript.sml`'s
`bvl_to_bvi_def` and of the `bvl_to_bvi_*` component theorems in
`bviPropsScript.sml`.  The conversion only overwrites the BVI state's `refs`,
`clock` and `ffi` from the BVL state, so each component equation holds by
construction.

Tags: the state-valued conversion carries the cross-carrier qualifier, which
records that `bvlToBvi` copies the canonical `refs` map between the two state
carriers.  The component theorems take the qualifier their own signature needs
(a standalone finite-map parameter for `_with_refs`) and a plain tag otherwise;
their statements are unchanged from the typed HOL capture.

`bvi_to_bvl` is not ported here: its HOL record literal leaves `globals`,
`compile` and `compile_oracle` at `ARB`, which needs an inhabitant for the
compiler configuration type `'c`, so it is tracked separately.
-/

namespace Flapjack.Compiler.Backend.Semantics.BviProps
open Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.BviSem Flapjack.Compiler.Backend.BvlSem

/-- Original `bvl_to_bvi_def`: carry the BVL `refs`, `clock` and `ffi` into the
    BVI state and leave every other field alone. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "bvl_to_bvi_def"
  (fmap_as_finite_support_cross_carrier :=
    (src := «BvlSem.State») (dst := BviState) (fields := [refs]))]
def bvlToBvi {C F : Type} (s : BvlSem.State C F) (t : BviState C F) : BviState C F :=
  { t with refs := s.refs, clock := s.clock, ffi := s.ffi }

/-- The field copy is exact: the BVI state built from a BVL state carries that
    state's `refs`. -/
theorem holFmapAsFiniteSupportCrossCarrierWitness_bvlToBvi {C F : Type}
    (s : BvlSem.State C F) (t : BviState C F) :
    (bvlToBvi s t).refs = s.refs := rfl

/-- Original `bvl_to_bvi_with_refs`. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_with_refs"
  (fmap_as_finite_support_parameters := [y])]
theorem bvlToBvi_with_refs {C F : Type} (x : State C F)
    (y : HolFiniteMapExact Nat (Ref Value)) (z : BviState C F) :
    bvlToBvi { x with refs := y } z = { bvlToBvi x z with refs := y } := rfl

/-- Canonical map codec roundtrip for `bvl_to_bvi_with_refs`'s `refs` input. -/
theorem holFmapAsFiniteSupportParamWitness_bvlToBvi_with_refs_y
    (y : HolFiniteMapExact Nat (Ref Value)) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad y)).lookup key = y.lookup key ∧
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad y)).finiteSupport =
      y.finiteSupport ∧
    FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad y) = y := by
  cases y
  exact ⟨rfl, rfl, rfl⟩

/-- Original `bvl_to_bvi_with_clock`. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_with_clock"]
theorem bvlToBvi_with_clock {C F : Type} (x : State C F) (y : Nat) (z : BviState C F) :
    bvlToBvi { x with clock := y } z = { bvlToBvi x z with clock := y } := rfl

/-- Original `bvl_to_bvi_with_ffi`. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_with_ffi"]
theorem bvlToBvi_with_ffi {C F : Type} (x : State C F) (y : HolFfiState F)
    (z : BviState C F) :
    bvlToBvi { x with ffi := y } z = { bvlToBvi x z with ffi := y } := rfl

/-- Original `bvl_to_bvi_code`. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_code"]
theorem bvlToBvi_code {C F : Type} (x : State C F) (y : BviState C F) :
    (bvlToBvi x y).code = y.code := rfl

/-- Original `bvl_to_bvi_clock`. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_clock"]
theorem bvlToBvi_clock {C F : Type} (x : State C F) (y : BviState C F) :
    (bvlToBvi x y).clock = x.clock := rfl

/-- Original `bvi_to_bvl_refs`: the conversion carries the BVI state's
    references. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvi_to_bvl_refs"]
theorem bviToBvl_refs {C F : Type} (x : BviState C F) :
    (toBvl x).refs = x.refs := rfl

/-- Original `bvi_to_bvl_code`: the conversion keeps the code tree's shape and
    replaces every payload with HOL's `ARB` at the BVL payload type, the same
    fixed unspecified value the definition uses. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvi_to_bvl_code"]
theorem bviToBvl_code {C F : Type} (x : BviState C F) :
    (toBvl x).code =
      sptMap (fun _ => @Flapjack.holArb (Nat × Bvl.Exp) ⟨(0, Bvl.Exp.var 0)⟩) x.code := rfl

/-- Original `bvi_to_bvl_clock`: the conversion carries the BVI state's clock. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvi_to_bvl_clock"]
theorem bviToBvl_clock {C F : Type} (x : BviState C F) :
    (toBvl x).clock = x.clock := rfl

/-- Original `bvi_to_bvl_ffi`: the conversion carries the BVI state's FFI
    state. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvi_to_bvl_ffi"]
theorem bviToBvl_ffi {C F : Type} (x : BviState C F) :
    (toBvl x).ffi = x.ffi := rfl

/-- Original `bvi_to_bvl_to_bvi_with_ffi`: converting to BVL, replacing the
    FFI state and converting back returns the BVI state with that FFI state. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml"
  "bvi_to_bvl_to_bvi_with_ffi"]
theorem bviToBvl_toBvi_with_ffi {C F : Type} (x : BviState C F) (f : HolFfiState F) :
    bvlToBvi { toBvl x with ffi := f } x = { x with ffi := f } := rfl

/-- Original `bvl_to_bvi_id`: converting a BVI state to BVL and back is the
    identity. -/
@[hol "cakeml/compiler/backend/semantics/bviPropsScript.sml" "bvl_to_bvi_id"]
theorem bvlToBvi_id {C F : Type} (s : BviState C F) : bvlToBvi (toBvl s) s = s := rfl

end Flapjack.Compiler.Backend.Semantics.BviProps
