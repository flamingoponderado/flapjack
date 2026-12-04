module

public import Flapjack.Compiler.Backend.Semantics.BviSem.State
public import Flapjack.Compiler.Backend.Semantics.BvlSem.State

@[expose] public section

/-!
# bviSem `bvl_to_bvi` and its component equations

Counterparts of `cakeml/compiler/backend/semantics/bviSemScript.sml`'s
`bvl_to_bvi_def` and of the `bvl_to_bvi_*` component theorems in
`bviPropsScript.sml`.  The conversion only overwrites the BVI state's `refs`,
`clock` and `ffi` from the BVL state, so each component equation holds by
construction.

Tags withheld: both operands are state carriers whose `refs` field is the
canonical `HolFiniteMapExact` translation of a HOL `|->`, so a faithful record
needs a qualifier that spans two carriers.  `fmap_as_finite_support` requires a
single owning carrier and `fmap_as_finite_support_relation` is restricted to
Prop-valued relations, while the declaration returns a state.  The same gap is
tracked for the state-valued `ext_def`/`bst_def` conversions, so these
declarations are landed untagged until that qualifier is reviewed.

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
theorem bvlToBvi_with_refs {C F : Type} (x : State C F)
    (y : HolFiniteMapExact Nat (Ref Value)) (z : BviState C F) :
    bvlToBvi { x with refs := y } z = { bvlToBvi x z with refs := y } := rfl

/-- Original `bvl_to_bvi_with_clock`. -/
theorem bvlToBvi_with_clock {C F : Type} (x : State C F) (y : Nat) (z : BviState C F) :
    bvlToBvi { x with clock := y } z = { bvlToBvi x z with clock := y } := rfl

/-- Original `bvl_to_bvi_with_ffi`. -/
theorem bvlToBvi_with_ffi {C F : Type} (x : State C F) (y : HolFfiState F)
    (z : BviState C F) :
    bvlToBvi { x with ffi := y } z = { bvlToBvi x z with ffi := y } := rfl

/-- Original `bvl_to_bvi_code`. -/
theorem bvlToBvi_code {C F : Type} (x : State C F) (y : BviState C F) :
    (bvlToBvi x y).code = y.code := rfl

/-- Original `bvl_to_bvi_clock`. -/
theorem bvlToBvi_clock {C F : Type} (x : State C F) (y : BviState C F) :
    (bvlToBvi x y).clock = x.clock := rfl

end Flapjack.Compiler.Backend.Semantics.BviProps
