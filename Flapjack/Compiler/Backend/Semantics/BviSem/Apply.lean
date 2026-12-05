module

public import Flapjack.Compiler.Backend.Semantics.BviSem.Install
public import Flapjack.Compiler.Backend.Semantics.BvlSem.Apply
public import Flapjack.Misc.Sptree.Map
public import Flapjack.HolArb

@[expose] public section

/-! Source-shaped BVI primitive application. -/
namespace Flapjack.Compiler.Backend.BviSem
open Flapjack.Compiler.Backend.BvlSem

/-- Original `bvi_to_bvl_def`: the BVL state the source fallback dispatcher
uses. The record literal names only `refs`, `clock`, `code` and `ffi`; HOL
leaves `globals`, `compile` and `compile_oracle` at `ARB`, which this port
takes from one arbitrary BVL state whose own fields are also arbitrary, and
the per-payload `ARB` at the BVL code type is one fixed unspecified value. The
`refs` field is copied between the two canonical `HolFiniteMapExact` state
carriers, recorded by the cross-carrier qualifier; the `ARB` instances are
supplied explicitly, so the definition needs no inhabitant qualifier. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "bvi_to_bvl_def"
  (fmap_as_finite_support_cross_carrier :=
    (src := BviState) (dst := «BvlSem.State») (fields := [refs]))]
noncomputable def toBvl {C F : Type} (s : BviState C F) : BvlSem.State C F :=
  let config := (s.compileOracle 0).1
  let arbitraryCode : Nat × Bvl.Exp := @Flapjack.holArb (Nat × Bvl.Exp) ⟨(0, .var 0)⟩
  let seed : BvlSem.State C F :=
    ⟨[], s.refs, 0, (fun _ _ => none), (fun _ => (config, [])), .ln, s.ffi⟩
  let arbitrary := @Flapjack.holArb (BvlSem.State C F) ⟨seed⟩
  ⟨arbitrary.globals, s.refs, s.clock, arbitrary.compile, arbitrary.compileOracle,
    sptMap (fun _ => arbitraryCode) s.code, s.ffi⟩

/-- The cross-carrier witness for `toBvl`: the conversion copies the BVI
state's `refs` into the BVL state, so projecting them back returns the source
map. -/
theorem holFmapAsFiniteSupportCrossCarrierWitness_toBvl {C F : Type}
    (s : BviState C F) : (toBvl s : BvlSem.State C F).refs = s.refs := rfl

/-- Construct the same fallback state over explicit lookup views. The
arbitrary fields and code-tree payload follow the original record construction. -/
noncomputable def broadToBvl {C F : Type} (s : BviStateBroad C F) : BvlSem.StateBroad C F :=
  let config := (s.compileOracle 0).1
  let arbitraryCode : Nat × Bvl.Exp := @Flapjack.holArb (Nat × Bvl.Exp) ⟨(0, .var 0)⟩
  let seed : BvlSem.State C F :=
    ⟨[], ⟨s.refs, s.refsFiniteSupport⟩, 0, (fun _ _ => none),
      (fun _ => (config, [])), .ln, s.ffi⟩
  let arbitrary := @Flapjack.holArb (BvlSem.State C F) ⟨seed⟩
  ⟨arbitrary.globals, s.refs, s.refsFiniteSupport, s.clock,
    arbitrary.compile, arbitrary.compileOracle, sptMap (fun _ => arbitraryCode) s.code, s.ffi⟩

/-- Fallback-state construction commutes with exposing reference lookups. -/
theorem holFmapAsFiniteSupportConversionWitness_toBvl {C F : Type} (s : BviState C F) :
    (toBvl s).toBroad = broadToBvl s.toBroad := by
  cases s
  rfl

/-- Copying the shared fields back from the fallback input leaves the BVI
state unchanged. This is Flapjack infrastructure for dispatcher proofs. -/
theorem fromBvl_toBvl {C F : Type} (s : BviState C F) : fromBvl (toBvl s) s = s := by
  cases s
  rfl

/-- Dispatch a non-install operation through the BVI-specific cases or BVL
fallback. This is Flapjack infrastructure for the source dispatcher. -/
noncomputable def doAppFallback {C F : Type} (op : ClosLang.Op) (args : List Value) (s : BviState C F) :
    Flapjack.SemanticPrimitivesHOL.Result (Value × BviState C F) ExnOrRet :=
  match doAppAux op args s with
    | none => .err (.abort .typeError)
    | some (some pair) => .val pair
    | some none => match BvlSem.doApp op args (toBvl s) with
      | .val (value, next) => .val (value, fromBvl next s)
      | .err (.abort error) => .err (.abort error)
      | .err (.raise value) => .err (.raise (.exn value))

namespace ApplyCarrier
/-- The BVI reference carrier and its finite-support view roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : BviStateBroad C F, (BviState.ofBroad s).toBroad = s) ∧
      (∀ s : BviState C F, BviState.ofBroad s.toBroad = s) :=
  BviSem.holFmapAsFiniteSupportWitness
end ApplyCarrier

/-- The complete BVI primitive dispatcher. -/
@[hol "cakeml/compiler/backend/semantics/bviSemScript.sml" "do_app_def"
  (fmap_as_finite_support := [refs])]
noncomputable def doApp {C F : Type} (op : ClosLang.Op) (args : List Value) (s : BviState C F) :
    Flapjack.SemanticPrimitivesHOL.Result (Value × BviState C F) ExnOrRet :=
  match op with
  | .install => doInstall args s
  | _ => doAppFallback op args s


end Flapjack.Compiler.Backend.BviSem
