module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.SubmapRel
public import Flapjack.Compiler.Backend.Semantics.ClosSem.EvaluateExact
import Flapjack.Compiler.Backend.Semantics.ClosSem.CodeExtensionEvaluate
@[expose] public section

/-! Evaluation under finite-map code extension. -/
namespace Flapjack.Compiler.Backend.ClosProps
open Flapjack Flapjack.Compiler.Backend.ClosSem

namespace EvaluateCodeSubmapPort
/-- The closure state uses the canonical finite-map representation. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ state : StateBroad C F, (State.ofBroad state).toBroad = state) ∧
      (∀ state : State C F, State.ofBroad state.toBroad = state) :=
  ClosSem.holFmapAsFiniteSupportWitness
end EvaluateCodeSubmapPort

/-- Evaluation and application preserve non-type-error results under a safe code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "evaluate_code_SUBMAP"
  (fmap_as_finite_support := [refs, code])]
theorem evaluate_codeSubmap {C F A B : Type} [Nonempty A] [Nonempty B] :
    (∀ (p : List ClosLang.Exp × List Value × State C F) x y z1 r s1 (_s2 : A) z2,
      p = (x, y, z1) ∧ evaluate x y z1 = (r, s1) ∧
      r ≠ .err (.abort .typeError) ∧ CodeExtension z1 z2 →
      ∃ s2, evaluate x y z2 = (r, s2) ∧ CodeExtension s1 s2) ∧
    (∀ w x y (z1 : State C F) r s1 (_s2 : B) z2,
      evaluateApp w x y z1 = (r, s1) ∧
      r ≠ .err (.abort .typeError) ∧ CodeExtension z1 z2 →
      ∃ s2, evaluateApp w x y z2 = (r, s2) ∧ CodeExtension s1 s2) := by
  constructor
  · intro p x y z1 r s1 unused z2 h
    exact (evaluate_codeExtension (C := C) (F := F)).1 x z1 y z2 r s1 h.2.1 h.2.2.1 h.2.2.2
  · intro w x y z1 r s1 unused z2 h
    exact (evaluate_codeExtension (C := C) (F := F)).2 (z1.clock + 1)
      w x y z1 z2 r s1 (by omega) h.1 h.2.1 h.2.2
def maptoBroadlookup {κ β : Type} (code : HolFiniteMapExact κ (Nat × β)) :
    κ → Option (Nat × β) :=
  code.lookup

def mapofBroad {κ β : Type} (lookup : κ → Option (Nat × β))
    (support : ∃ keys : List κ, ∀ key, lookup key ≠ none → key ∈ keys) :
    HolFiniteMapExact κ (Nat × β) :=
  ⟨lookup, support⟩

/-- The source code map has the canonical lookup/support roundtrip. -/
theorem holFmapAsFiniteSupportParamWitness_findCode_submap_code1 {κ β : Type}
    (code1 : HolFiniteMapExact κ (Nat × β)) :
    mapofBroad (maptoBroadlookup code1) code1.finiteSupport = code1 := by
  cases code1
  rfl

/-- Original `find_code_SUBMAP`: growing a code map by submap keeps every
    successful code lookup. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "find_code_SUBMAP"
  (fmap_as_finite_support_parameters := [code1])]
theorem findCode_submap {κ α β : Type} (location : κ) (args : List α)
    (code1 : HolFiniteMapExact κ (Nat × β)) (code2 : HolFiniteMapExact κ (Nat × β))
    {p : List α × β}
    (found : findCode location args code1 = some p) (sub : code1.submap code2) :
    findCode location args code2 = some p := by
  cases entry : code1.lookup location with
  | none => simp [findCode, entry] at found
  | some pair =>
    have entry2 : code2.lookup location = some pair := sub location pair entry
    simp [findCode, entry, entry2] at found ⊢
    exact found

/-- Original `find_code_SUBMAP_rel`: a code lookup in the source state succeeds
    unchanged in the target state of a safe code extension. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "find_code_SUBMAP_rel"
  (fmap_as_finite_support := [refs, code])]
theorem findCode_codeExtension {C F : Type} (location : Nat) (args : List ClosLang.Exp)
    (z1 z2 : State C F) {p : List ClosLang.Exp × ClosLang.Exp}
    (found : findCode location args z1.code = some p) (rel : CodeExtension z1 z2) :
    findCode location args z2.code = some p :=
  findCode_submap location args z1.code z2.code found rel.2.1

/-- Original `SUBMAP_rel_EX`: a safe code extension exposes a code map that the
    source state is a submap of, with everything else unchanged. -/
@[hol "cakeml/compiler/backend/semantics/closPropsScript.sml" "SUBMAP_rel_EX"
  (fmap_as_finite_support := [refs, code])]
theorem codeExtension_exists_code {C F : Type} (z1 z2 : State C F)
    (rel : CodeExtension z1 z2) :
    ∃ code, z2 = { z1 with code := code } ∧ z1.code.submap code :=
  ⟨z2.code, rel.1, rel.2.1⟩

end Flapjack.Compiler.Backend.ClosProps
