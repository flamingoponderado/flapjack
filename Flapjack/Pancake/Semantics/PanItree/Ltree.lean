module

public import Flapjack.Pancake.Semantics.PanItree.Handlers
public import Flapjack.FfiHOL

@[expose] public section

/-!
# `pan_itreeSem`: `ltree` and `div`

HOL `pan_itreeSemScript.sml:1537-1637` defines the `ltree` observation, which
drives an interaction tree through the FFI oracle, and `div`, which says the
observation never reaches a `Ret`.

`ltree` is `itree_iter` over the pair (tree, FFI state): a `Ret` stays, a `Tau`
steps, and a `Vis` asks the oracle.  A length-preserving `Oracle_return`
answers the continuation with the returned bytes and the new host state, a
length-changing one answers with `FFI_failed` and keeps the state, and
`Oracle_final` answers with the outcome.  The FFI pair is HOL `Type fst`
(`pan_itreeSemScript.sml:610`), the oracle together with the host state.

Both `fst` and `ptree` are HOL `Type` abbreviations rather than `Definition`s,
so they have no theorem capture; the exact source typings are lines 610 and
607 and both appear in the `ltree`/`div` captures (`β fst`, `α ptree`).
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)

/-- HOL `Type fst` (`pan_itreeSemScript.sml:610`):
    `(ffiname -> β -> word8 list -> word8 list -> β oracle_result) # β`. -/
abbrev HolFst (σ : Type) := HolOracle σ × σ

/-- The answer/payload type of HOL's `ptree` abbreviation
    (`pan_itreeSemScript.sml:607`):
    `(ffi_outcome + word8 list) + α result option # α bstate`. -/
abbrev PanItreePayload (width : Nat) [NeZero width] :=
  (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
    (Option (PanSemResultExact width) × PanBStateFiniteExact width)

/-- HOL `ltree_def` (`pan_itreeSemScript.sml:1537-1559`): run `t` against the
    oracle in `fs`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ltree_def" 1537
  (words_as_type_indexed_bitvec)]
noncomputable def holLtree {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (fs : HolFst σ)
    (t : HolItree (PanItreePayload width)
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)) :
    HolItree γ (HolFfiName × List (BitVec 8) × List (BitVec 8))
      (PanItreePayload width) :=
  holIter
    (fun step =>
      match holFirstStep step.1 with
      | .ret r => ret (.inr r)
      | .tau u => ret (.inl (u, step.2))
      | .vis (name, configuration, bytes) g =>
          match fs.1 name step.2 configuration bytes with
          | .ret state' returned =>
              if bytes.length = returned.length then
                ret (.inl (g (.inl (.inr returned)), state'))
              else ret (.inl (g (.inl (.inl .failed)), step.2))
          | .final outcome => ret (.inl (g (.inl (.inl outcome)), step.2)))
    (t, fs.2)

/-- HOL `div_def` (`pan_itreeSemScript.sml:1611-1614`): `t` diverges under `fs`
    when its `ltree` observation is never a `Tau` iteration of a `Ret`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_def" 1611
  (words_as_type_indexed_bitvec)]
def holDiv {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree (PanItreePayload width)
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)) : Prop :=
  ∀ (n : Nat) (r : PanItreePayload width),
    holLtree (γ := PanItreePayload width) fs t ≠ (tau^[n]) (ret r)

/-- HOL `nondiv_eq_Ret` (`pan_itreeSemScript.sml:1616-1619`): not diverging is
    exactly reaching a `Ret` after finitely many `Tau` steps. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "nondiv_eq_Ret" 1616
  (words_as_type_indexed_bitvec)]
theorem holNondivEqRet {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree (PanItreePayload width)
      (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)) :
    ¬ holDiv fs t ↔
      ∃ (n : Nat) (r : PanItreePayload width),
        holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r) := by
  simp only [holDiv, not_forall, Classical.not_not]

end Flapjack
