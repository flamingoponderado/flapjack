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
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    HolItree γ (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :=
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
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) : Prop :=
  ∀ (n : Nat)
    (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width)),
    holLtree (γ := PanItreePayload width) fs t ≠ (tau^[n]) (ret r)

/-- HOL `nondiv_eq_Ret` (`pan_itreeSemScript.sml:1616-1619`): not diverging is
    exactly reaching a `Ret` after finitely many `Tau` steps. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "nondiv_eq_Ret" 1616
  (words_as_type_indexed_bitvec)]
theorem holNondivEqRet {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    ¬ holDiv fs t ↔
      ∃ (n : Nat)
        (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width)),
        holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r) := by
  simp only [holDiv, not_forall, Classical.not_not]

/-- HOL `ltree_simps` (`pan_itreeSemScript.sml:1554-1566`): the `ltree`
    observation of a `Ret` stays, of a `Tau` steps, and of a `Vis` asks the
    oracle (length-preserving returns continue with the bytes and the new
    state, length-changing ones with `FFI_failed`, finals with the outcome). -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ltree_simps" 1554
  (words_as_type_indexed_bitvec)]
theorem holLtreeSimps {σ : Type} {width : Nat} [NeZero width] {γ₁ γ₂ γ₃ : Type}
    (fs : HolFst σ) :
    (∀ r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width),
      holLtree (γ := γ₁) fs (ret r) =
        (ret r : HolItree γ₁ (HolFfiName × List (BitVec 8) × List (BitVec 8))
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width)))) ∧
    (∀ u : HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width)),
      holLtree (γ := γ₂) fs (tau u) = tau (holLtree (γ := γ₂) fs u)) ∧
    (∀ (s : HolFfiName) (c ws : List (BitVec 8))
        (g : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
          HolItree
            ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
              (Option (PanSemResultExact width) × PanBStateFiniteExact width))
            (HolFfiName × List (BitVec 8) × List (BitVec 8))
            ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
              (Option (PanSemResultExact width) × PanBStateFiniteExact width))),
      holLtree (γ := γ₃) fs (vis (s, c, ws) g) =
        (match fs.1 s fs.2 c ws with
        | .ret fs' ws' =>
            if ws.length = ws'.length then
              tau (holLtree (γ := γ₃) (fs.1, fs') (g (.inl (.inr ws'))))
            else tau (holLtree (γ := γ₃) fs (g (.inl (.inl .failed))))
        | .final outcome => tau (holLtree (γ := γ₃) fs (g (.inl (.inl outcome)))))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_ret, holBind_thm.1]
  · intro u
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_tau, holBind_thm.1]
    rw [holLtree]
  · intro s c ws g
    rw [holLtree, holIter_thm]
    simp only [holFirstStep_vis]
    cases h : fs.1 s fs.2 c ws with
    | ret fs' ws' =>
        simp only []
        split
        · simp only [holBind_thm.1]
          rw [holLtree]
        · simp only [holBind_thm.1]
          rw [holLtree]
    | final outcome =>
        simp only []
        simp only [holBind_thm.1]
        rw [holLtree]

/-- HOL's `ptree` abbreviation (`pan_itreeSemScript.sml:607`): the Pancake
    interaction tree whose answers are `(ffi_outcome + word8 list) + α result
    option # α bstate`, i.e. `(α, ev, payload α) itree`. -/
abbrev HolPtree (width : Nat) [NeZero width] :=
  HolItree (PanItreePayload width)
    (HolFfiName × List (BitVec 8) × List (BitVec 8)) (PanItreePayload width)

/-- The `Tau` clause of `holLtreeSimps` at the `ptree` input type, at any
    answer type. -/
theorem holLtreeTau {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (fs : HolFst σ) (u : HolPtree width) :
    holLtree (γ := γ) fs (tau u) = tau (holLtree (γ := γ) fs u) :=
  (holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).2.1 u

/-- The `Ret` clause of `holLtreeSimps` at the `ptree` input type, at any
    answer type. -/
theorem holLtreeRet {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (fs : HolFst σ) (r : PanItreePayload width) :
    holLtree (γ := γ) fs (ret r) = ret r :=
  (holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).1 r

/-- HOL `ltree_FUNPOW_Tau` (`pan_itreePropsScript.sml:15-20`): a `Tau`
    iteration of the tree is a `Tau` iteration of the observation. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_FUNPOW_Tau" 15
  (words_as_type_indexed_bitvec)]
theorem holLtreeFunpowTau {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (fs : HolFst σ) (n : Nat)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holLtree (γ := γ) fs ((tau^[n]) t) = (tau^[n]) (holLtree (γ := γ) fs t) := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [holLtreeTau fs, ih]

/-- HOL `div_Tau` (`pan_itreeSemScript.sml:1622-1629`): divergence is
    invariant under a leading `Tau`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_Tau" 1622
  (words_as_type_indexed_bitvec)]
theorem holDivTau {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (u : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs (tau u) ↔ holDiv fs u := by
  constructor
  · intro h n r hr
    exact h (n + 1) r (by
      rw [holLtreeTau fs, hr, Function.iterate_succ_apply'])
  · intro h n r hr
    cases n with
    | zero =>
        rw [holLtreeTau fs] at hr
        exact absurd hr (itree_distinct.1 r _).symm
    | succ k =>
        rw [holLtreeTau fs] at hr
        rw [Function.iterate_succ_apply'] at hr
        exact h k r ((itree_11.2.1 _ _).mp hr)

/-- HOL `div_Ret` (`pan_itreeSemScript.sml:1631-1636`): a `Ret` never
    diverges. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "div_Ret" 1631
  (words_as_type_indexed_bitvec)]
theorem holDivRet {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width)) :
    holDiv fs (ret r) ↔ False := by
  refine ⟨?_, False.elim⟩
  intro h
  have hstep : holLtree (γ := PanItreePayload width) fs (ret r) ≠ ret r := h 0 r
  rw [holLtreeRet fs] at hstep
  exact hstep rfl

/-- HOL `div_FUNPOW_Tau` (`pan_itreePropsScript.sml:94-99`): divergence is
    invariant under a `Tau` iteration. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_FUNPOW_Tau" 94
  (words_as_type_indexed_bitvec)]
theorem holDivFunpowTau {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (n : Nat)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs ((tau^[n]) t) ↔ holDiv fs t := by
  induction n generalizing t with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', holDivTau]
      exact ih _

end Flapjack
