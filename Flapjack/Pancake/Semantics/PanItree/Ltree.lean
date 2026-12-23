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
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "fst" 610]
abbrev HolFst (σ : Type) := HolOracle σ × σ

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

/-- HOL `Type ev` (`pan_itreeSemScript.sml:171`): the interaction tree's FFI
    event, a request name together with the request and the answer bytes. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ev" 171]
abbrev HolEv : Type := HolFfiName × List (BitVec 8) × List (BitVec 8)

/-- HOL's `ptree` abbreviation (`pan_itreeSemScript.sml:607`): the Pancake
    interaction tree whose answers are `(ffi_outcome + word8 list) + α result
    option # α bstate`, i.e. `(α, ev, payload α) itree`. -/
@[hol "cakeml/pancake/semantics/pan_itreeSemScript.sml" "ptree" 607]
abbrev HolPtree (width : Nat) [NeZero width] :=
  HolItree (PanItreePayload width) HolEv (PanItreePayload width)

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

/-- The `Vis` clause of `holLtreeSimps` at the `ptree` input type: the ffi
    step, with the `Tau` of each oracle-result branch. -/
theorem holLtreeVis {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (s : HolFfiName) (c ws : List (BitVec 8))
    (g : PanItreePayload width → HolPtree width) :
    holLtree (γ := PanItreePayload width) fs (vis (s, c, ws) g) =
      match fs.1 s fs.2 c ws with
      | .ret fs' ws' =>
          if ws.length = ws'.length then
            tau (holLtree (γ := PanItreePayload width) (fs.1, fs')
              (g (.inl (.inr ws'))))
          else tau (holLtree (γ := PanItreePayload width) fs (g (.inl (.inl .failed))))
      | .final outcome =>
          tau (holLtree (γ := PanItreePayload width) fs (g (.inl (.inl outcome)))) :=
  (holLtreeSimps (γ₁ := PanItreePayload width) (γ₂ := PanItreePayload width)
    (γ₃ := PanItreePayload width) fs).2.2 s c ws g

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

/-- HOL `ltree_not_Vis` (`pan_itreePropsScript.sml:22-35`): an `ltree`
    observation is never a `Tau` iteration of a `Vis` node. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_not_Vis" 22
  (words_as_type_indexed_bitvec)]
theorem holLtreeNotVis {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (n : Nat) (e : HolFfiName × List (BitVec 8) × List (BitVec 8))
    (k : γ → HolItree γ (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holLtree (γ := γ) fs t ≠ (tau^[n]) (vis e k) := by
  induction n generalizing fs t with
  | zero =>
      rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
      · rw [holLtreeRet]
        exact itree_distinct.2.1 r _ _
      · rw [holLtreeTau]
        exact itree_distinct.2.2 _ _ _
      · obtain ⟨s, c, ws⟩ := a
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).2.2]
        cases h : fs.1 s fs.2 c ws with
        | ret fs' ws' =>
            dsimp only
            split_ifs with hlen
            · exact itree_distinct.2.2 _ _ _
            · exact itree_distinct.2.2 _ _ _
        | final outcome =>
            dsimp only
            exact itree_distinct.2.2 _ _ _
  | succ m ih =>
      rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
      · rw [holLtreeRet, Function.iterate_succ_apply']
        exact itree_distinct.1 r _
      · rw [holLtreeTau, Function.iterate_succ_apply']
        intro hh
        exact ih fs u ((itree_11.2.1 _ _).mp hh)
      · obtain ⟨s, c, ws⟩ := a
        rw [(holLtreeSimps (γ₁ := γ) (γ₂ := γ) (γ₃ := γ) fs).2.2,
          Function.iterate_succ_apply']
        cases h : fs.1 s fs.2 c ws with
        | ret fs' ws' =>
            dsimp only
            split_ifs with hlen
            · intro hh
              exact ih (fs.1, fs') (g (.inl (.inr ws')))
                ((itree_11.2.1 _ _).mp hh)
            · intro hh
              exact ih fs (g (.inl (.inl .failed)))
                ((itree_11.2.1 _ _).mp hh)
        | final outcome =>
            dsimp only
            intro hh
            exact ih fs (g (.inl (.inl outcome)))
              ((itree_11.2.1 _ _).mp hh)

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

/-- HOL `ltree_spin` (`pan_itreePropsScript.sml:38-41`): the interpreter never
    changes a diverging tree. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_spin" 38
  (words_as_type_indexed_bitvec)]
theorem holLtreeSpin {σ : Type} {width : Nat} [NeZero width] {γ : Type}
    (fs : HolFst σ) :
    holLtree fs
        (holSpin : HolItree
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))
          (HolFfiName × List (BitVec 8) × List (BitVec 8))
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))) =
      (holSpin : HolItree γ (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (PanItreePayload width)) := by
  rw [itree_bisimulation]
  refine ⟨fun x y =>
      (∃ fs' : HolFst σ, x = holLtree (γ := γ) fs'
        (holSpin (α := PanItreePayload width)
          (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
          (ρ := PanItreePayload width))) ∧
      y = holSpin (α := γ) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width),
    ⟨⟨fs, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro r t hR
    obtain ⟨fs', hfs'⟩ := hR.1
    exfalso
    have htau : holLtree (γ := γ) fs'
        (holSpin (α := PanItreePayload width)
          (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
          (ρ := PanItreePayload width)) =
        tau (holLtree (γ := γ) fs'
          (holSpin (α := PanItreePayload width)
            (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
            (ρ := PanItreePayload width))) := by
      conv_lhs => rw [holSpin_eq]
      rw [holLtreeTau]
    exact itree_distinct.1 r _ (hfs'.trans htau)
  · intro u t hR
    obtain ⟨fs', hfs'⟩ := hR.1
    have htau : holLtree (γ := γ) fs'
        (holSpin (α := PanItreePayload width)
          (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
          (ρ := PanItreePayload width)) =
        tau (holLtree (γ := γ) fs'
          (holSpin (α := PanItreePayload width)
            (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
            (ρ := PanItreePayload width))) := by
      conv_lhs => rw [holSpin_eq]
      rw [holLtreeTau]
    have hu : u = holLtree (γ := γ) fs'
        (holSpin (α := PanItreePayload width)
          (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
          (ρ := PanItreePayload width)) := (itree_11.2.1 u _).mp (hfs'.trans htau)
    exact ⟨holSpin (α := γ) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width), hR.2.trans holSpin_eq, ⟨⟨fs', hu⟩, rfl⟩⟩
  · intro a f t hR
    obtain ⟨fs', hfs'⟩ := hR.1
    exfalso
    have htau : holLtree (γ := γ) fs'
        (holSpin (α := PanItreePayload width)
          (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
          (ρ := PanItreePayload width)) =
        tau (holLtree (γ := γ) fs'
          (holSpin (α := PanItreePayload width)
            (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
            (ρ := PanItreePayload width))) := by
      conv_lhs => rw [holSpin_eq]
      rw [holLtreeTau]
    exact (itree_distinct.2.2 _ a f).symm (hfs'.trans htau)

/-- A `Tau` step preserves divergence (`div_def` with `FUNPOW_SUC`). -/
theorem holDivTauStep {σ : Type} {width : Nat} [NeZero width]
    (fs fs2 : HolFst σ) (t X : HolPtree width)
    (hd : holDiv fs t)
    (hstep : holLtree (γ := PanItreePayload width) fs t =
      tau (holLtree (γ := PanItreePayload width) fs2 X)) :
    holDiv fs2 X := by
  intro m r hr
  have h1 := hd (m + 1) r
  rw [hstep, Function.iterate_succ_apply'] at h1
  exact h1 (congrArg tau hr)

/-- The `Vis` step of the interpreter: a `Tau` step to the continuation. -/
theorem holDivVisStep {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ) (s : HolFfiName) (c ws : List (BitVec 8))
    (g : PanItreePayload width → HolPtree width)
    (hd : holDiv fs (vis (s, c, ws) g)) :
    ∃ fs2 : HolFst σ, ∃ X : HolPtree width,
      holLtree (γ := PanItreePayload width) fs (vis (s, c, ws) g) =
        tau (holLtree (γ := PanItreePayload width) fs2 X) ∧ holDiv fs2 X := by
  cases hm : fs.1 s fs.2 c ws with
  | ret fs2 ws' =>
      by_cases hlen : ws.length = ws'.length
      · have hstep := holLtreeVis fs s c ws g
        simp only [hm] at hstep
        rw [ite_eq_left hlen] at hstep
        exact ⟨(fs.1, fs2), g (.inl (.inr ws')), hstep,
          holDivTauStep fs (fs.1, fs2) (vis (s, c, ws) g) (g (.inl (.inr ws'))) hd
            hstep⟩
      · have hstep := holLtreeVis fs s c ws g
        simp only [hm] at hstep
        rw [ite_eq_right hlen] at hstep
        exact ⟨fs, g (.inl (.inl .failed)), hstep,
          holDivTauStep fs fs (vis (s, c, ws) g) (g (.inl (.inl .failed))) hd hstep⟩
  | final o =>
      have hstep := holLtreeVis fs s c ws g
      simp only [hm] at hstep
      exact ⟨fs, g (.inl (.inl o)), hstep,
        holDivTauStep fs fs (vis (s, c, ws) g) (g (.inl (.inl o))) hd hstep⟩

/-- HOL `div_imp_spin` (`pan_itreePropsScript.sml:162-183`): a diverging tree
    is the interpreter's spin. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_imp_spin" 162
  (words_as_type_indexed_bitvec)]
theorem holDivImpSpin {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs t →
      holLtree fs t = (holSpin : HolItree (PanItreePayload width)
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (PanItreePayload width)) := by
  intro hd
  apply Eq.symm
  rw [itree_bisimulation]
  refine ⟨fun x y => ∃ fs' : HolFst σ, ∃ t' : HolPtree width,
      x = holSpin (α := PanItreePayload width)
        (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width) ∧
      y = holLtree (γ := PanItreePayload width) fs' t' ∧ holDiv fs' t',
    ⟨fs, t, rfl, rfl, hd⟩, ?_, ?_, ?_⟩
  · intro r t' hR
    obtain ⟨fs', t'', hx, -, -⟩ := hR
    exfalso
    exact itree_distinct.1 r _ (hx.trans holSpin_eq)
  · intro u t' hR
    obtain ⟨fs', t'', hx, hy, hdiv⟩ := hR
    have hu : u = holSpin (α := PanItreePayload width)
        (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width) := (itree_11.2.1 u _).mp (hx.trans holSpin_eq)
    cases hfs : holFirstStep t'' with
    | ret r =>
        exfalso
        rw [ret_of_holFirstStep hfs] at hdiv
        have h0 := hdiv 0 r
        rw [holLtreeRet] at h0
        exact h0 rfl
    | tau u' =>
        have hu' : t'' = tau u' := tau_of_holFirstStep hfs
        rw [hu'] at hdiv
        rw [hy, hu']
        exact ⟨holLtree (γ := PanItreePayload width) fs' u', holLtreeTau fs' u',
          ⟨fs', u', hu, rfl, (holDivTau fs' u').mp hdiv⟩⟩
    | vis a g =>
        have hvis : t'' = vis a g := vis_of_holFirstStep hfs
        rw [hvis] at hdiv
        obtain ⟨fs2, X, hstep, hdivX⟩ :=
          holDivVisStep fs' a.1 a.2.1 a.2.2 g hdiv
        rw [hy, hvis]
        exact ⟨holLtree (γ := PanItreePayload width) fs2 X, hstep,
          ⟨fs2, X, hu, rfl, hdivX⟩⟩
  · intro a f t' hR
    obtain ⟨fs', t'', hx, -, -⟩ := hR
    exfalso
    exact (itree_distinct.2.2 _ a f).symm (hx.trans holSpin_eq)

/-- HOL `div_eq_ltree_spin` (`pan_itreePropsScript.sml:184-192`). -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_eq_ltree_spin" 184
  (words_as_type_indexed_bitvec)]
theorem holDivEqLtreeSpin {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (t : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs t ↔
      holLtree fs t = (holSpin : HolItree (PanItreePayload width)
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (PanItreePayload width)) := by
  constructor
  · exact holDivImpSpin fs t
  · intro h n r hr
    have h2 : holSpin (α := PanItreePayload width)
        (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width) = (tau^[n]) (ret r) := h ▸ hr
    have h3 : (tau^[n]) (holSpin (α := PanItreePayload width)
        (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width)) = (tau^[n]) (ret r) :=
      (holSpin_funpow n).symm.trans h2
    have hinj : Function.Injective (fun x : HolItree (PanItreePayload width)
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        (PanItreePayload width) => tau x) := fun x y hxy => (itree_11.2.1 x y).mp hxy
    have hret : holSpin (α := PanItreePayload width)
        (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))
        (ρ := PanItreePayload width) = ret r :=
      (Function.Injective.iterate hinj n) h3
    exact itree_distinct.1 r _ (hret.symm.trans holSpin_eq)

/-- HOL `div_bind1` (`pan_itreePropsScript.sml:128-133`): binding a divergent
    tree stays divergent. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "div_bind1" 128
  (words_as_type_indexed_bitvec)]
theorem holDivBind1 {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (X : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (Y : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs X → holDiv fs (holBind X Y) := by
  intro hd
  suffices key : ∀ (n : Nat) (fs : HolFst σ) (X : HolPtree width)
      (r : PanItreePayload width),
      holDiv fs X →
        holLtree (γ := PanItreePayload width) fs (holBind X Y) ≠ (tau^[n]) (ret r) from
    fun n r => key n fs X r hd
  intro n
  induction n with
  | zero =>
      intro fs X r hd hr
      rcases itree_cases X with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
      · rw [holBind_ret] at hr
        have h0 := hd 0 r'
        rw [holLtreeRet] at h0
        exact h0 rfl
      · rw [holBind_tau, holLtreeTau] at hr
        exact itree_distinct.1 r _ hr.symm
      · rw [holBind_vis] at hr
        cases hm : fs.1 e.1 fs.2 e.2.1 e.2.2 with
        | ret fs2 ws' =>
            by_cases hlen : e.2.2.length = ws'.length
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [ite_eq_left hlen] at h1
              rw [h1] at hr
              exact itree_distinct.1 r _ hr.symm
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [ite_eq_right hlen] at h1
              rw [h1] at hr
              exact itree_distinct.1 r _ hr.symm
        | final o =>
            have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
            simp only [hm] at h1
            rw [h1] at hr
            exact itree_distinct.1 r _ hr.symm
  | succ n ih =>
      intro fs X r hd hr
      rw [Function.iterate_succ_apply'] at hr
      rcases itree_cases X with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
      · rw [holBind_ret] at hr
        have h0 := hd 0 r'
        rw [holLtreeRet] at h0
        exact h0 rfl
      · rw [holBind_tau, holLtreeTau] at hr
        have hcont : holLtree (γ := PanItreePayload width) fs (holBind u Y) =
            (tau^[n]) (ret r) := (itree_11.2.1 _ _).mp hr
        exact ih fs u r ((holDivTau fs u).mp hd) hcont
      · rw [holBind_vis] at hr
        cases hm : fs.1 e.1 fs.2 e.2.1 e.2.2 with
        | ret fs2 ws' =>
            by_cases hlen : e.2.2.length = ws'.length
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [ite_eq_left hlen] at h1
              rw [h1] at hr
              have hcont : holLtree (γ := PanItreePayload width) (fs.1, fs2)
                  (holBind (g (.inl (.inr ws'))) Y) = (tau^[n]) (ret r) :=
                (itree_11.2.1 _ _).mp hr
              have hvisg : holLtree (γ := PanItreePayload width) fs
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) (fs.1, fs2)
                    (g (.inl (.inr ws')))) := by
                have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [ite_eq_left hlen] at h2
                exact h2
              have hdiv2 := holDivTauStep fs (fs.1, fs2) (vis (e.1, e.2.1, e.2.2) g)
                (g (.inl (.inr ws'))) hd hvisg
              exact ih (fs.1, fs2) (g (.inl (.inr ws'))) r hdiv2 hcont
            · have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
              simp only [hm] at h1
              rw [ite_eq_right hlen] at h1
              rw [h1] at hr
              have hcont : holLtree (γ := PanItreePayload width) fs
                  (holBind (g (.inl (.inl .failed))) Y) = (tau^[n]) (ret r) :=
                (itree_11.2.1 _ _).mp hr
              have hvisg : holLtree (γ := PanItreePayload width) fs
                  (vis (e.1, e.2.1, e.2.2) g) =
                  tau (holLtree (γ := PanItreePayload width) fs
                    (g (.inl (.inl .failed)))) := by
                have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
                simp only [hm] at h2
                rw [ite_eq_right hlen] at h2
                exact h2
              have hdiv2 := holDivTauStep fs fs (vis (e.1, e.2.1, e.2.2) g)
                (g (.inl (.inl .failed))) hd hvisg
              exact ih fs (g (.inl (.inl .failed))) r hdiv2 hcont
        | final o =>
            have h1 := holLtreeVis fs e.1 e.2.1 e.2.2 (fun x => holBind (g x) Y)
            simp only [hm] at h1
            rw [h1] at hr
            have hcont : holLtree (γ := PanItreePayload width) fs
                (holBind (g (.inl (.inl o))) Y) = (tau^[n]) (ret r) :=
              (itree_11.2.1 _ _).mp hr
            have hvisg : holLtree (γ := PanItreePayload width) fs
                (vis (e.1, e.2.1, e.2.2) g) =
                tau (holLtree (γ := PanItreePayload width) fs
                  (g (.inl (.inl o)))) := by
              have h2 := holLtreeVis fs e.1 e.2.1 e.2.2 g
              simp only [hm] at h2
              exact h2
            have hdiv2 := holDivTauStep fs fs (vis (e.1, e.2.1, e.2.2) g)
              (g (.inl (.inl o))) hd hvisg
            exact ih fs (g (.inl (.inl o))) r hdiv2 hcont

/-- HOL `ltree_div_bind` (`pan_itreePropsScript.sml:105-127`): binding a
    divergent tree is observationally the divergent tree itself. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "ltree_div_bind" 105
  (words_as_type_indexed_bitvec)]
theorem holLtreeDivBind {σ : Type} {width : Nat} [NeZero width]
    (fs : HolFst σ)
    (X : HolItree
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width))
      (HolFfiName × List (BitVec 8) × List (BitVec 8))
      ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
    (k : ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
        (Option (PanSemResultExact width) × PanBStateFiniteExact width)) →
      HolItree
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))
        (HolFfiName × List (BitVec 8) × List (BitVec 8))
        ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
          (Option (PanSemResultExact width) × PanBStateFiniteExact width))) :
    holDiv fs X →
      holLtree (γ := PanItreePayload width) fs (holBind X k) =
        holLtree (γ := PanItreePayload width) fs X := by
  intro hd
  have h1 := (holDivEqLtreeSpin fs X).mp hd
  have h2 := (holDivEqLtreeSpin fs (holBind X k)).mp (holDivBind1 fs X k hd)
  exact h2.trans h1.symm

end Flapjack
