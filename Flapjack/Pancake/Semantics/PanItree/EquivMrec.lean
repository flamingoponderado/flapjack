module

public import Flapjack.Pancake.Semantics.PanItree.Equiv
public import Flapjack.Pancake.Semantics.PanItree.Defs
public import Flapjack.Pancake.Semantics.PanItree.Eval
public import Flapjack.Pancake.Semantics.PanItree.Theorems
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockEq
public import Flapjack.Pancake.PanLang.ProgHOLInduction

@[expose] public section

/-!
# `mrec_Ret_evaluate`: `mrec_sem` agrees with the functional evaluator

HOL `pan_itreeEquivProofScript.sml:1218`.  When the interaction-tree
semantics `mrec_sem prog state` of a program is a `Ret` answer
`INR (res, t)`, the functional evaluator `evaluate` of the same program at
`state` returns `res` and ends at `t`, for every FFI state, and the caller's
clock does not decrease.

The tree carrier is the path-function `HolItree` of `Flapjack/Misc/Itree.lean`,
so an equation `mrec_sem ... = ret x` is unfolded by `itree_11.1` into an
equality of path functions; the first step of the tree then selects the arm of
the program, which is why the proof is a structural induction over
`progHOL` with one case per arm.  In each case the `holMrec<Arm>` clause
lemma rewrites the tree equation, the `eval` of the argument expressions
decides between an `Error` answer and a continuation, and the functional
semantics is closed with the corresponding `evaluateHOLFiniteState` equation
(`_total`, `_call_args_none`, `_call_lookup_none`), carried to the `extHOL`
state by the `ext`/`bst` bridges.

The `extCall` arm is where `call_FFI` is exercised: when the FFI name is the
empty `mlstring`, `callFFIHOL` returns a `Ret` answer, which HOL's `call_FFI`
also does, and otherwise the tree's `Ret` answer has to come from the
`explode` path, so the arm is closed by `evaluateHOLFiniteState_extCall_source`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang
open Flapjack.Basis.Pure.MlString

/-- Instance irrelevance of the exact evaluator. -/
theorem evalHOLExact_inst {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateExact width σ) (h1 h2 : DecidablePred state.memaddrs)
    (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› state h1 e =
      @evalHOLExact width σ ‹NeZero width› state h2 e :=
  congrArg (fun i => @evalHOLExact width σ ‹NeZero width› state i e)
    (Subsingleton.elim h1 h2)

/-- The evaluator's exact `eval` on an `ext`-built state is the handler's
    `bstate` evaluator (at the classical instance the evaluator uses). -/
theorem evalExtClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
        (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e := by
  rw [evalHOLExact_inst (h1 := fun a => Classical.propDecidable (
      (extHOL s k ffi).toExact.memaddrs a))
    (h2 := fun a => Classical.propDecidable (s.memaddrs a))]
  exact holEvalExt (s := s) (t := k) (ffi := ffi) (e := e)
    (h := fun a => Classical.propDecidable (s.memaddrs a))

private theorem shMemaddrsExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).shMemaddrs = s.shMemaddrs := rfl

private theorem evalListExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (expressions : List (ExpHOL width)) :
    @PanSemStateFiniteExact.evalListHOLFinite width σ ‹NeZero width› (extHOL s k ffi)
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) expressions =
      expressions.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e) := by
  rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact]
  induction expressions with
  | nil => rfl
  | cons e rest ih =>
      rw [List.mapM_cons, ← ih]
      simp only [evalListHOLExact]
      rw [evalExtClassical]
      cases hx : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e with
      | none => simp
      | some value =>
          cases hr : @evalListHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
              (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) rest with
          | none => simp
          | some values => simp

private theorem lookupCodeNoneOfCanonical {ε β δ P : Type} [DecidableEq ε] [DecidableEq β]
    {valueWidth : Nat} [NeZero valueWidth]
    (code : HolFiniteMapExact ε (List (β × ShapeHOL) × P × δ))
    (fname : ε) (arguments : List (ValueHOL valueWidth))
    (h : PanSemStateFiniteExact.lookupCodeCanonicalHOL code fname arguments = none) :
    PanSemStateFiniteExact.lookupCodeHOLFinite code.lookup fname arguments = none := by
  rw [PanSemStateFiniteExact.lookupCodeHOLFinite_eq_none_iff]
  have hmap :=
    PanSemStateFiniteExact.holFmapAsFiniteSupportHeterogeneousFunctionWitness_lookupCodeCanonicalHOL
      code fname arguments
  rw [h] at hmap
  exact hmap.symm

private theorem codeExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).code = s.code := rfl

private theorem readBytearrayExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (address : RiscV.Word width) (size : Nat) :
    readBytearrayWordHOL (byteWidth := 8) address size
        (@panMemLoadByteWord8HOL width ‹NeZero width› (extHOL s k ffi).memory
          (extHOL s k ffi).memaddrs
          (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a))
          (extHOL s k ffi).be) =
      readBytearrayWordHOL (byteWidth := 8) address size
        (@panMemLoadByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
          (fun a => Classical.propDecidable (s.memaddrs a)) s.be) := rfl

private theorem ofExactMemExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (m : RiscV.Word width → HolWordLab width)
    (h : { (extHOL s k ffi).toExact with memory := m }.FiniteSupport) :
    PanSemStateFiniteExact.ofExact { (extHOL s k ffi).toExact with memory := m } h =
      extHOL { s with memory := m } k ffi := by
  simp only [PanSemStateFiniteExact.ofExact, extHOL]

private theorem errorGoalOf {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (p : ProgHOL width)
    (h : (ret (Sum.inr (some PanSemResultExact.error, s)) :
        HolItree
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))
          (HolFfiName × List (BitVec 8) × List (BitVec 8))
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
      = ret (Sum.inr (res, t)))
    (hp : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 1 ffi) p =
        (some .error, extHOL s 1 ffi)) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  have hp' := (itree_11.1 _ _).mp h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp'
  obtain ⟨hres, ht⟩ := hp'
  subst hres
  subst ht
  exact ⟨1, 1, ⟨hp, by simp, by simp, le_rfl⟩⟩

theorem structsExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).structs = s.structs := rfl

theorem emptyLocalsExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    PanSemStateFiniteExact.emptyLocalsHOLFinite (extHOL s k ffi) =
      extHOL (emptyLocalsBState s) k ffi := rfl

theorem eshapesExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    (extHOL s k ffi).eshapes = s.eshapes := rfl

private theorem ofExactExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (h : (extHOL s k ffi).toExact.FiniteSupport) :
    PanSemStateFiniteExact.ofExact (extHOL s k ffi).toExact h = extHOL s k ffi := by
  simp only [PanSemStateFiniteExact.ofExact, extHOL]

theorem isValidValueExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) {vw : Nat} [NeZero vw] (v : ValueHOL vw) :
    PanSemStateFiniteExact.isValidValueHOLFinite (extHOL s k ffi) kind name v =
      isValidValueBState s kind name v := rfl

private theorem lookupKvarExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) :
    PanSemStateFiniteExact.lookupKvarHOLFinite kind name (extHOL s k ffi) =
      lookupKvarBState kind name s := rfl

theorem setVarExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setVarHOLFinite name v (extHOL s k ffi) =
      extHOL (setVarBState name v s) k ffi := rfl

theorem setGlobalExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setGlobalHOLFinite name v (extHOL s k ffi) =
      extHOL (setGlobalBState name v s) k ffi := rfl

theorem setKvarExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) (v : ValueHOL width) :
    PanSemStateFiniteExact.setKvarHOLFinite kind name v (extHOL s k ffi) =
      extHOL (setKvarBState kind name v s) k ffi := by
  cases kind
  · exact setVarExt s k ffi name v
  · exact setGlobalExt s k ffi name v

private theorem decClockExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) :
    PanSemStateFiniteExact.decClockHOLFinite (extHOL s k ffi) =
      extHOL s (k - 1) ffi := rfl

/-- The `evalHOLExact` form of `evalExtClassical` with the evaluator's
    `DecidablePred` over `state.memaddrs` (not `state.toExact.memaddrs`).  The
    `store*`/`shMem*` equations of `evaluate_def` state their sub-expressions
    this way, so the plain `evalHOLFinite` bridge does not match them. -/
theorem evalExtClassicalMemaddrs {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e := by
  rw [evalHOLExact_inst (state := (extHOL s k ffi).toExact)
    (h1 := fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a))
    (h2 := fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a))]
  exact evalExtClassical s k ffi e

theorem evalListExtClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (es : List (ExpHOL width)) :
    @evalListHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
        (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) es =
      es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.mapM_cons, evalListHOLExact]
      rw [evalExtClassical, ih]
      cases h1 : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e with
      | none => rfl
      | some v =>
          cases h2 : List.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
              (fun a => Classical.propDecidable (s.memaddrs a)) e) es with
          | none => rfl
          | some vs => rfl

/-- The clause-level form of `evalListExtClassical`: the evaluator passes the
    `DecidablePred` over `state.memaddrs`, not over `state.toExact.memaddrs`.
    The two instances are definitionally equal. -/
private theorem evalListExtMemaddrs {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (es : List (ExpHOL width)) :
    @evalListHOLExact width σ ‹NeZero width› (extHOL s k ffi).toExact
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) es =
      es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e) := by
  have hinst : (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) =
      (fun a => Classical.propDecidable ((extHOL s k ffi).toExact.memaddrs a)) := rfl
  rw [hinst]
  exact evalListExtClassical s k ffi es

theorem evalHOLFiniteExtClassical {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (e : ExpHOL width) :
    @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› (extHOL s k ffi)
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a)) e =
      @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) e :=
  evalExtClassical s k ffi e

theorem memoryExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (m : RiscV.Word width → HolWordLab width) :
    ({ extHOL s k ffi with memory := m } : PanSemStateFiniteExact width σ) =
      extHOL { s with memory := m } k ffi := rfl

theorem memStoresExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (address : RiscV.Word width) (words : List (HolWordLab width)) :
    @panMemStoresHOL width ‹NeZero width› address words (extHOL s k ffi).memaddrs
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a))
        (extHOL s k ffi).memory =
      @panMemStoresHOL width ‹NeZero width› address words s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.memory := rfl

theorem memStore32Ext {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (address : RiscV.Word width) (w : BitVec 32) :
    @panMemStore32HOL width ‹NeZero width› (extHOL s k ffi).memory
        (extHOL s k ffi).memaddrs
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a))
        (extHOL s k ffi).be address w =
      @panMemStore32HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be address w := rfl

theorem memStoreByteExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (address : RiscV.Word width) (w : BitVec 8) :
    @panMemStoreByteWord8HOL width ‹NeZero width› (extHOL s k ffi).memory
        (extHOL s k ffi).memaddrs
        (fun a => Classical.propDecidable ((extHOL s k ffi).memaddrs a))
        (extHOL s k ffi).be address w =
      @panMemStoreByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be address w := rfl

open Flapjack.Pancake.PanLang

private noncomputable def writeMem {width : Nat} [NeZero width]
    (s : PanBStateFiniteExact width) (address : BitVec width)
    (bytes : List (BitVec 8)) : PanBStateFiniteExact width :=
  letI : DecidablePred s.memaddrs := fun a => Classical.propDecidable (s.memaddrs a)
  { s with memory := panWriteBytearrayWord8HOL address bytes s.memory s.memaddrs s.be }

private theorem extCallEmptyAux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (fname : MlS)
    (configuration configurationLength array arrayLength : ExpHOL width)
    (x0 x1 x2 x3 : BitVec width) (confBytes arrBytes : List (BitVec 8))
    (h0 : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) configuration =
      some (ValueHOL.val (HolWordLab.word x0)))
    (h1 : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) configurationLength =
      some (ValueHOL.val (HolWordLab.word x1)))
    (h2 : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) array =
      some (ValueHOL.val (HolWordLab.word x2)))
    (h3 : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) arrayLength =
      some (ValueHOL.val (HolWordLab.word x3)))
    (hb1 : readBytearrayWordHOL (byteWidth := 8) x0 x1.toNat
      (@panMemLoadByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be) = some confBytes)
    (hb2 : readBytearrayWordHOL (byteWidth := 8) x2 x3.toNat
      (@panMemLoadByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be) = some arrBytes)
    (h : (ret (Sum.inr (none, writeMem s x2 arrBytes)) :
        HolItree
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width))
          (HolFfiName × List (BitVec 8) × List (BitVec 8))
          ((HolFfiOutcome ⊕ List (BitVec 8)) ⊕
            (Option (PanSemResultExact width) × PanBStateFiniteExact width)))
      = ret (Sum.inr (res, t)))
    (hexp : fname.explode = []) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi)
          (.extCall fname configuration configurationLength array arrayLength) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  have hp := (itree_11.1 _ _).mp h
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
  obtain ⟨hres, ht⟩ := hp
  subst hres
  subst ht
  refine ⟨1, 1, ⟨fun ffi' => ?_, by simp, by simp, le_rfl⟩⟩
  simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_extCall_source,
    evalHOLFiniteExtClassical, readBytearrayExt, h0, h1, h2, h3, hb1, hb2]
  have hname : fname = Flapjack.Basis.Pure.MlString.MlString.implode [] := by
    rw [← Flapjack.Basis.Pure.MlString.MlString.implode_explode fname, hexp]
  rw [hname]
  simp only [callFFIHOL, ite_true]
  rw [ofExactMemExt]
  simp only [extHOL]
  rfl

open PanSemStateFiniteExact in
open Flapjack.Basis.Pure.MlString in
private theorem extCallAux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (fname : MlS)
    (configuration configurationLength array arrayLength : ExpHOL width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (.extCall fname configuration configurationLength array arrayLength) s =
      ret (.inr (res, t))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi)
          (.extCall fname configuration configurationLength array arrayLength) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
      rw [@holMrecExtCall width ‹NeZero width› fname configuration configurationLength
        array arrayLength s (fun a => Classical.propDecidable (s.memaddrs a))] at h
      cases h0 : @evalBStateHOLFinite width ‹NeZero width› s
        (fun a => Classical.propDecidable (s.memaddrs a)) configuration with
      | none =>
          simp only [h0] at h
          refine errorGoalOf s res t
            (.extCall fname configuration
            configurationLength array arrayLength) h ?_
          intro ffi
          simp only [evaluateHOLFiniteState_extCall_source,
            evalHOLFiniteExtClassical,
            h0]
      | some v0 =>
          match v0 with
          | .val (.word x0) =>
              cases h1 : @evalBStateHOLFinite width ‹NeZero width› s
                (fun a => Classical.propDecidable (s.memaddrs a)) configurationLength with
              | none =>
                  simp only [h0, h1] at h
                  refine errorGoalOf s res t
                    (.extCall fname configuration
                    configurationLength array arrayLength) h ?_
                  intro ffi
                  simp only [evaluateHOLFiniteState_extCall_source,
                    evalHOLFiniteExtClassical,
                    h0,
                    h1]
              | some v1 =>
                  match v1 with
                  | .val (.word x1) =>
                      cases h2 : @evalBStateHOLFinite width ‹NeZero width› s
                        (fun a => Classical.propDecidable (s.memaddrs a)) array with
                      | none =>
                          simp only [h0, h1, h2] at h
                          refine errorGoalOf s res t
                            (.extCall fname configuration
                            configurationLength array arrayLength) h ?_
                          intro ffi
                          simp only [evaluateHOLFiniteState_extCall_source,
                            evalHOLFiniteExtClassical,
                            h0,
                            h1,
                            h2]
                      | some v2 =>
                          match v2 with
                          | .val (.word x2) =>
                              cases h3 : @evalBStateHOLFinite width ‹NeZero width› s
                                (fun a => Classical.propDecidable (s.memaddrs a)) arrayLength with
                              | none =>
                                  simp only [h0, h1, h2, h3] at h
                                  refine errorGoalOf s res t
                                    (.extCall fname configuration
                                    configurationLength array arrayLength) h ?_
                                  intro ffi
                                  simp only [evaluateHOLFiniteState_extCall_source,
                                    evalHOLFiniteExtClassical,
                                    h0,
                                    h1,
                                    h2,
                                    h3]
                              | some v3 =>
                                  match v3 with
                                  | .val (.word x3) =>
                                      cases hb1 : readBytearrayWordHOL (byteWidth := 8) x0 x1.toNat
                                        (@panMemLoadByteWord8HOL width ‹NeZero width›
                                          s.memory s.memaddrs
                                        (fun a => Classical.propDecidable (s.memaddrs a)) s.be) with
                                      | none =>
                                          simp only [h0, h1, h2, h3, hb1] at h
                                          refine errorGoalOf s res t
                                            (.extCall fname configuration
                                            configurationLength array arrayLength) h ?_
                                          intro ffi
                                          simp only [evaluateHOLFiniteState_extCall_source,
                                            evalHOLFiniteExtClassical,
                                            readBytearrayExt,
                                            h0,
                                            h1,
                                            h2,
                                            h3,
                                            hb1]
                                      | some confBytes =>
                                          cases hb2 :
                                            readBytearrayWordHOL (byteWidth := 8) x2 x3.toNat
                                            (@panMemLoadByteWord8HOL width ‹NeZero width›
                                              s.memory s.memaddrs
                                        (fun a => Classical.propDecidable (s.memaddrs a)) s.be) with
                                          | none =>
                                              simp only [h0, h1, h2, h3, hb1, hb2] at h
                                              refine errorGoalOf s res t
                                                (.extCall fname configuration
                                                configurationLength array arrayLength) h ?_
                                              intro ffi
                                              simp only [evaluateHOLFiniteState_extCall_source,
                                                evalHOLFiniteExtClassical,
                                                readBytearrayExt,
                                                h0,
                                                h1,
                                                h2,
                                                h3,
                                                hb1,
                                                hb2]
                                                  | some arrBytes =>
                                                  by_cases hne : fname.explode ≠ []
                                                  · simp only [h0, h1, h2,
                                                      h3, hb1, hb2] at h
                                                    rw [ite_eq_left hne] at h
                                                    exact absurd h
                                                      (itree_distinct.2.1 _ _ _).symm
                                                  · have hexp : fname.explode = [] := by
                                                      simpa using hne
                                                    have hneg : ¬(fname.explode ≠ []) := by
                                                      rw [hexp]
                                                      simp
                                                    simp only [h0, h1, h2, h3, hb1, hb2] at h
                                                    rw [ite_eq_right hneg] at h
                                                    exact extCallEmptyAux
                                                      s res t fname
                                                      configuration
                                                      configurationLength
                                                      array arrayLength
                                                      x0 x1 x2 x3 confBytes arrBytes
                                                      h0 h1 h2 h3 hb1 hb2
                                                      (show ret (Sum.inr (none,
                                                        writeMem s x2 arrBytes)) =
                                                        ret (Sum.inr (res, t)) from h)
                                                      hexp
                                  | .rStruct f3 =>
                                      simp only [h0, h1, h2, h3] at h
                                      refine errorGoalOf s res t
                                        (.extCall fname configuration
                                        configurationLength array arrayLength) h ?_
                                      intro ffi
                                      simp only [evaluateHOLFiniteState_extCall_source,
                                        evalHOLFiniteExtClassical,
                                        h0,
                                        h1,
                                        h2,
                                        h3]
                                  | .nStruct f3 g3 =>
                                      simp only [h0, h1, h2, h3] at h
                                      refine errorGoalOf s res t
                                        (.extCall fname configuration
                                        configurationLength array arrayLength) h ?_
                                      intro ffi
                                      simp only [evaluateHOLFiniteState_extCall_source,
                                        evalHOLFiniteExtClassical,
                                        h0,
                                        h1,
                                        h2,
                                        h3]
                          | .rStruct f2 =>
                              simp only [h0, h1, h2] at h
                              refine errorGoalOf s res t
                                (.extCall fname configuration
                                configurationLength array arrayLength) h ?_
                              intro ffi
                              simp only [evaluateHOLFiniteState_extCall_source,
                                evalHOLFiniteExtClassical,
                                h0,
                                h1,
                                h2]
                          | .nStruct f2 g2 =>
                              simp only [h0, h1, h2] at h
                              refine errorGoalOf s res t
                                (.extCall fname configuration
                                configurationLength array arrayLength) h ?_
                              intro ffi
                              simp only [evaluateHOLFiniteState_extCall_source,
                                evalHOLFiniteExtClassical,
                                h0,
                                h1,
                                h2]
                  | .rStruct f1 =>
                      simp only [h0, h1] at h
                      refine errorGoalOf s res t
                        (.extCall fname configuration
                        configurationLength array arrayLength) h ?_
                      intro ffi
                      simp only [evaluateHOLFiniteState_extCall_source,
                        evalHOLFiniteExtClassical,
                        h0,
                        h1]
                  | .nStruct f1 g1 =>
                      simp only [h0, h1] at h
                      refine errorGoalOf s res t
                        (.extCall fname configuration
                        configurationLength array arrayLength) h ?_
                      intro ffi
                      simp only [evaluateHOLFiniteState_extCall_source,
                        evalHOLFiniteExtClassical,
                        h0,
                        h1]
          | .rStruct f0 =>
              simp only [h0] at h
              refine errorGoalOf s res t
                (.extCall fname configuration
                configurationLength array arrayLength) h ?_
              intro ffi
              simp only [evaluateHOLFiniteState_extCall_source,
                evalHOLFiniteExtClassical,
                h0]
          | .nStruct f0 g0 =>
              simp only [h0] at h
              refine errorGoalOf s res t
                (.extCall fname configuration
                configurationLength array arrayLength) h ?_
              intro ffi
              simp only [evaluateHOLFiniteState_extCall_source,
                evalHOLFiniteExtClassical,
                h0]

private theorem store32Aux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (destination source : ExpHOL width)
    (hr : hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (.store32 destination source, s) = ret (.inr (res, t))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) 
            (.store32 destination source : ProgHOL width) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  simp only [hProg, hProgStore32] at hr
  cases hdst : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) destination with
  | none =>
      simp only [hdst] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
          evalExtClassical, hdst],
        by simp, by simp, le_rfl⟩⟩
  | some dv =>
      cases dv with
      | val wv =>
          cases wv with
          | word address =>
              cases hsrc : @evalBStateHOLFinite width ‹NeZero width› s
                  (fun a => Classical.propDecidable (s.memaddrs a)) source with
              | none =>
                  simp only [hdst, hsrc] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
                      evalExtClassical, hdst, hsrc],
                    by simp, by simp, le_rfl⟩⟩
              | some sv =>
                  cases sv with
                  | val ww =>
                      cases ww with
                      | word value =>
                          cases hmem : @panMemStore32HOL width ‹NeZero width› s.memory
                              s.memaddrs (fun a => Classical.propDecidable (s.memaddrs a))
                              s.be address (BitVec.ofNat 32 value.toNat) with
                          | none =>
                              simp only [hdst, hsrc, hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
                                  evalExtClassical, hdst, hsrc, hmem, memStore32Ext],
                                by simp, by simp, le_rfl⟩⟩
                          | some memory =>
                              simp only [hdst, hsrc, hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
                                  evalExtClassical, hdst, hsrc, hmem, memStore32Ext, memoryExt],
                                by simp, by simp, le_rfl⟩⟩
                  | rStruct fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
                  | nStruct name fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
      | rStruct fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩
      | nStruct name fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store32,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩

private theorem storeByteAux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (destination source : ExpHOL width)
    (hr : hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (.storeByte destination source, s) = ret (.inr (res, t))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) 
            (.storeByte destination source : ProgHOL width) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  simp only [hProg, hProgStoreByte] at hr
  cases hdst : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) destination with
  | none =>
      simp only [hdst] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
          evalExtClassical, hdst],
        by simp, by simp, le_rfl⟩⟩
  | some dv =>
      cases dv with
      | val wv =>
          cases wv with
          | word address =>
              cases hsrc : @evalBStateHOLFinite width ‹NeZero width› s
                  (fun a => Classical.propDecidable (s.memaddrs a)) source with
              | none =>
                  simp only [hdst, hsrc] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
                      evalExtClassical, hdst, hsrc],
                    by simp, by simp, le_rfl⟩⟩
              | some sv =>
                  cases sv with
                  | val ww =>
                      cases ww with
                      | word value =>
                          cases hmem : @panMemStoreByteWord8HOL width ‹NeZero width› s.memory
                              s.memaddrs (fun a => Classical.propDecidable (s.memaddrs a))
                              s.be address (BitVec.ofNat 8 value.toNat) with
                          | none =>
                              simp only [hdst, hsrc, hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
                                  evalExtClassical, hdst, hsrc, hmem, memStoreByteExt],
                                by simp, by simp, le_rfl⟩⟩
                          | some memory =>
                              simp only [hdst, hsrc, hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
                                  evalExtClassical, hdst, hsrc, hmem, memStoreByteExt,
                                      memoryExt],
                                by simp, by simp, le_rfl⟩⟩
                  | rStruct fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
                  | nStruct name fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
      | rStruct fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩
      | nStruct name fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩

private theorem shMemLoadAux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (operation : OpSize) (kind : VarKind) (name : MlS) 
        (address : ExpHOL width)
    (hr : hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (.shMemLoad operation kind name address, s) = ret (.inr (res, t))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) 
            (.shMemLoad operation kind name address : ProgHOL width) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  simp only [hProg, hProgShMemLoad] at hr
  cases haddr : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) address with
  | none =>
      simp only [haddr] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
          evalHOLFiniteExtClassical, haddr],
        by simp, by simp, le_rfl⟩⟩
  | some av =>
      cases av with
      | val wv =>
          cases wv with
          | word addr =>
              cases hkv : lookupKvarBState kind name s with
              | none =>
                  simp only [haddr, hkv] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                      evalHOLFiniteExtClassical, lookupKvarExt, haddr, hkv],
                    by simp, by simp, le_rfl⟩⟩
              | some kv =>
                  cases kv with
                  | val lv =>
                      cases lv with
                      | word _ =>
                          by_cases hbc : nbOpHOL operation = 0
                          · simp only [haddr, hkv, hbc, ite_true] at hr
                            by_cases hmem : s.shMemaddrs addr
                            · simp only [hmem, ite_true] at hr
                              exact absurd hr (itree_distinct.2.1 _ _ _).symm
                            · rw [ite_eq_right hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only
                                    [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                                  PanSemStateFiniteExact.shMemLoadHOLFiniteExact, shMemaddrsExt,
                                  ite_true, ite_false,
                                  evalHOLFiniteExtClassical, lookupKvarExt, haddr, hkv, hbc,
                                      hmem],
                                by simp, by simp, le_rfl⟩⟩
                          · simp only [haddr, hkv, hbc, ite_false] at hr
                            by_cases hmem : s.shMemaddrs (panByteAlignHOL addr)
                            · simp only [hmem, ite_true] at hr
                              exact absurd hr (itree_distinct.2.1 _ _ _).symm
                            · rw [ite_eq_right hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only
                                    [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                                  PanSemStateFiniteExact.shMemLoadHOLFiniteExact, shMemaddrsExt,
                                  ite_false,
                                  evalHOLFiniteExtClassical, lookupKvarExt, haddr, hkv, hbc,
                                      hmem],
                                by simp, by simp, le_rfl⟩⟩
                  | rStruct fields =>
                      simp only [haddr, hkv] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                          evalHOLFiniteExtClassical, lookupKvarExt, haddr, hkv],
                        by simp, by simp, le_rfl⟩⟩
                  | nStruct nm flds =>
                      simp only [haddr, hkv] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                          evalHOLFiniteExtClassical, lookupKvarExt, haddr, hkv],
                        by simp, by simp, le_rfl⟩⟩
      | rStruct fields =>
          simp only [haddr] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
              evalHOLFiniteExtClassical, haddr],
            by simp, by simp, le_rfl⟩⟩
      | nStruct nm flds =>
          simp only [haddr] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
              evalHOLFiniteExtClassical, haddr],
            by simp, by simp, le_rfl⟩⟩

private theorem shMemStoreAux {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width) (operation : OpSize) (address value : ExpHOL width)
    (hr : hProg (β := HolFfiOutcome ⊕ List (BitVec 8))
      (.shMemStore operation address value, s) = ret (.inr (res, t))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) 
            (.shMemStore operation address value : ProgHOL width) =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  simp only [hProg, hProgShMemStore] at hr
  cases hdst : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) address with
  | none =>
      simp only [hdst] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
          evalExtClassical, hdst],
        by simp, by simp, le_rfl⟩⟩
  | some dv =>
      cases dv with
      | val wv =>
          cases wv with
          | word addr =>
              cases hsrc : @evalBStateHOLFinite width ‹NeZero width› s
                  (fun a => Classical.propDecidable (s.memaddrs a)) value with
              | none =>
                  simp only [hdst, hsrc] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                      evalExtClassical, hdst, hsrc],
                    by simp, by simp, le_rfl⟩⟩
              | some sv =>
                  cases sv with
                  | val wsv =>
                      cases wsv with
                      | word bytes =>
                          by_cases hbc : nbOpHOL operation = 0
                          · simp only [hdst, hsrc, hbc, ite_true] at hr
                            by_cases hmem : s.shMemaddrs addr
                            · simp only [hmem, ite_true] at hr
                              exact absurd hr (itree_distinct.2.1 _ _ _).symm
                            · rw [ite_eq_right hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only
                                    [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                                  shMemStoreHOLExact, shMemaddrsExt,
                                  ite_true, ite_false,
                                  evalExtClassical, hdst, hsrc, hbc, hmem, ofExactExt],
                                by simp, by simp, le_rfl⟩⟩
                          · simp only [hdst, hsrc, hbc, ite_false] at hr
                            by_cases hmem : s.shMemaddrs (panByteAlignHOL addr)
                            · simp only [hmem, ite_true] at hr
                              exact absurd hr (itree_distinct.2.1 _ _ _).symm
                            · rw [ite_eq_right hmem] at hr
                              have hp := (itree_11.1 _ _).mp hr
                              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                              obtain ⟨hres, ht⟩ := hp
                              subst hres
                              subst ht
                              exact ⟨1, 1, ⟨fun _ => by
                                simp only
                                    [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                                  shMemStoreHOLExact, shMemaddrsExt,
                                  ite_false,
                                  evalExtClassical, hdst, hsrc, hbc, hmem, ofExactExt],
                                by simp, by simp, le_rfl⟩⟩
                  | rStruct fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
                  | nStruct name fields =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
      | rStruct fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩
      | nStruct name fields =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩

/-- Internal form of `holMrecRetEvaluate` with the state parameters last, for
    the size-of induction. -/
private theorem mrecRetEvaluateAux {width : Nat} {σ : Type} [NeZero width] :
    ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
      (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
      hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t)) →
      ∃ k k' : Nat,
        (∀ ffi : HolFfiState σ,
          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
            (res, extHOL t k' ffi)) ∧
        res ≠ some .timeOut ∧
        (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k := by
  intro p
  refine progHOL_sizeOf_induction (motive := fun p => ∀ s res t,
    hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t)) →
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
          (res, extHOL t k' ffi)) ∧
      res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k) ?_ p
  intro p ih s res t h
  obtain ⟨r, hr, rfl⟩ := holMrecRetElim hProgStep
    (hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (p, s)) _ h
  cases p with
  | skip =>
      simp only [hProg] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by simp [PanSemStateFiniteExact.evaluateHOLFiniteState_skip],
        by simp, by simp, le_rfl⟩⟩
  | annot tag text =>
      simp only [hProg] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by simp [PanSemStateFiniteExact.evaluateHOLFiniteState_annot],
        by simp, by simp, le_rfl⟩⟩
  | «break» =>
      simp only [hProg] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by simp [PanSemStateFiniteExact.evaluateHOLFiniteState_break],
        by simp, by simp, le_rfl⟩⟩
  | «continue» =>
      simp only [hProg] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 1, ⟨fun _ => by simp [PanSemStateFiniteExact.evaluateHOLFiniteState_continue],
        by simp, by simp, le_rfl⟩⟩
  | tick =>
      simp only [hProg] at hr
      have hp := (itree_11.1 _ _).mp hr
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
      obtain ⟨hres, ht⟩ := hp
      subst hres
      subst ht
      exact ⟨1, 0, ⟨fun _ => by
          simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_tick]
          rfl, by simp, by simp, by decide⟩⟩
  | assign kind name value =>
      simp only [hProg, hProgAssign] at hr
      cases hval : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) value with
      | none =>
          simp only [hval] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_assign,
              evalExtClassical, hval],
            by simp, by simp, le_rfl⟩⟩
      | some v =>
          simp only [hval] at hr
          cases hvalid : isValidValueBState s kind name v with
          | true =>
              simp only [hvalid, ite_true] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_assign,
                  evalExtClassical, hval, isValidValueExt, setKvarExt, hvalid]
                simp,
                by simp, by simp, le_rfl⟩⟩
          | false =>
              simp only [hvalid] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_assign,
                  evalExtClassical, hval, isValidValueExt, hvalid]
                simp,
                by simp, by simp, le_rfl⟩⟩
  | primitive name operator arguments =>
      simp only [hProg, hProgPrimitive] at hr
      cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e) with
      | none =>
          simp only [hargs] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive,
              evalListExtClassical, hargs],
            by simp, by simp, le_rfl⟩⟩
      | some values =>
          simp only [hargs] at hr
          cases hpan : panPrimopHOLExact operator values with
          | none =>
              simp only [hpan] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive,
                  evalListExtClassical, hargs, hpan],
                by simp, by simp, le_rfl⟩⟩
          | some v =>
              simp only [hpan] at hr
              cases hvalid : isValidValueBState s .local name v with
              | true =>
                  simp only [hvalid] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive,
                      evalListExtClassical, hargs, hpan, isValidValueExt, setVarExt, hvalid]
                    simp,
                    by simp, by simp, le_rfl⟩⟩
              | false =>
                  simp only [hvalid] at hr
                  have hp := (itree_11.1 _ _).mp hr
                  simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                  obtain ⟨hres, ht⟩ := hp
                  subst hres
                  subst ht
                  exact ⟨1, 1, ⟨fun _ => by
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive,
                      evalListExtClassical, hargs, hpan, isValidValueExt, hvalid]
                    simp,
                    by simp, by simp, le_rfl⟩⟩
  | «return» value =>
      simp only [hProg, hProgReturn] at hr
      cases hval : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) value with
      | none =>
          simp only [hval] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_return,
              evalExtClassical, hval],
            by simp, by simp, le_rfl⟩⟩
      | some v =>
          simp only [hval] at hr
          by_cases hsize : Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL s.structs
              (shapeOfHOLExact v) ≤ 32
          · simp only [hsize, ite_eq_left] at hr
            have hp := (itree_11.1 _ _).mp hr
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
            obtain ⟨hres, ht⟩ := hp
            subst hres
            subst ht
            exact ⟨1, 1, ⟨fun ffi => by
              have hc : Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL
                  (extHOL s 1 ffi).structs (shapeOfHOLExact v) ≤ 32 := hsize
              simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_return,
                evalExtClassical, hval, hc, ite_eq_left, emptyLocalsExt],
              by simp, by simp, le_rfl⟩⟩
          · simp only [hsize, ite_false] at hr
            have hp := (itree_11.1 _ _).mp hr
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
            obtain ⟨hres, ht⟩ := hp
            subst hres
            subst ht
            exact ⟨1, 1, ⟨fun ffi => by
              have hc : ¬ Flapjack.Pancake.PanLang.sizeOfShapeWithContextHOL
                  (extHOL s 1 ffi).structs (shapeOfHOLExact v) ≤ 32 := hsize
              simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_return,
                evalExtClassical, hval, hc, ite_false],
              by simp, by simp, le_rfl⟩⟩
  | store destination source =>
      simp only [hProg, hProgStore] at hr
      cases hdst : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          simp only [hdst] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
              evalExtClassical, hdst],
            by simp, by simp, le_rfl⟩⟩
      | some dv =>
          cases dv with
          | val wv =>
              cases wv with
              | word address =>
                  cases hsrc : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      simp only [hdst, hsrc] at hr
                      have hp := (itree_11.1 _ _).mp hr
                      simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                      obtain ⟨hres, ht⟩ := hp
                      subst hres
                      subst ht
                      exact ⟨1, 1, ⟨fun _ => by
                        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
                          evalExtClassical, hdst, hsrc],
                        by simp, by simp, le_rfl⟩⟩
                  | some sv =>
                      cases hmem : @panMemStoresHOL width ‹NeZero width› address 
                          (flattenHOL sv) s.memaddrs
                          (fun a => Classical.propDecidable (s.memaddrs a)) s.memory with
                      | none =>
                          simp only [hdst, hsrc, hmem] at hr
                          have hp := (itree_11.1 _ _).mp hr
                          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                          obtain ⟨hres, ht⟩ := hp
                          subst hres
                          subst ht
                          exact ⟨1, 1, ⟨fun _ => by
                            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
                              evalExtClassical, hdst, hsrc, hmem, memStoresExt],
                            by simp, by simp, le_rfl⟩⟩
                      | some memory =>
                          simp only [hdst, hsrc, hmem] at hr
                          have hp := (itree_11.1 _ _).mp hr
                          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                          obtain ⟨hres, ht⟩ := hp
                          subst hres
                          subst ht
                          exact ⟨1, 1, ⟨fun _ => by
                            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
                              evalExtClassical, hdst, hsrc, hmem, memStoresExt, memoryExt],
                            by simp, by simp, le_rfl⟩⟩
          | rStruct fields =>
              simp only [hdst] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
                  evalExtClassical, hdst],
                by simp, by simp, le_rfl⟩⟩
          | nStruct name fields =>
              simp only [hdst] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_store,
                  evalExtClassical, hdst],
                by simp, by simp, le_rfl⟩⟩
  | store32 destination source =>
      exact store32Aux s res t destination source hr
  | storeByte destination source =>
      exact storeByteAux s res t destination source hr
  | shMemLoad operation kind name address =>
      exact shMemLoadAux s res t operation kind name address hr
  | shMemStore operation address value =>
      exact shMemStoreAux s res t operation address value hr
  | raise exceptionId expression =>
      simp only [hProg, hProgRaise] at hr
      cases hshape : s.eshapes.lookup exceptionId with
      | none =>
          simp only [hshape] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_raise,
              evalExtClassical, eshapesExt, hshape],
            by simp, by simp, le_rfl⟩⟩
      | some shape =>
          cases hvalue : @evalBStateHOLFinite width ‹NeZero width› s
              (fun a => Classical.propDecidable (s.memaddrs a)) expression with
          | none =>
              simp only [hshape, hvalue] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_raise,
                  evalExtClassical, eshapesExt, hshape, hvalue],
                by simp, by simp, le_rfl⟩⟩
          | some v =>
              by_cases hc : (shapeEqHOL (shapeOfHOLExact v) shape ∧
                  sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact v) ≤ 32)
              · simp only [hshape, hvalue, hc] at hr
                have hp := (itree_11.1 _ _).mp hr
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                obtain ⟨hres, ht⟩ := hp
                subst hres
                subst ht
                have hcond : shapeOfHOLExact v = shape ∧
                    sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact v) ≤ 32 :=
                  ⟨(shapeEqHOL_eq_true (shapeOfHOLExact v) shape).mp hc.1, hc.2⟩
                exact ⟨1, 1, ⟨fun ffi' => by
                  simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_raise,
                    evalExtClassical, eshapesExt, emptyLocalsExt,
                    hshape, hvalue]
                  have hcond' : shapeOfHOLExact v = shape ∧
                      sizeOfShapeWithContextHOL (extHOL s 1 ffi').structs
                        (shapeOfHOLExact v) ≤ 32 := by
                    rw [structsExt]
                    exact hcond
                  rw [ite_eq_left hcond'],
                  by simp, by simp, le_rfl⟩⟩
              · simp only [hshape, hvalue, hc] at hr
                have hp := (itree_11.1 _ _).mp hr
                simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                obtain ⟨hres, ht⟩ := hp
                subst hres
                subst ht
                have hcond : ¬(shapeOfHOLExact v = shape ∧
                    sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact v) ≤ 32) := by
                  rintro ⟨heq, hsz⟩
                  exact hc ⟨(shapeEqHOL_eq_true (shapeOfHOLExact v) shape).mpr heq, hsz⟩
                exact ⟨1, 1, ⟨fun ffi' => by
                  simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_raise,
                    evalExtClassical, eshapesExt, hshape, hvalue]
                  have hcond' : ¬(shapeOfHOLExact v = shape ∧
                      sizeOfShapeWithContextHOL (extHOL s 1 ffi').structs
                        (shapeOfHOLExact v) ≤ 32) := by
                    rw [structsExt]
                    exact hcond
                  rw [ite_eq_right hcond'],
                  by simp, by simp, le_rfl⟩⟩
  | seq first second =>
      simp only [hProg, hProgSeq] at hr
      exact absurd hr (itree_distinct.2.1 _ _ _).symm
  | ite guard thenProgram elseProgram =>
      simp only [hProg, hProgCond] at hr
      cases hg : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) guard with
      | none =>
          simp only [hg] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_ite,
              evalExtClassical, hg],
            by simp, by simp, le_rfl⟩⟩
      | some v =>
          cases v with
          | val wv =>
              cases wv with
              | word value =>
                  simp only [hg] at hr
                  exact absurd hr (itree_distinct.2.1 _ _ _).symm
          | rStruct fields =>
              simp only [hg] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_ite,
                  evalExtClassical, hg],
                by simp, by simp, le_rfl⟩⟩
          | nStruct nm flds =>
              simp only [hg] at hr
              have hp := (itree_11.1 _ _).mp hr
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_ite,
                  evalExtClassical, hg],
                by simp, by simp, le_rfl⟩⟩
  | dec name shape initializer body =>
      simp only [hProg, hProgDec] at hr
      cases hinit : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) initializer with
      | none =>
          simp only [hinit] at hr
          have hp := (itree_11.1 _ _).mp hr
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_dec_total,
              evalExtClassical, hinit],
            by simp, by simp, le_rfl⟩⟩
      | some value =>
          by_cases hs : shapeEqHOL shape (shapeOfHOLExact value) = true
          · simp only [hinit, hs] at hr
            exact absurd hr (itree_distinct.2.1 _ _ _).symm
          · have hsFalse : shapeEqHOL shape (shapeOfHOLExact value) = false := by
              cases h : shapeEqHOL shape (shapeOfHOLExact value) with
              | false => rfl
              | true => exact absurd h hs
            simp only [hinit, hsFalse] at hr
            have hp := (itree_11.1 _ _).mp hr
            simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
            obtain ⟨hres, ht⟩ := hp
            subst hres
            subst ht
            exact ⟨1, 1, ⟨fun _ => by
              simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_dec_total,
                evalExtClassical, hinit, hsFalse, Bool.false_eq_true, ite_false],
              by simp, by simp, le_rfl⟩⟩
  | «while» guard body =>
      rw [@holMrecWhile width ‹NeZero width› guard body s
        (fun a => Classical.propDecidable (s.memaddrs a))] at h
      cases hg : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) guard with
      | none =>
          rw [hg] at h
          have hp := (itree_11.1 _ _).mp h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          exact ⟨1, 1, ⟨fun _ => by
            rw [PanSemStateFiniteExact.evaluateHOLFiniteState_while_total]
            rw [evalHOLFiniteExtClassical]
            simp only [hg],
            by simp, by simp, le_rfl⟩⟩
      | some v =>
          cases v with
          | val wv =>
              cases wv with
              | word value =>
                  by_cases hz : value = 0
                  · have hz' : ¬(value ≠ 0) := by
                      rw [hz]
                      simp
                    simp only [hg, hz, ite_true] at h
                    have hp := (itree_11.1 _ _).mp h
                    simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
                    obtain ⟨hres, ht⟩ := hp
                    subst hres
                    subst ht
                    exact ⟨1, 1, ⟨fun _ => by
                      rw [PanSemStateFiniteExact.evaluateHOLFiniteState_while_total]
                      rw [evalHOLFiniteExtClassical]
                      simp only [hg, hz', ite_false],
                      by simp, by simp, le_rfl⟩⟩
                  · simp only [hg, hz, ite_false] at h
                    exact absurd h.symm (itree_distinct.1 _ _)
          | rStruct fields =>
              rw [hg] at h
              have hp := (itree_11.1 _ _).mp h
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_while_total,
                  evalHOLFiniteExtClassical, hg],
                by simp, by simp, le_rfl⟩⟩
          | nStruct nm flds =>
              rw [hg] at h
              have hp := (itree_11.1 _ _).mp h
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              exact ⟨1, 1, ⟨fun _ => by
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_while_total,
                  evalHOLFiniteExtClassical, hg],
                by simp, by simp, le_rfl⟩⟩
  | call callType functionName arguments =>
      rw [@holMrecCall width ‹NeZero width› callType functionName arguments s
        (fun a => Classical.propDecidable (s.memaddrs a))] at h
      cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e) with
      | none =>
          simp only [hargs] at h
          have hp := (itree_11.1 _ _).mp h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          refine ⟨1, 1, ⟨fun ffi' => ?_, by simp, by simp, le_rfl⟩⟩
          refine evaluateHOLFiniteState_call_args_none
            (extHOL s 1 ffi') callType functionName arguments ?_
          simpa only [evalListExt] using hargs
      | some args =>
          cases hlook : PanSemStateFiniteExact.lookupCodeCanonicalHOL s.code functionName args with
          | none =>
              simp only [hargs, hlook] at h
              have hp := (itree_11.1 _ _).mp h
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              refine ⟨1, 1, ⟨fun ffi' => ?_, by simp, by simp, le_rfl⟩⟩
              refine evaluateHOLFiniteState_call_lookup_none
                (extHOL s 1 ffi') callType functionName arguments args ?_ ?_
              · simpa only [evalListExt] using hargs
              · rw [codeExt]
                exact lookupCodeNoneOfCanonical s.code functionName args hlook
          | some triple =>
              simp only [hargs, hlook] at h
              exact absurd h.symm (itree_distinct.1 _ _)
  | decCall resultVariable shape functionName arguments continuation =>
      rw [@holMrecDecCall width ‹NeZero width› resultVariable shape functionName arguments
        continuation s (fun a => Classical.propDecidable (s.memaddrs a))] at h
      cases hargs : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e) with
      | none =>
          simp only [hargs] at h
          have hp := (itree_11.1 _ _).mp h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
          obtain ⟨hres, ht⟩ := hp
          subst hres
          subst ht
          refine ⟨1, 1, ⟨fun ffi' => ?_, by simp, by simp, le_rfl⟩⟩
          rw [PanSemStateFiniteExact.evaluateHOLFiniteState_decCall_total]
          rw [evalListExt]
          simp only [hargs]
      | some args =>
          cases hlook : PanSemStateFiniteExact.lookupCodeCanonicalHOL s.code functionName args with
          | none =>
              simp only [hargs, hlook] at h
              have hp := (itree_11.1 _ _).mp h
              simp only [Sum.inr.injEq, Prod.mk.injEq] at hp
              obtain ⟨hres, ht⟩ := hp
              subst hres
              subst ht
              refine ⟨1, 1, ⟨fun ffi' => ?_, by simp, by simp, le_rfl⟩⟩
              rw [PanSemStateFiniteExact.evaluateHOLFiniteState_decCall_total]
              rw [evalListExt]
              simp only [hargs, codeExt]
              rw [lookupCodeNoneOfCanonical s.code functionName args hlook]
          | some triple =>
              simp only [hargs, hlook] at h
              exact absurd h.symm (itree_distinct.1 _ _)
  | extCall functionName configuration configurationLength array arrayLength =>
      exact extCallAux s res t functionName configuration configurationLength array
        arrayLength h

/-- HOL `mrec_Ret_evaluate` (`pan_itreeEquivProofScript.sml:1218`): when the
interaction-tree semantics of a program is a `Ret` answer, the functional
evaluator agrees with it at the same state, for every FFI state and with
the caller's clock not decreasing. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml" "mrec_Ret_evaluate" 1218
(words_as_type_indexed_bitvec)]
theorem holMrecRetEvaluate {width : Nat} {σ : Type} [NeZero width]
(p : ProgHOL width) (s : PanBStateFiniteExact width)
(res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width) :
hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t)) →
∃ k k' : Nat, ∀ ffi : HolFfiState σ,
  PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
    (res, extHOL t k' ffi) ∧
    res ≠ some .timeOut ∧
    (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) ∧ k' ≤ k :=
fun h =>
  let ⟨k, k', hEq, hne, hffi, hle⟩ := mrecRetEvaluateAux p s res t h
  ⟨k, k', fun ffi => ⟨hEq ffi, hne, hffi, hle⟩⟩

/-! ### Helpers for `mrec_FUNPOW_Ret_evaluate`

The `Tau`/`Ret`/`Vis` injectivity and impossibility lemmas are private in
`PanItree/Theorems.lean`, so this module carries its own copies for the
`FUNPOW` clock theorem.  The record lemmas relate an `ext`-built `panSem` state
to its `bstate` under clock shifts and field updates; they all hold
definitionally because `extHOL` copies the fields unchanged. -/

private theorem holTauInj {α ε ρ : Type} {a b : HolItree α ε ρ} (h : tau a = tau b) :
    a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).2.1 a b |>.mp h

private theorem holRetInj {α ε ρ : Type} {a b : ρ} (h : (ret a : HolItree α ε ρ) = ret b) :
    a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).1 a b |>.mp h

private theorem holTauNeRet {α ε ρ : Type} (a : HolItree α ε ρ) (b : ρ) :
    (tau a : HolItree α ε ρ) ≠ ret b :=
  fun h => itree_distinct.1 b a h.symm

private theorem holRetNeTauIter {α ε ρ : Type} (a : ρ) (n : Nat) (b : ρ) :
    (ret a : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) :=
  fun h => itree_distinct.1 a ((tau^[n]) (ret b)) h

private theorem holVisNeTauIter {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (n : Nat)
    (b : ρ) : (vis e g : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) :=
  fun h => (itree_distinct.2.2 _ e g).symm h

private theorem holRetEqTauIter {α ε ρ : Type} (r : ρ) (n : Nat) (x : ρ)
    (h : (ret r : HolItree α ε ρ) = (tau^[n]) (ret x)) : r = x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holRetInj h
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (holRetNeTauIter r j x)

private theorem holTauEqTauIter {α ε ρ : Type} (X : HolItree α ε ρ) (n : Nat) (x : ρ)
    (h : (tau X : HolItree α ε ρ) = (tau^[n]) (ret x)) :
    ∃ j, n = j + 1 ∧ X = (tau^[j]) (ret x) := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact absurd h (holTauNeRet X x)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact ⟨j, rfl, holTauInj h⟩

private theorem holShapeEqComm (left right : ShapeHOL) :
    shapeEqHOL left right = shapeEqHOL right left := by
  by_cases hab : left = right
  · subst hab
    rfl
  · have h1 : shapeEqHOL left right = false := by
      cases h : shapeEqHOL left right with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true left right).mp h) hab
    have h2 : shapeEqHOL right left = false := by
      cases h : shapeEqHOL right left with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true right left).mp h) (Ne.symm hab)
    rw [h1, h2]

private theorem holExtWithClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k c : Nat) (ffi : HolFfiState σ) :
    ({ extHOL s k ffi with clock := (extHOL s k ffi).clock + c } :
        PanSemStateFiniteExact width σ) = extHOL s (k + c) ffi := rfl

private theorem holExtWithLocals {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (x : HolFiniteMapExact MlS (ValueHOL width)) :
    ({ extHOL s k ffi with locals := x } : PanSemStateFiniteExact width σ) =
      extHOL { s with locals := x } k ffi := rfl

private theorem holResVarExt {width : Nat} {σ : Type} [NeZero width]
    (s s' : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ) (name : MlS) :
    HolFiniteMapExact.resVarEq (extHOL s' k ffi).locals (name, s.locals.lookup name) =
      PanSemStateFiniteExact.resVarHOLFinite s'.locals (name, s.locals.lookup name) := rfl

private theorem holCallEntryExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) :
    PanSemStateFiniteExact.callEntryStateHOLFinite (extHOL s k ffi) callee =
      extHOL { s with locals := callee } (k - 1) ffi := rfl

private theorem holFixClockOfLe {width : Nat} {σ : Type} [NeZero width] {β : Type}
    (state : PanSemStateFiniteExact width σ) (result : β)
    (post : PanSemStateFiniteExact width σ) (h : post.clock ≤ state.clock) :
    PanSemStateFiniteExact.fixClockHOLFinite state (result, post) = (result, post) := by
  simp only [PanSemStateFiniteExact.fixClockHOLFinite]
  rw [ite_eq_right (Nat.not_lt.mpr h)]

/-- Shift a run of `p` from start clock `k` to start clock `k + c`; the final
    clock moves by `c`.  This is HOL `evaluate_add_clock_eq` at the `ext`-built
    states of this module. -/
private theorem holEvalAddClock {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (k k' c : Nat) (hne : res ≠ some .timeOut)
    (hEq : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p = (res, extHOL t k' ffi))
    (ffi : HolFfiState σ) :
    PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s (k + c) ffi) p =
      (res, extHOL t (k' + c) ffi) := by
  have h := panPropsEvaluateAddClockEq p (extHOL s k ffi) res (extHOL t k' ffi) c
    ⟨hEq ffi, hne⟩
  rw [holExtWithClock, holExtWithClock] at h
  exact h

/-! ### `mrec_FUNPOW_Ret_evaluate`, one private step per program arm

The main theorem is a strong induction on the `Tau` count followed by a case
split on the program.  Every recursive call in an arm is at a strictly smaller
`Tau` count, so the arms only need the strong induction hypothesis; each arm is
proved here as a private step taking that hypothesis as a parameter, so the
arms can be landed and checked one at a time. -/

/-- The conclusion of `mrec_FUNPOW_Ret_evaluate` at one program and state:
a `Tau` iteration of an `INR` answer pins the functional evaluator's result for
every FFI state, keeps the caller's clock, and rules out `TimeOut` and
`FinalFFI` answers.  The conjunction order is HOL's. -/
private def MrecRetEvaluateResult {width : Nat} (σ : Type) [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width) : Prop :=
  ∃ k k' : Nat,
    (∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
        (res, extHOL t k' ffi)) ∧
    k' ≤ k ∧ res ≠ some .timeOut ∧ (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe))

/-- The `Dec` arm of `mrec_FUNPOW_Ret_evaluate` (`pan_itreeEquivProofScript.sml:
1251`): the body's `Tau` iteration determines the evaluator's answer at the
same clock, with the declared variable restored. -/
private theorem holFunpowRetDecStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width) (body : ProgHOL width)
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.dec name shape initializer body) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ (ProgHOL.dec name shape initializer body) s res t := by
  classical
  rw [holMrecDec name shape initializer body] at h
  cases hE : evalBStateHOLFinite s initializer with
  | none =>
      simp only [hE] at h
      exact absurd h (holRetNeTauIter _ _ _)
  | some value =>
      simp only [hE] at h
      cases hs : shapeEqHOL (shapeOfHOLExact value) shape with
      | false =>
          simp only [hs] at h
          exact absurd h (holRetNeTauIter _ _ _)
      | true =>
          simp only [hs, ite_true] at h
          have h2 := holTauInj h
          obtain ⟨r, n', m2, hA, hk, hsum⟩ :=
            holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
          obtain ⟨y, hy⟩ := holMrecFunpowRetINR body (setVarBState name value s) n' r hA
          rw [hy] at hA hk
          obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
            ih n' (by omega) body (setVarBState name value s) y.1 y.2 hA
          obtain ⟨result, state'⟩ := y
          dsimp only at hk
          have hrt := holRetEqTauIter _ m2 _ hk
          simp only [Sum.inr.injEq] at hrt
          obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
          subst hres
          subst ht
          refine ⟨k1, k1', ?_, hle1, hne1, hffi1⟩
          intro ffi
          have hsc : shapeEqHOL shape (shapeOfHOLExact value) = true := by
            rw [holShapeEqComm]
            exact hs
          rw [PanSemStateFiniteExact.evaluateHOLFiniteState_dec_total]
          simp only [evalExtClassical, hE, hsc, ite_true]
          rw [setVarExt, hEq1 ffi]
          rfl

/-- A `Tau` step whose continuation passes the sub-program's answer straight
    through: the sub-program's own `Tau` iteration fixes the evaluator's answer
    at the same clock.  Used by the `If` arms and by the second stage of `Seq`. -/
private theorem holFunpowRetIdStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (sub : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) sub s)
        (fun a : PanItreePayload width =>
          ret ((.inr (match a with
            | .inl _ => (some .error, s)
            | .inr answer => answer)) : PanItreePayload width))) =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    ∃ k1 k1' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k1 ffi) sub =
          (res, extHOL t k1' ffi)) ∧
      k1' ≤ k1 ∧ res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) := by
  classical
  have h2 := holTauInj h
  obtain ⟨r, n', m2, hA, hk, hsum⟩ :=
    holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
  obtain ⟨y, hy⟩ := holMrecFunpowRetINR sub s n' r hA
  rw [hy] at hA hk
  obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ := ih n' (by omega) sub s y.1 y.2 hA
  obtain ⟨result, state'⟩ := y
  dsimp only at hk
  have hrt := holRetEqTauIter _ m2 _ hk
  simp only [Sum.inr.injEq] at hrt
  obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
  subst hres
  subst ht
  exact ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩

/-- The `If` arm of `mrec_FUNPOW_Ret_evaluate`: the chosen branch's `Tau`
    iteration determines the evaluator's answer at the same clock. -/
private theorem holFunpowRetIteStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (guard : ExpHOL width) (thenBranch elseBranch : ProgHOL width)
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.ite guard thenBranch elseBranch) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ (ProgHOL.ite guard thenBranch elseBranch) s res t := by
  classical
  rw [holMrecIf guard thenBranch elseBranch] at h
  cases hE : evalBStateHOLFinite s guard with
  | none =>
      simp only [hE] at h
      exact absurd h (holRetNeTauIter _ _ _)
  | some v =>
      simp only [hE] at h
      cases v with
      | val wv =>
          cases wv with
          | word bits =>
              dsimp only at h
              by_cases hz : bits = 0
              · rw [ite_eq_right (by simp [hz])] at h
                obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
                  holFunpowRetIdStep m ih elseBranch s res t h
                refine ⟨k1, k1', ?_, hle1, hne1, hffi1⟩
                intro ffi
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_ite,
                  evalExtClassical, hE]
                rw [ite_eq_left hz]
                exact hEq1 ffi
              · rw [ite_eq_left hz] at h
                obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
                  holFunpowRetIdStep m ih thenBranch s res t h
                refine ⟨k1, k1', ?_, hle1, hne1, hffi1⟩
                intro ffi
                simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_ite,
                  evalExtClassical, hE]
                rw [ite_eq_right hz]
                exact hEq1 ffi
      | rStruct fields =>
          dsimp only at h
          exact absurd h (holRetNeTauIter _ _ _)
      | nStruct nm fields =>
          dsimp only at h
          exact absurd h (holRetNeTauIter _ _ _)

/-- The `Seq` arm of `mrec_FUNPOW_Ret_evaluate`: the first stage's `Tau`
    iteration, the `fix_clock` clamp and the second stage's iteration compose;
    whichever stage starts later is shifted up so the two clocks meet. -/
private theorem holFunpowRetSeqStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (first second : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.seq first second) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ (ProgHOL.seq first second) s res t := by
  classical
  rw [holMrecSeq first second] at h
  have h2 := holTauInj h
  obtain ⟨r, n', m2, hA, hk, hsum⟩ :=
    holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
  obtain ⟨y, hy⟩ := holMrecFunpowRetINR first s n' r hA
  rw [hy] at hA hk
  obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ := ih n' (by omega) first s y.1 y.2 hA
  obtain ⟨result, state'⟩ := y
  dsimp only at hk
  cases result with
  | none =>
      dsimp only at hk
      cases m2 with
      | zero =>
          rw [Function.iterate_zero_apply] at hk
          exact absurd hk (holTauNeRet _ _)
      | succ j =>
          rw [Function.iterate_succ_apply'] at hk
          have h3 := holTauInj hk
          obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
            holBindFunpowRet _ _ j ((.inr (res, t)) : PanItreePayload width) h3
          obtain ⟨y2, hy2⟩ := holMrecFunpowRetINR second state' n2 r2 hB
          rw [hy2] at hB hk2
          obtain ⟨k2, k2', hEq2, hle2, hne2, hffi2⟩ :=
            ih n2 (by omega) second state' y2.1 y2.2 hB
          obtain ⟨res2, st2⟩ := y2
          dsimp only at hk2
          have hrt := holRetEqTauIter _ m3 _ hk2
          simp only [Sum.inr.injEq] at hrt
          obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
          subst hres
          subst ht
          by_cases hcase : k1' ≤ k2
          · obtain ⟨c, rfl⟩ : ∃ c, k2 = k1' + c := ⟨k2 - k1', by omega⟩
            refine ⟨k1 + c, k2', ?_, by omega, hne2, hffi2⟩
            intro ffi
            have h1 := holEvalAddClock first s none state' k1 k1' c (by simp) hEq1 ffi
            rw [PanSemStateFiniteExact.evaluateHOLFiniteState_seq, h1]
            dsimp only
            have hfix : PanSemStateFiniteExact.fixClockHOLFinite
                (β := Option (PanSemResultExact width)) (extHOL s (k1 + c) ffi)
                (none, extHOL state' (k1' + c) ffi) =
                (none, extHOL state' (k1' + c) ffi) := by
              apply holFixClockOfLe
              show k1' + c ≤ k1 + c
              omega
            rw [hfix]
            dsimp only
            exact hEq2 ffi
          · have hk2le : k2 ≤ k1' := by omega
            refine ⟨k1, k2' + (k1' - k2), ?_, by omega, hne2, hffi2⟩
            intro ffi
            rw [PanSemStateFiniteExact.evaluateHOLFiniteState_seq, hEq1 ffi]
            dsimp only
            have hfix : PanSemStateFiniteExact.fixClockHOLFinite
                (β := Option (PanSemResultExact width)) (extHOL s k1 ffi)
                (none, extHOL state' k1' ffi) = (none, extHOL state' k1' ffi) :=
              holFixClockOfLe _ _ _ hle1
            rw [hfix]
            dsimp only
            have h2' := holEvalAddClock second state' res t k2 k2' (k1' - k2) hne2 hEq2 ffi
            rw [show k2 + (k1' - k2) = k1' by omega] at h2'
            exact h2'
  | some result' =>
      dsimp only at hk
      cases m2 with
      | zero =>
          rw [Function.iterate_zero_apply] at hk
          have hrt := holRetInj hk
          simp only [Sum.inr.injEq] at hrt
          obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
          subst hres
          refine ⟨k1, k1', ?_, hle1, hne1, hffi1⟩
          intro ffi
          rw [ht, PanSemStateFiniteExact.evaluateHOLFiniteState_seq, hEq1 ffi]
          dsimp only
          have hfix : PanSemStateFiniteExact.fixClockHOLFinite
              (β := Option (PanSemResultExact width)) (extHOL s k1 ffi)
              (some result', extHOL state' k1' ffi) =
              (some result', extHOL state' k1' ffi) := holFixClockOfLe _ _ _ hle1
          rw [hfix]
      | succ j =>
          rw [Function.iterate_succ_apply'] at hk
          exact absurd hk.symm (holTauNeRet _ _)

/-- The evaluator prologue of a `While` step at the nonzero clock `k + 1`: the
    guard word is nonzero, the loop state's clock is nonzero, and the body runs
    from the `dec_clock` of the loop state, which is `k`. -/
private theorem holWhileEvalPrologue {width : Nat} {σ : Type} [NeZero width]
    (guard : ExpHOL width) (body : ProgHOL width) (s : PanBStateFiniteExact width)
    (bits : BitVec width) (k : Nat) (ffi : HolFfiState σ)
    (hE : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) guard =
      some (.val (.word bits) : ValueHOL width))
    (hz : bits ≠ 0) :
    PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s (k + 1) ffi)
        (ProgHOL.while guard body) =
      (let entry := extHOL s k ffi
       let bodyOutput := PanSemStateFiniteExact.evaluateHOLFiniteState entry body
       let fixed := PanSemStateFiniteExact.fixClockHOLFinite entry bodyOutput
       match bodyOutput.1 with
       | none => PanSemStateFiniteExact.evaluateHOLFiniteState fixed.2
           (ProgHOL.while guard body)
       | some .continue => PanSemStateFiniteExact.evaluateHOLFiniteState fixed.2
           (ProgHOL.while guard body)
       | some .break => (none, fixed.2)
       | some result => (some result, fixed.2)) := by
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_while_total,
    evalHOLFiniteExtClassical, hE]
  dsimp only
  rw [ite_eq_left hz]
  rw [ite_eq_right (by simp [extHOL])]
  rw [decClockExt, Nat.add_sub_cancel]
  rfl

/-- The `While` arm of `mrec_FUNPOW_Ret_evaluate`: the guard decides between the
    immediate `Ret` answer and a body step whose answer either leaves the loop or
    recurses at a smaller `Tau` count.  The loop's evaluator needs a nonzero
    clock, so the outer clock is the body's start clock plus one. -/
private theorem holFunpowRetWhileStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (guard : ExpHOL width) (body : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.while guard body) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ (ProgHOL.while guard body) s res t := by
  classical
  rw [holMrecWhile guard body] at h
  cases hE : evalBStateHOLFinite s guard with
  | none =>
      simp only [hE] at h
      exact absurd h (holRetNeTauIter _ _ _)
  | some v =>
      simp only [hE] at h
      cases v with
      | val wv =>
          cases wv with
          | word bits =>
              dsimp only at h
              by_cases hz : bits = 0
              · rw [ite_eq_left hz] at h
                exact absurd h (holRetNeTauIter _ _ _)
              · rw [ite_eq_right hz] at h
                have h2 := holTauInj h
                obtain ⟨r, n', m2, hA, hk, hsum⟩ :=
                  holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
                obtain ⟨y, hy⟩ := holMrecFunpowRetINR body s n' r hA
                rw [hy] at hA hk
                obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
                  ih n' (by omega) body s y.1 y.2 hA
                obtain ⟨result, state'⟩ := y
                dsimp only at hk
                cases result with
                | none =>
                    dsimp only at hk
                    cases m2 with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hk
                        exact absurd hk (holTauNeRet _ _)
                    | succ j =>
                        rw [Function.iterate_succ_apply'] at hk
                        have h3 := holTauInj hk
                        obtain ⟨k2, k2', hEq2, hle2, hne2, hffi2⟩ :=
                          ih j (by omega) (ProgHOL.while guard body) state' res t h3
                        by_cases hcase : k1' ≤ k2
                        · obtain ⟨c, rfl⟩ : ∃ c, k2 = k1' + c := ⟨k2 - k1', by omega⟩
                          refine ⟨k1 + c + 1, k2', ?_, by omega, hne2, hffi2⟩
                          intro ffi
                          have hb := holEvalAddClock body s none state' k1 k1' c (by simp) hEq1 ffi
                          rw [holWhileEvalPrologue guard body s bits (k1 + c) ffi hE hz]
                          dsimp only
                          rw [hb]
                          dsimp only
                          have hfix := holFixClockOfLe
                            (β := Option (PanSemResultExact width))
                            (extHOL s (k1 + c) ffi) none
                            (extHOL state' (k1' + c) ffi) (by
                              show k1' + c ≤ k1 + c
                              omega)
                          rw [hfix]
                          dsimp only
                          exact hEq2 ffi
                        · have hk2le : k2 ≤ k1' := by omega
                          refine ⟨k1 + 1, k2' + (k1' - k2), ?_, by omega, hne2, hffi2⟩
                          intro ffi
                          rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                          dsimp only
                          rw [hEq1 ffi]
                          dsimp only
                          have hfix := holFixClockOfLe
                            (β := Option (PanSemResultExact width))
                            (extHOL s k1 ffi) none
                            (extHOL state' k1' ffi) hle1
                          rw [hfix]
                          dsimp only
                          have h2' := holEvalAddClock (ProgHOL.while guard body) state' res t
                            k2 k2' (k1' - k2) hne2 hEq2 ffi
                          rw [show k2 + (k1' - k2) = k1' by omega] at h2'
                          exact h2'
                | some r' =>
                    cases r' with
                    | «break» =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((none, state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        refine ⟨k1 + 1, k1', ?_, by omega, by simp, by simp⟩
                        intro ffi
                        rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                        dsimp only
                        rw [hEq1 ffi]
                        dsimp only
                        have hfix := holFixClockOfLe
                          (β := Option (PanSemResultExact width))
                          (extHOL s k1 ffi) (some PanSemResultExact.break)
                          (extHOL state' k1' ffi) hle1
                        rw [hfix]
                    | «continue» =>
                        cases m2 with
                        | zero =>
                            rw [Function.iterate_zero_apply] at hk
                            exact absurd hk (holTauNeRet _ _)
                        | succ j =>
                            rw [Function.iterate_succ_apply'] at hk
                            have h3 := holTauInj hk
                            obtain ⟨k2, k2', hEq2, hle2, hne2, hffi2⟩ :=
                              ih j (by omega) (ProgHOL.while guard body) state' res t h3
                            by_cases hcase : k1' ≤ k2
                            · obtain ⟨c, rfl⟩ : ∃ c, k2 = k1' + c := ⟨k2 - k1', by omega⟩
                              refine ⟨k1 + c + 1, k2', ?_, by omega, hne2, hffi2⟩
                              intro ffi
                              have hb := holEvalAddClock body s
                                (some PanSemResultExact.continue) state'
                                k1 k1' c (by simp) hEq1 ffi
                              rw [holWhileEvalPrologue guard body s bits (k1 + c) ffi hE hz]
                              dsimp only
                              rw [hb]
                              dsimp only
                              have hfix := holFixClockOfLe
                                (β := Option (PanSemResultExact width))
                                (extHOL s (k1 + c) ffi)
                                (some PanSemResultExact.continue)
                                (extHOL state' (k1' + c) ffi) (by
                                  show k1' + c ≤ k1 + c
                                  omega)
                              rw [hfix]
                              dsimp only
                              exact hEq2 ffi
                            · have hk2le : k2 ≤ k1' := by omega
                              refine ⟨k1 + 1, k2' + (k1' - k2), ?_, by omega, hne2, hffi2⟩
                              intro ffi
                              rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                              dsimp only
                              rw [hEq1 ffi]
                              dsimp only
                              have hfix := holFixClockOfLe
                                (β := Option (PanSemResultExact width))
                                (extHOL s k1 ffi)
                                (some PanSemResultExact.continue)
                                (extHOL state' k1' ffi) hle1
                              rw [hfix]
                              dsimp only
                              have h2' := holEvalAddClock (ProgHOL.while guard body) state' res t
                                k2 k2' (k1' - k2) hne2 hEq2 ffi
                              rw [show k2 + (k1' - k2) = k1' by omega] at h2'
                              exact h2'
                    | error =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((some PanSemResultExact.error, state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        refine ⟨k1 + 1, k1', ?_, by omega, by simp, by simp⟩
                        intro ffi
                        rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                        dsimp only
                        rw [hEq1 ffi]
                        dsimp only
                        have hfix := holFixClockOfLe
                          (β := Option (PanSemResultExact width))
                          (extHOL s k1 ffi) (some PanSemResultExact.error)
                          (extHOL state' k1' ffi) hle1
                        rw [hfix]
                    | timeOut =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((some PanSemResultExact.timeOut, state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        exact absurd rfl hne1
                    | returned v =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((some (PanSemResultExact.returned v), state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        refine ⟨k1 + 1, k1', ?_, by omega, by simp, by simp⟩
                        intro ffi
                        rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                        dsimp only
                        rw [hEq1 ffi]
                        dsimp only
                        have hfix := holFixClockOfLe
                          (β := Option (PanSemResultExact width))
                          (extHOL s k1 ffi) (some (PanSemResultExact.returned v))
                          (extHOL state' k1' ffi) hle1
                        rw [hfix]
                    | exception i v =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((some (PanSemResultExact.exception i v), state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        refine ⟨k1 + 1, k1', ?_, by omega, by simp, by simp⟩
                        intro ffi
                        rw [holWhileEvalPrologue guard body s bits k1 ffi hE hz]
                        dsimp only
                        rw [hEq1 ffi]
                        dsimp only
                        have hfix := holFixClockOfLe
                          (β := Option (PanSemResultExact width))
                          (extHOL s k1 ffi) (some (PanSemResultExact.exception i v))
                          (extHOL state' k1' ffi) hle1
                        rw [hfix]
                    | finalFfi fe =>
                        dsimp only at hk
                        have hrt := holRetEqTauIter
                          (Sum.inr ((some (PanSemResultExact.finalFfi fe), state') :
                            Option (PanSemResultExact width) × PanBStateFiniteExact width))
                          m2 (Sum.inr (res, t) : PanItreePayload width) hk
                        simp only [Sum.inr.injEq] at hrt
                        obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
                        subst hres
                        subst ht
                        exact absurd rfl (hffi1 fe)
      | rStruct fields =>
          dsimp only at h
          exact absurd h (holRetNeTauIter _ _ _)
      | nStruct nm fields =>
          dsimp only at h
          exact absurd h (holRetNeTauIter _ _ _)

/-- Pins a non-recursive program's bare `Ret` answer: the known answer's result
    and state determine the hypothesis's result and state. -/
private theorem holFunpowRetTrivPin {width : Nat} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width))
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, s)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t))) :
    res = res0 ∧ t = s := by
  have hinj := holRetInj (hM.symm.trans h)
  simp only [Sum.inr.injEq] at hinj
  obtain ⟨h1, h2⟩ := Prod.mk.inj hinj
  exact ⟨h1.symm, h2.symm⟩

/-- A non-recursive program whose `mrec` answer is a bare `Ret` pins the
    evaluator answer once the evaluator is known to agree at the chosen
    clocks. -/
private theorem holFunpowRetTrivStep {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (k k' : Nat)
    (hE : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
        (res, extHOL s k' ffi))
    (hle : k' ≤ k)
    (hne : res ≠ some .timeOut)
    (hffi : ∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) :
    MrecRetEvaluateResult σ p s res s :=
  ⟨k, k', hE, hle, hne, hffi⟩

/-- The `Ret` case of a non-recursive program: the hypothesis's answer is the
    known one, so the conclusion follows from the evaluator agreement. -/
private theorem holFunpowRetTrivZero {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width))
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (k k' : Nat)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, s)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t)))
    (hE : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
        (res0, extHOL s k' ffi))
    (hle : k' ≤ k)
    (hne : res0 ≠ some .timeOut)
    (hffi : ∀ fe : HolFinalEvent, res0 ≠ some (.finalFfi fe)) :
    MrecRetEvaluateResult σ p s res t := by
  obtain ⟨hres, ht⟩ := holFunpowRetTrivPin p s res0 res t hM h
  rw [hres, ht]
  exact holFunpowRetTrivStep p s res0 k k' hE hle hne hffi

/-- The `Tau` case of a non-recursive program: a bare `Ret` answer contradicts
    a `Tau` iteration. -/
private theorem holFunpowRetTrivTau {width : Nat} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width))
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (j : Nat)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, s)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
      tau ((tau^[j]) (ret (.inr (res, t))))) : False := by
  rw [hM] at h
  exact (holRetNeTauIter (.inr (res0, s) : PanItreePayload width) j (.inr (res, t))) h

/-- General pin for an arm whose answer state is an arbitrary `t0` rather than
    the input state. -/
private theorem holFunpowRetGenPin {width : Nat} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width)) (t0 : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, t0)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t))) :
    res = res0 ∧ t = t0 := by
  have hinj := holRetInj (hM.symm.trans h)
  simp only [Sum.inr.injEq] at hinj
  obtain ⟨h1, h2⟩ := Prod.mk.inj hinj
  exact ⟨h1.symm, h2.symm⟩

/-- General step: the evaluator agreement at the chosen clocks gives the
    conclusion for an arbitrary answer state. -/
private theorem holFunpowRetGenStep {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width) (k k' : Nat)
    (hE : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
        (res, extHOL t k' ffi))
    (hle : k' ≤ k)
    (hne : res ≠ some .timeOut)
    (hffi : ∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) :
    MrecRetEvaluateResult σ p s res t :=
  ⟨k, k', hE, hle, hne, hffi⟩

/-- General `Ret` case: the hypothesis's answer is the known one. -/
private theorem holFunpowRetGenZero {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width)) (t0 : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (k k' : Nat)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, t0)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res, t)))
    (hE : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
        (res0, extHOL t0 k' ffi))
    (hle : k' ≤ k)
    (hne : res0 ≠ some .timeOut)
    (hffi : ∀ fe : HolFinalEvent, res0 ≠ some (.finalFfi fe)) :
    MrecRetEvaluateResult σ p s res t := by
  obtain ⟨hres, ht⟩ := holFunpowRetGenPin p s res0 t0 res t hM h
  rw [hres, ht]
  exact holFunpowRetGenStep p s res0 t0 k k' hE hle hne hffi

/-- General `Tau` case: a bare `Ret` answer contradicts a `Tau` iteration. -/
private theorem holFunpowRetGenTau {width : Nat} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width)) (t0 : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (j : Nat)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s = ret (.inr (res0, t0)))
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
      tau ((tau^[j]) (ret (.inr (res, t))))) : False := by
  rw [hM] at h
  exact (holRetNeTauIter (.inr (res0, t0) : PanItreePayload width) j (.inr (res, t))) h

/-- A `Vis` answer is never a bare `Ret`. -/
private theorem holVisNeRet {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (b : ρ) :
    (vis e g : HolItree α ε ρ) ≠ ret b := (itree_distinct.2.1 b e g).symm

/-- An arm whose only `Ret` answer is `(some .error, s)`: at count zero the
    answer is read off the `Ret`, and a `Tau` iteration of a `Ret` is
    impossible.  `h` is the arm's equation after its clause has been unfolded
    and the case hypotheses have been substituted. -/
private theorem holFunpowRetErrStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (hE : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi) p =
        (some .error, extHOL s 0 ffi))
    (h : (ret (.inr (some .error, s)) :
        HolItree (PanItreePayload width) HolEv (PanItreePayload width)) =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ p s res t := by
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      have hp := holRetInj h
      simp only [Sum.inr.injEq] at hp
      obtain ⟨hres, ht⟩ := Prod.mk.inj hp
      rw [← hres, ← ht]
      exact holFunpowRetGenStep p s (some .error) s 0 0 hE (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (holRetNeTauIter _ _ _)

/-- The `Skip` arm of `mrec_FUNPOW_Ret_evaluate`: the answer is a bare `Ret`, so
    the evaluator agrees at clock zero. -/
private theorem holFunpowRetSkipStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.skip s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ ProgHOL.skip s res t := by
  classical
  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.skip s =
      ret (.inr (none, s)) := by
    rw [hProgMrec]
    rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.skip, s) =
      ret (.inr (none, s)) from rfl]
    rw [holMrec_simps_ret]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holFunpowRetTrivZero ProgHOL.skip s none res t 0 0 hM h (by
        intro ffi
        rw [evaluateHOLFiniteState_eq_evaluate_def]) (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact False.elim (holFunpowRetTrivTau ProgHOL.skip s none res t j hM h)

/-- The `Break` arm of `mrec_FUNPOW_Ret_evaluate`: the answer is a bare `Ret`
    carrying `Break`, so the evaluator agrees at clock zero. -/
private theorem holFunpowRetBreakStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.break s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ ProgHOL.break s res t := by
  classical
  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.break s =
      ret (.inr (some .break, s)) := by
    rw [hProgMrec]
    rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.break, s) =
      ret (.inr (some .break, s)) from rfl]
    rw [holMrec_simps_ret]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holFunpowRetTrivZero ProgHOL.break s (some .break) res t 0 0 hM h (by
        intro ffi
        rw [evaluateHOLFiniteState_eq_evaluate_def]) (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact False.elim (holFunpowRetTrivTau ProgHOL.break s (some .break) res t j hM h)

/-- The `Continue` arm of `mrec_FUNPOW_Ret_evaluate`: the answer is a bare `Ret`
    carrying `Continue`, so the evaluator agrees at clock zero. -/
private theorem holFunpowRetContinueStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.continue s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ ProgHOL.continue s res t := by
  classical
  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.continue s =
      ret (.inr (some .continue, s)) := by
    rw [hProgMrec]
    rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.continue, s) =
      ret (.inr (some .continue, s)) from rfl]
    rw [holMrec_simps_ret]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holFunpowRetTrivZero ProgHOL.continue s (some .continue) res t 0 0 hM h
        (by
          intro ffi
          rw [evaluateHOLFiniteState_eq_evaluate_def]) (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact False.elim
        (holFunpowRetTrivTau ProgHOL.continue s (some .continue) res t j hM h)

/-- The `Annot` arm of `mrec_FUNPOW_Ret_evaluate`: the answer is a bare `Ret`
    and the annotation leaves the state alone. -/
private theorem holFunpowRetAnnotStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (tag text : MlS) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.annot tag text) s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.annot tag text) s res t := by
  classical
  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.annot tag text) s =
      ret (.inr (none, s)) := by
    rw [hProgMrec]
    rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.annot tag text, s) =
      ret (.inr (none, s)) from rfl]
    rw [holMrec_simps_ret]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holFunpowRetTrivZero (ProgHOL.annot tag text) s none res t 0 0 hM h (by
        intro ffi
        rw [evaluateHOLFiniteState_eq_evaluate_def]) (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact False.elim
        (holFunpowRetTrivTau (ProgHOL.annot tag text) s none res t j hM h)

/-- The `Tick` arm of `mrec_FUNPOW_Ret_evaluate`: the answer is a bare `Ret`
    while the evaluator spends one clock unit, so the outer clock is one. -/
private theorem holFunpowRetTickStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.tick s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ ProgHOL.tick s res t := by
  classical
  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) ProgHOL.tick s =
      ret (.inr (none, s)) := by
    rw [hProgMrec]
    rw [show hProg (β := HolFfiOutcome ⊕ List (BitVec 8)) (ProgHOL.tick, s) =
      ret (.inr (none, s)) from rfl]
    rw [holMrec_simps_ret]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact holFunpowRetTrivZero ProgHOL.tick s none res t 1 0 hM h (by
        intro ffi
        rw [evaluateHOLFiniteState_eq_evaluate_def]
        dsimp only
        rw [ite_eq_right (by simp [extHOL])]
        rw [decClockExt]) (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact False.elim (holFunpowRetTrivTau ProgHOL.tick s none res t j hM h)

/-- The `Assign` arm of `mrec_FUNPOW_Ret_evaluate`: the value is evaluated, and
    a valid assignment updates the local; the evaluator agrees at clock zero. -/
private theorem holFunpowRetAssignStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (kind : VarKind) (name : MlS) (value : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.assign kind name value) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.assign kind name value) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hV : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) value with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.assign kind name value) s = ret (.inr (some .error, s)) := by
            rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
          exact holFunpowRetGenZero (ProgHOL.assign kind name value) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [evalHOLFiniteExtClassical]
              rw [hV])
            (by omega) (by simp) (by simp)
      | some value' =>
          cases hK : isValidValueBState s kind name value' with
          | true =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.assign kind name value) s =
                  ret (.inr (none, setKvarBState kind name value' s)) := by
                rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
                dsimp only
                rw [hK]
                rfl
              exact holFunpowRetGenZero (ProgHOL.assign kind name value) s none
                (setKvarBState kind name value' s) res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [hV]
                  dsimp only
                  rw [isValidValueExt]
                  rw [hK]
                  rw [ite_eq_left rfl]
                  rw [setKvarExt])
                (by omega) (by simp) (by simp)
          | false =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.assign kind name value) s = ret (.inr (some .error, s)) := by
                rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
                dsimp only
                rw [hK]
                rfl
              exact holFunpowRetGenZero (ProgHOL.assign kind name value) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [hV]
                  dsimp only
                  rw [isValidValueExt]
                  rw [hK]
                  rfl)
                (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hV : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) value with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.assign kind name value) s = ret (.inr (some .error, s)) := by
            rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
          exact False.elim (holFunpowRetGenTau (ProgHOL.assign kind name value) s
            (some .error) s res t j hM h)
      | some value' =>
          cases hK : isValidValueBState s kind name value' with
          | true =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.assign kind name value) s =
                  ret (.inr (none, setKvarBState kind name value' s)) := by
                rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
                dsimp only
                rw [hK]
                rfl
              exact False.elim (holFunpowRetGenTau (ProgHOL.assign kind name value) s
                none (setKvarBState kind name value' s) res t j hM h)
          | false =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.assign kind name value) s = ret (.inr (some .error, s)) := by
                rw [holMrecAssign, evalBStateHOLFinite_classical, hV]
                dsimp only
                rw [hK]
                rfl
              exact False.elim (holFunpowRetGenTau (ProgHOL.assign kind name value) s
                (some .error) s res t j hM h)

/-- The `Return` arm of `mrec_FUNPOW_Ret_evaluate`: the value is evaluated and,
    when it is small enough, the program finishes with `Return value`. -/
private theorem holFunpowRetReturnStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (expression : ExpHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.return expression) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.return expression) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hV : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) expression with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.return expression) s = ret (.inr (some .error, s)) := by
            rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
          exact holFunpowRetGenZero (ProgHOL.return expression) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [evalHOLFiniteExtClassical]
              rw [hV])
            (by omega) (by simp) (by simp)
      | some value =>
          by_cases hS : sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
          · have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                (ProgHOL.return expression) s =
                ret (.inr (some (.returned value), emptyLocalsBState s)) := by
              rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
              dsimp only
              rw [ite_eq_left hS]
            exact holFunpowRetGenZero (ProgHOL.return expression) s
              (some (.returned value)) (emptyLocalsBState s) res t 0 0 hM h (by
                intro ffi
                rw [evaluateHOLFiniteState_eq_evaluate_def]
                dsimp only
                rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                rw [evalHOLFiniteExtClassical]
                rw [hV]
                dsimp only
                rw [structsExt]
                rw [ite_eq_left hS]
                rw [emptyLocalsExt])
              (by omega) (by simp) (by simp)
          · have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                (ProgHOL.return expression) s = ret (.inr (some .error, s)) := by
              rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
              dsimp only
              rw [ite_eq_right hS]
            exact holFunpowRetGenZero (ProgHOL.return expression) s (some .error) s
              res t 0 0 hM h (by
                intro ffi
                rw [evaluateHOLFiniteState_eq_evaluate_def]
                dsimp only
                rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                rw [evalHOLFiniteExtClassical]
                rw [hV]
                dsimp only
                rw [structsExt]
                rw [ite_eq_right hS])
              (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hV : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) expression with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.return expression) s = ret (.inr (some .error, s)) := by
            rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
          exact False.elim (holFunpowRetGenTau (ProgHOL.return expression) s
            (some .error) s res t j hM h)
      | some value =>
          by_cases hS : sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
          · have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                (ProgHOL.return expression) s =
                ret (.inr (some (.returned value), emptyLocalsBState s)) := by
              rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
              dsimp only
              rw [ite_eq_left hS]
            exact False.elim (holFunpowRetGenTau (ProgHOL.return expression) s
              (some (.returned value)) (emptyLocalsBState s) res t j hM h)
          · have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                (ProgHOL.return expression) s = ret (.inr (some .error, s)) := by
              rw [holMrecReturn, evalBStateHOLFinite_classical, hV]
              dsimp only
              rw [ite_eq_right hS]
            exact False.elim (holFunpowRetGenTau (ProgHOL.return expression) s
              (some .error) s res t j hM h)

/-- The `Raise` shape test in HOL's `Prop` form is the `Bool` form used by the
    `mrec` clause. -/
theorem raiseConditionIff {width : Nat} [NeZero width]
    (value : ValueHOL width) (shape : ShapeHOL) (structs : StructContextExact) :
    (shapeEqHOL (shapeOfHOLExact value) shape = true ∧
        sizeOfShapeWithContextHOL structs (shapeOfHOLExact value) ≤ 32) ↔
      (shapeOfHOLExact value = shape ∧
        sizeOfShapeWithContextHOL structs (shapeOfHOLExact value) ≤ 32) := by
  exact and_congr (shapeEqHOL_eq_true _ _) Iff.rfl

/-- The `Raise` arm of `mrec_FUNPOW_Ret_evaluate`: the exception shape is looked
    up, the value evaluated and, when the shapes match and the value is small
    enough, the program finishes with `Exception`. -/
private theorem holFunpowRetRaiseStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (exceptionId : MlS) (expression : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.raise exceptionId expression) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.raise exceptionId expression) s res t := by
  classical
  have hE0 : ∀ ffi : HolFfiState σ,
      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
          (ProgHOL.raise exceptionId expression) =
        (match (s.eshapes.lookup exceptionId,
            @evalBStateHOLFinite width ‹NeZero width› s
              (fun a => Classical.propDecidable (s.memaddrs a)) expression) with
        | (some shape, some value) =>
            if shapeOfHOLExact value = shape ∧
                sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32 then
              (some (.exception exceptionId value), extHOL (emptyLocalsBState s) 0 ffi)
            else (some .error, extHOL s 0 ffi)
        | _ => (some .error, extHOL s 0 ffi)) := by
    intro ffi
    rw [evaluateHOLFiniteState_eq_evaluate_def]
    dsimp only
    rw [eshapesExt]
    rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
    rw [evalHOLFiniteExtClassical]
    rw [structsExt]
    cases hl : s.eshapes.lookup exceptionId with
    | none =>
        dsimp only
    | some shape =>
        cases hv : @evalBStateHOLFinite width ‹NeZero width› s
            (fun a => Classical.propDecidable (s.memaddrs a)) expression with
        | none =>
            dsimp only
        | some value =>
            dsimp only
            by_cases hp : shapeOfHOLExact value = shape ∧
                sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
            · simp only [ite_eq_left hp, emptyLocalsExt]
            · simp only [ite_eq_right hp]
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hL : s.eshapes.lookup exceptionId with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
            rw [holMrecRaise, evalBStateHOLFinite_classical, hL]
          exact holFunpowRetGenZero (ProgHOL.raise exceptionId expression) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [hE0 ffi]
              simp only [hL])
            (by omega) (by simp) (by simp)
      | some shape =>
          cases hV : @evalBStateHOLFinite width ‹NeZero width› s
              (fun a => Classical.propDecidable (s.memaddrs a)) expression with
          | none =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
                rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
              exact holFunpowRetGenZero (ProgHOL.raise exceptionId expression) s
                (some .error) s res t 0 0 hM h (by
                  intro ffi
                  rw [hE0 ffi]
                  simp only [hL, hV])
                (by omega) (by simp) (by simp)
          | some value =>
              by_cases hP : shapeOfHOLExact value = shape ∧
                  sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
              · have hC := (raiseConditionIff value shape s.structs).mpr hP
                have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (ProgHOL.raise exceptionId expression) s =
                    ret (.inr (some (.exception exceptionId value), emptyLocalsBState s)) := by
                  rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
                  dsimp only
                  split_ifs
                  rfl
                exact holFunpowRetGenZero (ProgHOL.raise exceptionId expression) s
                  (some (.exception exceptionId value)) (emptyLocalsBState s) res t 0 0
                  hM h (by
                    intro ffi
                    rw [hE0 ffi]
                    simp only [hL, hV, ite_eq_left hP])
                  (by omega) (by simp) (by simp)
              · have hC : ¬ (shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                    sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32) :=
                  fun hb => hP ((raiseConditionIff value shape s.structs).mp hb)
                have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
                  rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
                  dsimp only
                  split_ifs
                  rfl
                exact holFunpowRetGenZero (ProgHOL.raise exceptionId expression) s
                  (some .error) s res t 0 0 hM h (by
                    intro ffi
                    rw [hE0 ffi]
                    simp only [hL, hV, ite_eq_right hP])
                  (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hL : s.eshapes.lookup exceptionId with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
            rw [holMrecRaise, evalBStateHOLFinite_classical, hL]
          exact False.elim (holFunpowRetGenTau (ProgHOL.raise exceptionId expression) s
            (some .error) s res t j hM h)
      | some shape =>
          cases hV : @evalBStateHOLFinite width ‹NeZero width› s
              (fun a => Classical.propDecidable (s.memaddrs a)) expression with
          | none =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
                rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
              exact False.elim (holFunpowRetGenTau (ProgHOL.raise exceptionId expression) s
                (some .error) s res t j hM h)
          | some value =>
              by_cases hP : shapeOfHOLExact value = shape ∧
                  sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
              · have hC := (raiseConditionIff value shape s.structs).mpr hP
                have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (ProgHOL.raise exceptionId expression) s =
                    ret (.inr (some (.exception exceptionId value), emptyLocalsBState s)) := by
                  rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
                  dsimp only
                  split_ifs
                  rfl
                exact False.elim (holFunpowRetGenTau (ProgHOL.raise exceptionId expression) s
                  (some (.exception exceptionId value)) (emptyLocalsBState s) res t j hM h)
              · have hC : ¬ (shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                    sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32) :=
                  fun hb => hP ((raiseConditionIff value shape s.structs).mp hb)
                have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (ProgHOL.raise exceptionId expression) s = ret (.inr (some .error, s)) := by
                  rw [holMrecRaise, evalBStateHOLFinite_classical, hL, hV]
                  dsimp only
                  split_ifs
                  rfl
                exact False.elim (holFunpowRetGenTau (ProgHOL.raise exceptionId expression) s
                  (some .error) s res t j hM h)

/-- The `Store` arm of `mrec_FUNPOW_Ret_evaluate`: both operands are evaluated,
    a word destination with a source value writes the flattened source into
    memory, and every other combination answers `Error`. -/
private theorem holFunpowRetStoreStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (destination source : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.store destination source) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.store destination source) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStore, evalBStateHOLFinite_classical, hd]
          exact holFunpowRetGenZero (ProgHOL.store destination source) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [evalHOLFiniteExtClassical]
              rw [evalHOLFiniteExtClassical]
              rw [hd])
            (by omega) (by simp) (by simp)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                        rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                      exact holFunpowRetGenZero (ProgHOL.store destination source) s
                        (some .error) s res t 0 0 hM h (by
                          intro ffi
                          rw [evaluateHOLFiniteState_eq_evaluate_def]
                          dsimp only
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [evalHOLFiniteExtClassical]
                          rw [evalHOLFiniteExtClassical]
                          rw [hd]
                          rw [hs])
                        (by omega) (by simp) (by simp)
                  | some value =>
                      cases hm : @panMemStoresHOL width ‹NeZero width› address
                          (flattenHOL value) s.memaddrs
                          (fun a => Classical.propDecidable (s.memaddrs a)) s.memory with
                      | none =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                            dsimp only
                            rw [hm]
                          exact holFunpowRetGenZero (ProgHOL.store destination source) s
                            (some .error) s res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs]
                              simp only [memStoresExt]
                              rw [hm])
                            (by omega) (by simp) (by simp)
                      | some memory =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store destination source) s =
                              ret (.inr (none, { s with memory := memory })) := by
                            rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                            dsimp only
                            rw [hm]
                          exact holFunpowRetGenZero (ProgHOL.store destination source) s
                            none { s with memory := memory } res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs]
                              simp only [memStoresExt]
                              rw [hm]
                              simp only [memoryExt])
                            (by omega) (by simp) (by simp)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.store destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.store destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStore, evalBStateHOLFinite_classical, hd]
          exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source) s
            (some .error) s res t j hM h)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                        rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                      exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source)
                        s (some .error) s res t j hM h)
                  | some value =>
                      cases hm : @panMemStoresHOL width ‹NeZero width› address
                          (flattenHOL value) s.memaddrs
                          (fun a => Classical.propDecidable (s.memaddrs a)) s.memory with
                      | none =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                            dsimp only
                            rw [hm]
                          exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source)
                            s (some .error) s res t j hM h)
                      | some memory =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store destination source) s =
                              ret (.inr (none, { s with memory := memory })) := by
                            rw [holMrecStore, evalBStateHOLFinite_classical, hd, hs]
                            dsimp only
                            rw [hm]
                          exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source)
                            s none { s with memory := memory } res t j hM h)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source) s
                (some .error) s res t j hM h)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.store destination source) s
                (some .error) s res t j hM h)

/-- The `Store32` arm of `mrec_FUNPOW_Ret_evaluate`: as `Store`, but a single
    low-32-bit word store, and a non-word source answers `Error`. -/
private theorem holFunpowRetStore32Step {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (destination source : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.store32 destination source) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.store32 destination source) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
          exact holFunpowRetGenZero (ProgHOL.store32 destination source) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [evalHOLFiniteExtClassical]
              rw [evalHOLFiniteExtClassical]
              rw [hd])
            (by omega) (by simp) (by simp)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                        rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                      exact holFunpowRetGenZero (ProgHOL.store32 destination source) s
                        (some .error) s res t 0 0 hM h (by
                          intro ffi
                          rw [evaluateHOLFiniteState_eq_evaluate_def]
                          dsimp only
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [evalHOLFiniteExtClassical]
                          rw [evalHOLFiniteExtClassical]
                          rw [hd]
                          rw [hs])
                        (by omega) (by simp) (by simp)
                  | some value' =>
                      cases value' with
                      | val w =>
                          cases w with
                          | word value =>
                              cases hm : @panMemStore32HOL width ‹NeZero width› s.memory
                                  s.memaddrs
                                  (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 32 value.toNat) with
                              | none =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.store32 destination source) s =
                                      ret (.inr (some .error, s)) := by
                                    rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact holFunpowRetGenZero (ProgHOL.store32 destination source) s
                                    (some .error) s res t 0 0 hM h (by
                                      intro ffi
                                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                                      dsimp only
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [hd]
                                      rw [hs]
                                      simp only [memStore32Ext]
                                      rw [hm])
                                    (by omega) (by simp) (by simp)
                              | some memory =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.store32 destination source) s =
                                      ret (.inr (none, { s with memory := memory })) := by
                                    rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact holFunpowRetGenZero (ProgHOL.store32 destination source) s
                                    none { s with memory := memory } res t 0 0 hM h (by
                                      intro ffi
                                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                                      dsimp only
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [hd]
                                      rw [hs]
                                      simp only [memStore32Ext]
                                      rw [hm]
                                      simp only [memoryExt])
                                    (by omega) (by simp) (by simp)
                      | rStruct fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store32 destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                          exact holFunpowRetGenZero (ProgHOL.store32 destination source) s
                            (some .error) s res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs])
                            (by omega) (by simp) (by simp)
                      | nStruct name fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store32 destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                          exact holFunpowRetGenZero (ProgHOL.store32 destination source) s
                            (some .error) s res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs])
                            (by omega) (by simp) (by simp)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.store32 destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.store32 destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
          exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source) s
            (some .error) s res t j hM h)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                        rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                      exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source)
                        s (some .error) s res t j hM h)
                  | some value' =>
                      cases value' with
                      | val w =>
                          cases w with
                          | word value =>
                              cases hm : @panMemStore32HOL width ‹NeZero width› s.memory
                                  s.memaddrs
                                  (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 32 value.toNat) with
                              | none =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.store32 destination source) s =
                                      ret (.inr (some .error, s)) := by
                                    rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact False.elim (holFunpowRetGenTau
                                    (ProgHOL.store32 destination source) s
                                    (some .error) s res t j hM h)
                              | some memory =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.store32 destination source) s =
                                      ret (.inr (none, { s with memory := memory })) := by
                                    rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact False.elim (holFunpowRetGenTau
                                    (ProgHOL.store32 destination source) s
                                    none { s with memory := memory } res t j hM h)
                      | rStruct fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store32 destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                          exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source)
                            s (some .error) s res t j hM h)
                      | nStruct name fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.store32 destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStore32, evalBStateHOLFinite_classical, hd, hs]
                          exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source)
                            s (some .error) s res t j hM h)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source) s
                (some .error) s res t j hM h)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.store32 destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStore32, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.store32 destination source) s
                (some .error) s res t j hM h)

/-- The `StoreByte` arm of `mrec_FUNPOW_Ret_evaluate`: as `Store32`, but a
    single low-8-bit byte store. -/
private theorem holFunpowRetStoreByteStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (destination source : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.storeByte destination source) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.storeByte destination source) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
          exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s (some .error) s
            res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
              rw [evalHOLFiniteExtClassical]
              rw [evalHOLFiniteExtClassical]
              rw [hd])
            (by omega) (by simp) (by simp)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.storeByte destination source) s =
                          ret (.inr (some .error, s)) := by
                        rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                      exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s
                        (some .error) s res t 0 0 hM h (by
                          intro ffi
                          rw [evaluateHOLFiniteState_eq_evaluate_def]
                          dsimp only
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                          rw [evalHOLFiniteExtClassical]
                          rw [evalHOLFiniteExtClassical]
                          rw [hd]
                          rw [hs])
                        (by omega) (by simp) (by simp)
                  | some value' =>
                      cases value' with
                      | val w =>
                          cases w with
                          | word value =>
                              cases hm : @panMemStoreByteWord8HOL width ‹NeZero width›
                                  s.memory s.memaddrs
                                  (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 8 value.toNat) with
                              | none =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.storeByte destination source) s =
                                      ret (.inr (some .error, s)) := by
                                    rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s
                                    (some .error) s res t 0 0 hM h (by
                                      intro ffi
                                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                                      dsimp only
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [hd]
                                      rw [hs]
                                      simp only [memStoreByteExt]
                                      rw [hm])
                                    (by omega) (by simp) (by simp)
                              | some memory =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.storeByte destination source) s =
                                      ret (.inr (none, { s with memory := memory })) := by
                                    rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s
                                    none { s with memory := memory } res t 0 0 hM h (by
                                      intro ffi
                                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                                      dsimp only
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [evalHOLFiniteExtClassical]
                                      rw [hd]
                                      rw [hs]
                                      simp only [memStoreByteExt]
                                      rw [hm]
                                      simp only [memoryExt])
                                    (by omega) (by simp) (by simp)
                      | rStruct fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.storeByte destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                          exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s
                            (some .error) s res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs])
                            (by omega) (by simp) (by simp)
                      | nStruct name fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.storeByte destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                          exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s
                            (some .error) s res t 0 0 hM h (by
                              intro ffi
                              rw [evaluateHOLFiniteState_eq_evaluate_def]
                              dsimp only
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                              rw [evalHOLFiniteExtClassical]
                              rw [evalHOLFiniteExtClassical]
                              rw [hd]
                              rw [hs])
                            (by omega) (by simp) (by simp)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
              exact holFunpowRetGenZero (ProgHOL.storeByte destination source) s (some .error) s
                res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [← PanSemStateFiniteExact.evalHOLFinite_eq_toExact]
                  rw [evalHOLFiniteExtClassical]
                  rw [evalHOLFiniteExtClassical]
                  rw [hd])
                (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hd : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) destination with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
          exact False.elim (holFunpowRetGenTau (ProgHOL.storeByte destination source) s
            (some .error) s res t j hM h)
      | some d =>
          cases d with
          | val v =>
              cases v with
              | word address =>
                  cases hs : @evalBStateHOLFinite width ‹NeZero width› s
                      (fun a => Classical.propDecidable (s.memaddrs a)) source with
                  | none =>
                      have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (ProgHOL.storeByte destination source) s =
                          ret (.inr (some .error, s)) := by
                        rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                      exact False.elim (holFunpowRetGenTau (ProgHOL.storeByte destination source)
                        s (some .error) s res t j hM h)
                  | some value' =>
                      cases value' with
                      | val w =>
                          cases w with
                          | word value =>
                              cases hm : @panMemStoreByteWord8HOL width ‹NeZero width›
                                  s.memory s.memaddrs
                                  (fun a => Classical.propDecidable (s.memaddrs a))
                                  s.be address (BitVec.ofNat 8 value.toNat) with
                              | none =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.storeByte destination source) s =
                                      ret (.inr (some .error, s)) := by
                                    rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact False.elim (holFunpowRetGenTau
                                    (ProgHOL.storeByte destination source) s
                                    (some .error) s res t j hM h)
                              | some memory =>
                                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      (ProgHOL.storeByte destination source) s =
                                      ret (.inr (none, { s with memory := memory })) := by
                                    rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                                    dsimp only
                                    rw [hm]
                                  exact False.elim (holFunpowRetGenTau
                                    (ProgHOL.storeByte destination source) s
                                    none { s with memory := memory } res t j hM h)
                      | rStruct fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.storeByte destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                          exact False.elim (holFunpowRetGenTau
                            (ProgHOL.storeByte destination source)
                            s (some .error) s res t j hM h)
                      | nStruct name fields =>
                          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (ProgHOL.storeByte destination source) s =
                              ret (.inr (some .error, s)) := by
                            rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd, hs]
                          exact False.elim (holFunpowRetGenTau
                            (ProgHOL.storeByte destination source)
                            s (some .error) s res t j hM h)
          | rStruct fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.storeByte destination source) s
                (some .error) s res t j hM h)
          | nStruct name fields =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.storeByte destination source) s = ret (.inr (some .error, s)) := by
                rw [holMrecStoreByte, evalBStateHOLFinite_classical, hd]
              exact False.elim (holFunpowRetGenTau (ProgHOL.storeByte destination source) s
                (some .error) s res t j hM h)

/-- The `Primitive` arm of `mrec_FUNPOW_Ret_evaluate`: the arguments are
    evaluated, the primitive operation runs, and a valid result updates the
    local; every failure answers `Error`. -/
private theorem holFunpowRetPrimitiveStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.primitive name operation arguments) s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.primitive name operation arguments) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hV : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e) with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.primitive name operation arguments) s =
              ret (.inr (some .error, s)) := by
            rw [holMrecPrimitive, holMapMEvalClassical, hV]
          exact holFunpowRetGenZero (ProgHOL.primitive name operation arguments) s
            (some .error) s res t 0 0 hM h (by
              intro ffi
              rw [evaluateHOLFiniteState_eq_evaluate_def]
              dsimp only
              rw [evalListExtMemaddrs]
              rw [hV])
            (by omega) (by simp) (by simp)
      | some values =>
          cases hP : panPrimopHOLExact operation values with
          | none =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.primitive name operation arguments) s =
                  ret (.inr (some .error, s)) := by
                rw [holMrecPrimitive, holMapMEvalClassical, hV]
                dsimp only
                rw [hP]
              exact holFunpowRetGenZero (ProgHOL.primitive name operation arguments) s
                (some .error) s res t 0 0 hM h (by
                  intro ffi
                  rw [evaluateHOLFiniteState_eq_evaluate_def]
                  dsimp only
                  rw [evalListExtMemaddrs]
                  rw [hV]
                  dsimp only
                  rw [hP])
                (by omega) (by simp) (by simp)
          | some value =>
              cases hK : isValidValueBState s .local name value with
              | true =>
                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                      (ProgHOL.primitive name operation arguments) s =
                      ret (.inr (none, setVarBState name value s)) := by
                    rw [holMrecPrimitive, holMapMEvalClassical, hV]
                    dsimp only
                    rw [hP]
                    dsimp only
                    rw [hK]
                    rfl
                  exact holFunpowRetGenZero (ProgHOL.primitive name operation arguments) s
                    none (setVarBState name value s) res t 0 0 hM h (by
                      intro ffi
                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                      dsimp only
                      rw [evalListExtMemaddrs]
                      rw [hV]
                      dsimp only
                      rw [hP]
                      dsimp only
                      rw [isValidValueExt]
                      rw [hK]
                      rw [ite_eq_left rfl]
                      rw [setVarExt])
                    (by omega) (by simp) (by simp)
              | false =>
                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                      (ProgHOL.primitive name operation arguments) s =
                      ret (.inr (some .error, s)) := by
                    rw [holMrecPrimitive, holMapMEvalClassical, hV]
                    dsimp only
                    rw [hP]
                    dsimp only
                    rw [hK]
                    rfl
                  exact holFunpowRetGenZero (ProgHOL.primitive name operation arguments) s
                    (some .error) s res t 0 0 hM h (by
                      intro ffi
                      rw [evaluateHOLFiniteState_eq_evaluate_def]
                      dsimp only
                      rw [evalListExtMemaddrs]
                      rw [hV]
                      dsimp only
                      rw [hP]
                      dsimp only
                      rw [isValidValueExt]
                      rw [hK]
                      rfl)
                    (by omega) (by simp) (by simp)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      cases hV : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) e) with
      | none =>
          have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              (ProgHOL.primitive name operation arguments) s =
              ret (.inr (some .error, s)) := by
            rw [holMrecPrimitive, holMapMEvalClassical, hV]
          exact False.elim (holFunpowRetGenTau (ProgHOL.primitive name operation arguments) s
            (some .error) s res t j hM h)
      | some values =>
          cases hP : panPrimopHOLExact operation values with
          | none =>
              have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  (ProgHOL.primitive name operation arguments) s =
                  ret (.inr (some .error, s)) := by
                rw [holMrecPrimitive, holMapMEvalClassical, hV]
                dsimp only
                rw [hP]
              exact False.elim (holFunpowRetGenTau (ProgHOL.primitive name operation arguments)
                s (some .error) s res t j hM h)
          | some value =>
              cases hK : isValidValueBState s .local name value with
              | true =>
                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                      (ProgHOL.primitive name operation arguments) s =
                      ret (.inr (none, setVarBState name value s)) := by
                    rw [holMrecPrimitive, holMapMEvalClassical, hV]
                    dsimp only
                    rw [hP]
                    dsimp only
                    rw [hK]
                    rfl
                  exact False.elim (holFunpowRetGenTau (ProgHOL.primitive name operation arguments)
                    s none (setVarBState name value s) res t j hM h)
              | false =>
                  have hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                      (ProgHOL.primitive name operation arguments) s =
                      ret (.inr (some .error, s)) := by
                    rw [holMrecPrimitive, holMapMEvalClassical, hV]
                    dsimp only
                    rw [hP]
                    dsimp only
                    rw [hK]
                    rfl
                  exact False.elim (holFunpowRetGenTau (ProgHOL.primitive name operation arguments)
                    s (some .error) s res t j hM h)

/-- The `ShMemStore` arm of `mrec_FUNPOW_Ret_evaluate`: a shared-memory store
    emits a `MappedWrite` request when its address is shared and answers
    `Error` otherwise, so only the error answer can be a bare `Ret`. -/
private theorem holFunpowRetShMemStoreStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (operation : OpSize) (address value : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.shMemStore operation address value) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.shMemStore operation address value) s res t := by
  classical
  rw [@holMrecShMemStore width ‹NeZero width› operation address value s
    (fun a => Classical.propDecidable (s.memaddrs a))
    (fun a => Classical.propDecidable (s.shMemaddrs a))] at h
  cases ha : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) address with
  | none =>
      simp only [ha] at h
      have hE : ∀ ffi : HolFfiState σ,
          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
            (ProgHOL.shMemStore operation address value) = (some .error, extHOL s 0 ffi) := by
        intro ffi
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
          evalExtClassical, ha]
      exact holFunpowRetErrStep m (ProgHOL.shMemStore operation address value) s res t hE h
  | some av =>
      cases av with
      | val w =>
          cases w with
          | word wordAddress =>
              cases hv : @evalBStateHOLFinite width ‹NeZero width› s
                  (fun a => Classical.propDecidable (s.memaddrs a)) value with
              | none =>
                  simp only [ha, hv] at h
                  have hE : ∀ ffi : HolFfiState σ,
                      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                        (ProgHOL.shMemStore operation address value) =
                        (some .error, extHOL s 0 ffi) := by
                    intro ffi
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                      evalExtClassical, ha, hv]
                  exact holFunpowRetErrStep m (ProgHOL.shMemStore operation address value)
                    s res t hE h
              | some vv =>
                  cases vv with
                  | val w2 =>
                      cases w2 with
                      | word wordValue =>
                          by_cases hb : nbOpHOL operation = 0
                          · by_cases hm : s.shMemaddrs wordAddress
                            · simp only [ha, hv, hb, hm, ite_true] at h
                              cases m with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at h
                                  exact absurd h (holVisNeRet _ _ _)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at h
                                  exact absurd h (holVisNeTauIter _ _ _ _)
                            · simp only [ha, hv, hb, hm, ite_true] at h
                              have hE : ∀ ffi : HolFfiState σ,
                                  PanSemStateFiniteExact.evaluateHOLFiniteState
                                    (extHOL s 0 ffi)
                                    (ProgHOL.shMemStore operation address value) =
                                    (some .error, extHOL s 0 ffi) := by
                                intro ffi
                                simp only
                                  [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                                  shMemStoreHOLExact, shMemaddrsExt, ite_true, ite_false,
                                  evalExtClassical, ha, hv, hb, hm, ofExactExt]
                              exact holFunpowRetErrStep m
                                (ProgHOL.shMemStore operation address value) s res t hE h
                          · by_cases hm : s.shMemaddrs (panByteAlignHOL wordAddress)
                            · simp only [ha, hv, hb, hm, ite_false, ite_true] at h
                              cases m with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at h
                                  exact absurd h (holVisNeRet _ _ _)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at h
                                  exact absurd h (holVisNeTauIter _ _ _ _)
                            · simp only [ha, hv, hb, hm, ite_false] at h
                              have hE : ∀ ffi : HolFfiState σ,
                                  PanSemStateFiniteExact.evaluateHOLFiniteState
                                    (extHOL s 0 ffi)
                                    (ProgHOL.shMemStore operation address value) =
                                    (some .error, extHOL s 0 ffi) := by
                                intro ffi
                                simp only
                                  [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                                  shMemStoreHOLExact, shMemaddrsExt, ite_false,
                                  evalExtClassical, ha, hv, hb, hm, ofExactExt]
                              exact holFunpowRetErrStep m
                                (ProgHOL.shMemStore operation address value) s res t hE h
                  | rStruct fields =>
                      simp only [ha, hv] at h
                      have hE : ∀ ffi : HolFfiState σ,
                          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                            (ProgHOL.shMemStore operation address value) =
                            (some .error, extHOL s 0 ffi) := by
                        intro ffi
                        simp only
                          [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                          evalExtClassical, ha, hv]
                      exact holFunpowRetErrStep m
                        (ProgHOL.shMemStore operation address value) s res t hE h
                  | nStruct name fields =>
                      simp only [ha, hv] at h
                      have hE : ∀ ffi : HolFfiState σ,
                          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                            (ProgHOL.shMemStore operation address value) =
                            (some .error, extHOL s 0 ffi) := by
                        intro ffi
                        simp only
                          [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
                          evalExtClassical, ha, hv]
                      exact holFunpowRetErrStep m
                        (ProgHOL.shMemStore operation address value) s res t hE h
      | rStruct fields =>
          simp only [ha] at h
          have hE : ∀ ffi : HolFfiState σ,
              PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                (ProgHOL.shMemStore operation address value) =
                (some .error, extHOL s 0 ffi) := by
            intro ffi
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
              evalExtClassical, ha]
          exact holFunpowRetErrStep m (ProgHOL.shMemStore operation address value) s res t hE h
      | nStruct name fields =>
          simp only [ha] at h
          have hE : ∀ ffi : HolFfiState σ,
              PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                (ProgHOL.shMemStore operation address value) =
                (some .error, extHOL s 0 ffi) := by
            intro ffi
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total,
              evalExtClassical, ha]
          exact holFunpowRetErrStep m (ProgHOL.shMemStore operation address value) s res t hE h

/-- The `ShMemLoad` arm of `mrec_FUNPOW_Ret_evaluate`: a shared-memory load
    emits a `MappedRead` request when its address is shared and answers
    `Error` otherwise, so only the error answer can be a bare `Ret`. -/
private theorem holFunpowRetShMemLoadStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (operation : OpSize) (kind : VarKind) (name : MlS)
    (address : ExpHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.shMemLoad operation kind name address) s = (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.shMemLoad operation kind name address) s res t := by
  classical
  rw [@holMrecShMemLoad width ‹NeZero width› operation kind name address s
    (fun a => Classical.propDecidable (s.memaddrs a))
    (fun a => Classical.propDecidable (s.shMemaddrs a))] at h
  cases ha : @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) address with
  | none =>
      simp only [ha] at h
      have hE : ∀ ffi : HolFfiState σ,
          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
            (ProgHOL.shMemLoad operation kind name address) = (some .error, extHOL s 0 ffi) := by
        intro ffi
        simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
          evalHOLFiniteExtClassical, ha]
      exact holFunpowRetErrStep m (ProgHOL.shMemLoad operation kind name address) s res t hE h
  | some av =>
      cases av with
      | val w =>
          cases w with
          | word wordAddress =>
              cases hk : lookupKvarBState kind name s with
              | none =>
                  simp only [ha, hk] at h
                  have hE : ∀ ffi : HolFfiState σ,
                      PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                        (ProgHOL.shMemLoad operation kind name address) =
                        (some .error, extHOL s 0 ffi) := by
                    intro ffi
                    simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                      evalHOLFiniteExtClassical, lookupKvarExt, ha, hk]
                  exact holFunpowRetErrStep m
                    (ProgHOL.shMemLoad operation kind name address) s res t hE h
              | some kv =>
                  cases kv with
                  | val w2 =>
                      cases w2 with
                      | word _ =>
                          by_cases hb : nbOpHOL operation = 0
                          · by_cases hm : s.shMemaddrs wordAddress
                            · simp only [ha, hk, hb, hm, ite_true] at h
                              cases m with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at h
                                  exact absurd h (holVisNeRet _ _ _)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at h
                                  exact absurd h (holVisNeTauIter _ _ _ _)
                            · simp only [ha, hk, hb, hm, ite_true] at h
                              have hE : ∀ ffi : HolFfiState σ,
                                  PanSemStateFiniteExact.evaluateHOLFiniteState
                                    (extHOL s 0 ffi)
                                    (ProgHOL.shMemLoad operation kind name address) =
                                    (some .error, extHOL s 0 ffi) := by
                                intro ffi
                                simp only
                                  [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                                  PanSemStateFiniteExact.shMemLoadHOLFiniteExact,
                                  shMemaddrsExt, ite_true, ite_false,
                                  evalHOLFiniteExtClassical, lookupKvarExt, ha, hk, hb, hm]
                              exact holFunpowRetErrStep m
                                (ProgHOL.shMemLoad operation kind name address) s res t hE h
                          · by_cases hm : s.shMemaddrs (panByteAlignHOL wordAddress)
                            · simp only [ha, hk, hb, hm, ite_false, ite_true] at h
                              cases m with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at h
                                  exact absurd h (holVisNeRet _ _ _)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at h
                                  exact absurd h (holVisNeTauIter _ _ _ _)
                            · simp only [ha, hk, hb, hm, ite_false] at h
                              have hE : ∀ ffi : HolFfiState σ,
                                  PanSemStateFiniteExact.evaluateHOLFiniteState
                                    (extHOL s 0 ffi)
                                    (ProgHOL.shMemLoad operation kind name address) =
                                    (some .error, extHOL s 0 ffi) := by
                                intro ffi
                                simp only
                                  [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                                  PanSemStateFiniteExact.shMemLoadHOLFiniteExact,
                                  shMemaddrsExt, ite_false,
                                  evalHOLFiniteExtClassical, lookupKvarExt, ha, hk, hb, hm]
                              exact holFunpowRetErrStep m
                                (ProgHOL.shMemLoad operation kind name address) s res t hE h
                  | rStruct fields =>
                      simp only [ha, hk] at h
                      have hE : ∀ ffi : HolFfiState σ,
                          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                            (ProgHOL.shMemLoad operation kind name address) =
                            (some .error, extHOL s 0 ffi) := by
                        intro ffi
                        simp only
                          [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                          evalHOLFiniteExtClassical, lookupKvarExt, ha, hk]
                      exact holFunpowRetErrStep m
                        (ProgHOL.shMemLoad operation kind name address) s res t hE h
                  | nStruct name2 fields =>
                      simp only [ha, hk] at h
                      have hE : ∀ ffi : HolFfiState σ,
                          PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                            (ProgHOL.shMemLoad operation kind name address) =
                            (some .error, extHOL s 0 ffi) := by
                        intro ffi
                        simp only
                          [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
                          evalHOLFiniteExtClassical, lookupKvarExt, ha, hk]
                      exact holFunpowRetErrStep m
                        (ProgHOL.shMemLoad operation kind name address) s res t hE h
      | rStruct fields =>
          simp only [ha] at h
          have hE : ∀ ffi : HolFfiState σ,
              PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                (ProgHOL.shMemLoad operation kind name address) =
                (some .error, extHOL s 0 ffi) := by
            intro ffi
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
              evalHOLFiniteExtClassical, ha]
          exact holFunpowRetErrStep m (ProgHOL.shMemLoad operation kind name address) s res t hE h
      | nStruct name2 fields =>
          simp only [ha] at h
          have hE : ∀ ffi : HolFfiState σ,
              PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s 0 ffi)
                (ProgHOL.shMemLoad operation kind name address) =
                (some .error, extHOL s 0 ffi) := by
            intro ffi
            simp only [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source,
              evalHOLFiniteExtClassical, ha]
          exact holFunpowRetErrStep m (ProgHOL.shMemLoad operation kind name address) s res t hE h

/-- The `ExtCall` arm of `mrec_FUNPOW_Ret_evaluate`: a non-empty name emits the
    `ExtCall` request (a `Vis` answer), so only the empty-name `Ret` answer can
    reach a `Ret` iteration; that case is `extCallAux`. -/
private theorem holFunpowRetExtCallStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat) (fname : MlS) (configuration configurationLength array arrayLength : ExpHOL width)
    (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      (ProgHOL.extCall fname configuration configurationLength array arrayLength) s =
      (tau^[m]) (ret (.inr (res, t)))) :
    MrecRetEvaluateResult σ (ProgHOL.extCall fname configuration configurationLength
      array arrayLength) s res t := by
  classical
  cases m with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      obtain ⟨k, k', hEq, hne, hffi, hle⟩ := extCallAux s res t fname configuration
        configurationLength array arrayLength h
      exact ⟨k, k', hEq, hle, hne, hffi⟩
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      rw [@holMrecExtCall width ‹NeZero width› fname configuration configurationLength
        array arrayLength s (fun a => Classical.propDecidable (s.memaddrs a))] at h
      cases h0 : @evalBStateHOLFinite width ‹NeZero width› s
          (fun a => Classical.propDecidable (s.memaddrs a)) configuration with
      | none =>
          simp only [h0] at h
          exact absurd h (holRetNeTauIter _ _ _)
      | some v0 =>
          match v0 with
          | .val (.word x0) =>
              cases h1 : @evalBStateHOLFinite width ‹NeZero width› s
                  (fun a => Classical.propDecidable (s.memaddrs a)) configurationLength with
              | none =>
                  simp only [h0, h1] at h
                  exact absurd h (holRetNeTauIter _ _ _)
              | some v1 =>
                  match v1 with
                  | .val (.word x1) =>
                      cases h2 : @evalBStateHOLFinite width ‹NeZero width› s
                          (fun a => Classical.propDecidable (s.memaddrs a)) array with
                      | none =>
                          simp only [h0, h1, h2] at h
                          exact absurd h (holRetNeTauIter _ _ _)
                      | some v2 =>
                          match v2 with
                          | .val (.word x2) =>
                              cases h3 : @evalBStateHOLFinite width ‹NeZero width› s
                                  (fun a => Classical.propDecidable (s.memaddrs a)) arrayLength with
                              | none =>
                                  simp only [h0, h1, h2, h3] at h
                                  exact absurd h (holRetNeTauIter _ _ _)
                              | some v3 =>
                                  match v3 with
                                  | .val (.word x3) =>
                                      cases hb1 : readBytearrayWordHOL (byteWidth := 8) x0
                                          x1.toNat
                                          (@panMemLoadByteWord8HOL width ‹NeZero width›
                                            s.memory s.memaddrs
                                            (fun a => Classical.propDecidable
                                              (s.memaddrs a)) s.be) with
                                      | none =>
                                          simp only [h0, h1, h2, h3, hb1] at h
                                          exact absurd h (holRetNeTauIter _ _ _)
                                      | some confBytes =>
                                          cases hb2 : readBytearrayWordHOL (byteWidth := 8) x2
                                              x3.toNat
                                              (@panMemLoadByteWord8HOL width ‹NeZero width›
                                                s.memory s.memaddrs
                                                (fun a => Classical.propDecidable
                                                  (s.memaddrs a)) s.be) with
                                          | none =>
                                              simp only [h0, h1, h2, h3, hb1, hb2] at h
                                              exact absurd h (holRetNeTauIter _ _ _)
                                          | some arrBytes =>
                                              by_cases hne : fname.explode ≠ []
                                              · simp only [h0, h1, h2, h3, hb1, hb2] at h
                                                rw [ite_eq_left hne] at h
                                                exact absurd h (holVisNeTauIter _ _ _ _)
                                              · have hexp : fname.explode = [] := by
                                                  simpa using hne
                                                have hneg : ¬(fname.explode ≠ []) := by
                                                  rw [hexp]
                                                  simp
                                                simp only [h0, h1, h2, h3, hb1, hb2] at h
                                                rw [ite_eq_right hneg] at h
                                                exact absurd h (holRetNeTauIter _ _ _)
                                  | .rStruct f3 =>
                                      simp only [h0, h1, h2, h3] at h
                                      exact absurd h (holRetNeTauIter _ _ _)
                                  | .nStruct f3 g3 =>
                                      simp only [h0, h1, h2, h3] at h
                                      exact absurd h (holRetNeTauIter _ _ _)
                          | .rStruct f2 =>
                              simp only [h0, h1, h2] at h
                              exact absurd h (holRetNeTauIter _ _ _)
                          | .nStruct f2 g2 =>
                              simp only [h0, h1, h2] at h
                              exact absurd h (holRetNeTauIter _ _ _)
                  | .rStruct f1 =>
                      simp only [h0, h1] at h
                      exact absurd h (holRetNeTauIter _ _ _)
                  | .nStruct f1 g1 =>
                      simp only [h0, h1] at h
                      exact absurd h (holRetNeTauIter _ _ _)
          | .rStruct f0 =>
              simp only [h0] at h
              exact absurd h (holRetNeTauIter _ _ _)
          | .nStruct f0 g0 =>
              simp only [h0] at h
              exact absurd h (holRetNeTauIter _ _ _)

open PanSemStateFiniteExact

/-- `extHOL` preserves the code lookup used by the canonical code lookup. -/
private theorem lookupCodeExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (fname : MlS) (args : List (ValueHOL width)) :
    lookupCodeHOLFinite (extHOL s k ffi).code.lookup fname args =
      lookupCodeCanonicalHOL s.code fname args := by
  rw [show (extHOL s k ffi).code = s.code from rfl]

/-- `extHOL` preserves `isValidValue` through `toExact`. -/
private theorem isValidValueToExactExt {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k : Nat) (ffi : HolFfiState σ)
    (kind : VarKind) (name : MlS) (v : ValueHOL width) :
    isValidValueHOLExact (extHOL s k ffi).toExact kind name v =
      isValidValueBState s kind name v := rfl

/-- The three evaluator facts every `Call` arm branch needs. -/
private theorem callEvalFacts {width : Nat} {σ : Type} [NeZero width]
    (s : PanBStateFiniteExact width) (k1 : Nat) (ffi : HolFfiState σ)
    (arguments : List (ExpHOL width)) (args : List (ValueHOL width))
    (functionName : MlS) (calleeProgram : ProgHOL width)
    (newLocals : HolFiniteMapExact MlS (ValueHOL width)) (resultShape : ShapeHOL)
    (hV : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› s
      (fun a => Classical.propDecidable (s.memaddrs a)) e) = some args)
    (hL : lookupCodeCanonicalHOL s.code functionName args =
      some (calleeProgram, newLocals, resultShape)) :
    @evalListHOLFinite width σ ‹NeZero width› (extHOL s (k1 + 1) ffi)
        (fun address => Classical.propDecidable ((extHOL s (k1 + 1) ffi).memaddrs address))
        arguments = some args ∧
      lookupCodeHOLFinite (extHOL s (k1 + 1) ffi).code.lookup functionName args =
        some (calleeProgram, newLocals, resultShape) ∧
      (extHOL s (k1 + 1) ffi).clock ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalListExt, hV]
  · simp only [lookupCodeExt, hL]
  · rw [show (extHOL s (k1 + 1) ffi).clock = k1 + 1 from rfl]
    exact Nat.succ_ne_zero k1

/-- A `Call` arm branch whose answer is a bare `Ret`: read the answer off it.
    The final clock is the callee's, because `Call` only decrements the clock
    for the callee itself. -/
private theorem holFunpowRetCallRetStep {width : Nat} {σ : Type} [NeZero width]
    (m2 : Nat) (k1 k1' : Nat) (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (res0 : Option (PanSemResultExact width)) (t0 : PanBStateFiniteExact width)
    (hne : res0 ≠ some .timeOut)
    (hffi : ∀ fe : HolFinalEvent, res0 ≠ some (.finalFfi fe))
    (hle : k1' ≤ k1)
    (hk : (ret (.inr (res0, t0)) :
        HolItree (PanItreePayload width) HolEv (PanItreePayload width)) =
      (tau^[m2]) (ret (.inr (res, t))))
    (hE : ∀ ffi : HolFfiState σ,
      evaluateHOLFiniteState (extHOL s (k1 + 1) ffi) p =
        (res0, extHOL t0 k1' ffi)) :
    MrecRetEvaluateResult σ p s res t := by
  have hrt := holRetEqTauIter _ m2 _ hk
  simp only [Sum.inr.injEq] at hrt
  obtain ⟨hres, ht⟩ := Prod.mk.inj hrt
  rw [← hres, ← ht]
  exact ⟨k1 + 1, k1', hE, by omega, hne, hffi⟩

/-- The `Call` arm of `mrec_FUNPOW_Ret_evaluate`: the callee's `Tau`
    iteration determines its answer, and the call handler either returns a bare
    `Ret` or recurses into the exception handler at a smaller `Tau` count. -/
private theorem holFunpowRetCallStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (info : Option (Option (VarKind × MlS) × Option (MlS × MlS × ProgHOL width)))
    (functionName : MlS) (arguments : List (ExpHOL width))
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.call info functionName arguments) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ (ProgHOL.call info functionName arguments) s res t := by
  classical
  rw [holMrecCall info functionName arguments] at h
  cases hV : arguments.mapM (evalBStateHOLFinite s) with
  | none =>
      simp only [hV] at h
      exact absurd h (holRetNeTauIter _ _ _)
  | some args =>
      simp only [hV] at h
      cases hL : lookupCodeCanonicalHOL s.code functionName args with
      | none =>
          simp only [hL] at h
          exact absurd h (holRetNeTauIter _ _ _)
      | some entry =>
          obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
          simp only [hL] at h
          have h2 := holTauInj h
          obtain ⟨r, n1, m2, hA, hk, hsum⟩ :=
            holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
          obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
            { s with locals := newLocals } n1 r hA
          rw [hy] at hA hk
          obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
            ih n1 (by omega) calleeProgram { s with locals := newLocals } y.1 y.2 hA
          obtain ⟨res1, state1⟩ := y
          rw [holMrecHandleCallRetLemma info resultShape s (.inr (res1, state1))] at hk
          have hBodyEval : ∀ ffi : HolFfiState σ,
              evaluateHOLFiniteState
                (callEntryStateHOLFinite (extHOL s (k1 + 1) ffi) newLocals)
                calleeProgram = (res1, extHOL state1 k1' ffi) := by
            intro ffi
            rw [holCallEntryExt, show k1 + 1 - 1 = k1 by omega]
            exact hEq1 ffi
          have hCallFacts : ∀ ffi : HolFfiState σ,
              evalListHOLFinite (extHOL s (k1 + 1) ffi)
                  (h := fun a => Classical.propDecidable
                    ((extHOL s (k1 + 1) ffi).memaddrs a)) arguments = some args ∧
                lookupCodeHOLFinite (extHOL s (k1 + 1) ffi).code.lookup
                  functionName args = some (calleeProgram, newLocals, resultShape) ∧
                (extHOL s (k1 + 1) ffi).clock ≠ 0 := by
            intro ffi
            exact callEvalFacts (s := s) (k1 := k1) (ffi := ffi)
              (arguments := arguments) (args := args) (functionName := functionName)
              (calleeProgram := calleeProgram) (newLocals := newLocals)
              (resultShape := resultShape) hV hL
          cases res1 with
          | none =>
              dsimp only at hk
              refine holFunpowRetCallRetStep m2 k1 k1'
                (ProgHOL.call info functionName arguments) s res t
                (some .error) state1 (by simp) (by simp) hle1 hk ?_
              intro hffi
              obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
              rw [evaluateHOLFiniteState_call]
              simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
          | some r1 =>
              cases r1 with
              | error =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.call info functionName arguments) s res t
                    (some .error) (emptyLocalsBState state1) (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_call]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                  rw [emptyLocalsExt]
              | timeOut =>
                  exact absurd rfl hne1
              | finalFfi fe =>
                  exact absurd rfl (hffi1 fe)
              | «break» =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.call info functionName arguments) s res t
                    (some .error) state1 (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_call]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
              | «continue» =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.call info functionName arguments) s res t
                    (some .error) state1 (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_call]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
              | returned retv =>
                  dsimp only at hk
                  cases hse : shapeEqHOL (shapeOfHOLExact retv) resultShape with
                  | false =>
                      simp only [hse, ite_true] at hk
                      refine holFunpowRetCallRetStep m2 k1 k1'
                        (ProgHOL.call info functionName arguments) s res t
                        (some .error) state1 (by simp) (by simp) hle1 hk ?_
                      intro hffi
                      obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                      rw [evaluateHOLFiniteState_call]
                      simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                      rw [ite_eq_right (by simp [hse])]
                  | true =>
                      simp only [hse, Bool.true_eq_false, ite_false] at hk
                      cases info with
                      | none =>
                          dsimp only at hk
                          refine holFunpowRetCallRetStep m2 k1 k1'
                            (ProgHOL.call (none) functionName arguments) s res t
                            (some (.returned retv)) (emptyLocalsBState state1)
                            (by simp) (by simp) hle1 hk ?_
                          intro hffi
                          obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                          rw [evaluateHOLFiniteState_call]
                          simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                          rw [ite_eq_left hse]
                          rw [emptyLocalsExt]
                      | some inf =>
                          obtain ⟨rets, handler⟩ := inf
                          cases rets with
                          | none =>
                              dsimp only at hk
                              refine holFunpowRetCallRetStep m2 k1 k1'
                                (ProgHOL.call (some (none, handler)) functionName arguments)
                                s res t (none) ({ state1 with locals := s.locals })
                                (by simp) (by simp) hle1 hk ?_
                              intro hffi
                              obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                              rw [evaluateHOLFiniteState_call]
                              simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                              rw [ite_eq_left hse]
                              rfl
                          | some kn =>
                              obtain ⟨kind, name⟩ := kn
                              dsimp only at hk
                              cases hval : isValidValueBState s kind name retv with
                              | true =>
                                  simp only [hval, ite_true] at hk
                                  refine holFunpowRetCallRetStep m2 k1 k1'
                                    (ProgHOL.call
                                      (some (some (kind, name), handler)) functionName arguments)
                                    s res t (none)
                                    (setKvarBState kind name retv
                                      { state1 with locals := s.locals })
                                    (by simp) (by simp) hle1 hk ?_
                                  intro hffi
                                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                                  rw [evaluateHOLFiniteState_call]
                                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe,
                                    hBodyEval hffi]
                                  rw [ite_eq_left hse]
                                  have hvalExact : isValidValueHOLExact
                                      (extHOL s (k1 + 1) hffi).toExact kind name retv = true := by
                                    rw [isValidValueToExactExt]
                                    exact hval
                                  rw [ite_eq_left hvalExact]
                                  rw [holExtWithLocals, setKvarExt]
                                  rfl
                              | false =>
                                  simp only [hval, Bool.false_eq_true, ite_false] at hk
                                  refine holFunpowRetCallRetStep m2 k1 k1'
                                    (ProgHOL.call
                                      (some (some (kind, name), handler)) functionName arguments)
                                    s res t (some .error) state1
                                    (by simp) (by simp) hle1 hk ?_
                                  intro hffi
                                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                                  rw [evaluateHOLFiniteState_call]
                                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe,
                                    hBodyEval hffi]
                                  rw [ite_eq_left hse]
                                  have hvalExact : isValidValueHOLExact
                                      (extHOL s (k1 + 1) hffi).toExact kind name retv = false := by
                                    rw [isValidValueToExactExt]
                                    exact hval
                                  rw [ite_eq_right (by simp [hvalExact])]
              | exception eid exn =>
                  dsimp only at hk
                  cases info with
                  | none =>
                      dsimp only at hk
                      refine holFunpowRetCallRetStep m2 k1 k1'
                        (ProgHOL.call none functionName arguments) s res t
                        (some (.exception eid exn)) (emptyLocalsBState state1)
                        (by simp) (by simp) hle1 hk ?_
                      intro hffi
                      obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                      rw [evaluateHOLFiniteState_call]
                      simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                      rw [emptyLocalsExt]
                  | some inf =>
                      obtain ⟨rets, handler⟩ := inf
                      cases handler with
                      | none =>
                          dsimp only at hk
                          refine holFunpowRetCallRetStep m2 k1 k1'
                            (ProgHOL.call (some (rets, none)) functionName arguments)
                            s res t (some (.exception eid exn))
                            (emptyLocalsBState state1) (by simp) (by simp) hle1 hk ?_
                          intro hffi
                          obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                          rw [evaluateHOLFiniteState_call]
                          simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                          rw [emptyLocalsExt]
                      | some hkn =>
                          obtain ⟨handlerId, handlerVar, handlerProgram⟩ := hkn
                          by_cases heq : eid = handlerId
                          · simp only [ite_eq_left heq] at hk
                            cases hsl : s.eshapes.lookup eid with
                            | none =>
                                simp only [hsl] at hk
                                refine holFunpowRetCallRetStep m2 k1 k1'
                                  (ProgHOL.call
                                    (some (rets, some (handlerId, handlerVar, handlerProgram)))
                                    functionName arguments)
                                  s res t (some .error) state1
                                  (by simp) (by simp) hle1 hk ?_
                                intro hffi
                                obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                                rw [evaluateHOLFiniteState_call]
                                simp only [hArgsEval, hLookEval, ite_eq_right hClockNe,
                                  hBodyEval hffi]
                                have heq' : eid = handlerId := heq
                                simp only [eshapesExt, ite_eq_left heq', hsl]
                            | some declaredShape =>
                                simp only [hsl] at hk
                                by_cases hcond :
                                    (shapeEqHOL (shapeOfHOLExact exn) declaredShape = true ∧
                                      isValidValueBState s .local handlerVar exn = true)
                                · simp only [hcond] at hk
                                  have hse' : shapeEqHOL (shapeOfHOLExact exn)
                                      declaredShape = true := hcond.1
                                  have hvalid : isValidValueBState s .local handlerVar
                                      exn = true := hcond.2
                                  let handlerState := setVarBState handlerVar exn
                                    { state1 with locals := s.locals }
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact absurd hk (holTauNeRet _ _)
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      have h3 := holTauInj hk
                                      obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                        holBindFunpowRet _ _ j
                                          ((.inr (res, t)) : PanItreePayload width) h3
                                      obtain ⟨y2, hy2⟩ := holMrecFunpowRetINR
                                        handlerProgram handlerState n2 r2 hB
                                      rw [hy2] at hB hk2
                                      obtain ⟨k2, k2', hEq2, hle2, hne2, hffi2⟩ :=
                                        ih n2 (by omega) handlerProgram handlerState
                                          y2.1 y2.2 hB
                                      obtain ⟨resH, stateH⟩ := y2
                                      dsimp only at hk2
                                      rw [holMrec_simps_ret] at hk2
                                      have hrt := holRetEqTauIter _ m3 _ hk2
                                      simp only [Sum.inr.injEq] at hrt
                                      obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
                                      subst hres
                                      subst ht
                                      by_cases hcase : k1' ≤ k2
                                      · obtain ⟨c, rfl⟩ : ∃ c, k2 = k1' + c :=
                                          ⟨k2 - k1', by omega⟩
                                        refine ⟨k1 + c + 1, k2', ?_, ?_, hne2, hffi2⟩
                                        · intro ffi
                                          obtain ⟨hArgsEval, hLookEval, hClockNe⟩ :=
                                            callEvalFacts (s := s) (k1 := k1 + c)
                                              (ffi := ffi) (arguments := arguments)
                                              (args := args) (functionName := functionName)
                                              (calleeProgram := calleeProgram)
                                              (newLocals := newLocals)
                                              (resultShape := resultShape) hV hL
                                          have hBodyShift := holEvalAddClock calleeProgram
                                            { s with locals := newLocals }
                                            (some (.exception eid exn)) state1
                                            k1 k1' c hne1 hEq1 ffi
                                          rw [heq] at hBodyShift
                                          have hvalidExact : isValidValueHOLExact
                                              (extHOL s (k1 + c + 1) ffi).toExact
                                              .local handlerVar exn = true := by
                                            rw [isValidValueToExactExt]
                                            exact hvalid
                                          have hlook : (extHOL s (k1 + c + 1) ffi).eshapes.lookup
                                              handlerId = some declaredShape := by
                                            have h1 : (extHOL s (k1 + c + 1) ffi).eshapes =
                                                s.eshapes := rfl
                                            rw [h1, ← heq]
                                            exact hsl
                                          rw [evaluateHOLFiniteState_call_matched_exception_handler
                                            (extHOL s (k1 + c + 1) ffi) rets handlerId handlerVar
                                            functionName handlerProgram calleeProgram arguments args
                                            newLocals resultShape exn
                                            (extHOL state1 (k1' + c) ffi) declaredShape
                                            hArgsEval hLookEval hClockNe hBodyShift hlook hse'
                                            hvalidExact]
                                          rw [holExtWithLocals, setVarExt]
                                          rw [show (extHOL s (k1 + c + 1) ffi).locals =
                                            s.locals from rfl]
                                          exact hEq2 ffi
                                        · omega
                                      · have hk2le : k2 ≤ k1' := by omega
                                        refine ⟨k1 + 1, k2' + (k1' - k2), ?_, ?_, hne2, hffi2⟩
                                        · intro ffi
                                          obtain ⟨hArgsEval, hLookEval, hClockNe⟩ :=
                                            callEvalFacts (s := s) (k1 := k1) (ffi := ffi)
                                              (arguments := arguments) (args := args)
                                              (functionName := functionName)
                                              (calleeProgram := calleeProgram)
                                              (newLocals := newLocals)
                                              (resultShape := resultShape) hV hL
                                          have hBody : evaluateHOLFiniteState
                                              (callEntryStateHOLFinite (extHOL s (k1 + 1) ffi)
                                                newLocals) calleeProgram =
                                              (some (.exception handlerId exn),
                                                extHOL state1 k1' ffi) := by
                                            rw [holCallEntryExt,
                                              show k1 + 1 - 1 = k1 by omega]
                                            have h := hEq1 ffi
                                            rw [heq] at h
                                            exact h
                                          have hvalidExact : isValidValueHOLExact
                                              (extHOL s (k1 + 1) ffi).toExact
                                              .local handlerVar exn = true := by
                                            rw [isValidValueToExactExt]
                                            exact hvalid
                                          have hlook : (extHOL s (k1 + 1) ffi).eshapes.lookup
                                              handlerId = some declaredShape := by
                                            have h1 : (extHOL s (k1 + 1) ffi).eshapes =
                                                s.eshapes := rfl
                                            rw [h1, ← heq]
                                            exact hsl
                                          rw [evaluateHOLFiniteState_call_matched_exception_handler
                                            (extHOL s (k1 + 1) ffi) rets handlerId handlerVar
                                            functionName handlerProgram calleeProgram arguments args
                                            newLocals resultShape exn (extHOL state1 k1' ffi)
                                            declaredShape hArgsEval hLookEval hClockNe hBody hlook
                                            hse' hvalidExact]
                                          have hHandlerShift := holEvalAddClock
                                            handlerProgram handlerState res t
                                            k2 k2' (k1' - k2) hne2 hEq2 ffi
                                          rw [show k2 + (k1' - k2) = k1' by omega]
                                            at hHandlerShift
                                          rw [holExtWithLocals, setVarExt]
                                          rw [show (extHOL s (k1 + 1) ffi).locals =
                                            s.locals from rfl]
                                          exact hHandlerShift
                                        · omega
                                · rw [ite_eq_right hcond] at hk
                                  refine holFunpowRetCallRetStep m2 k1 k1'
                                    (ProgHOL.call
                                      (some (rets, some (handlerId, handlerVar, handlerProgram)))
                                      functionName arguments)
                                    s res t (some .error) state1
                                    (by simp) (by simp) hle1 hk ?_
                                  intro hffi
                                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                                  have hvalidEq : isValidValueHOLExact
                                      (extHOL s (k1 + 1) hffi).toExact
                                      .local handlerVar exn =
                                      isValidValueBState s .local handlerVar exn :=
                                    isValidValueToExactExt s (k1 + 1) hffi .local handlerVar exn
                                  have hinvalid :
                                      (shapeEqHOL (shapeOfHOLExact exn) declaredShape &&
                                        isValidValueHOLExact (extHOL s (k1 + 1) hffi).toExact
                                          .local handlerVar exn) = false := by
                                    cases hshape : shapeEqHOL (shapeOfHOLExact exn)
                                        declaredShape with
                                    | false => rfl
                                    | true =>
                                        cases hval : isValidValueHOLExact
                                            (extHOL s (k1 + 1) hffi).toExact
                                            .local handlerVar exn with
                                        | false => rfl
                                        | true =>
                                            exfalso
                                            apply hcond
                                            refine ⟨hshape, ?_⟩
                                            rw [hvalidEq] at hval
                                            exact hval
                                  exact evaluateHOLFiniteState_call_exception_invalid
                                    (extHOL s (k1 + 1) hffi) rets handlerId handlerVar
                                    handlerProgram declaredShape functionName arguments args
                                    calleeProgram newLocals resultShape eid exn
                                    (extHOL state1 k1' hffi) hArgsEval hLookEval hClockNe
                                    (hBodyEval hffi) heq hsl hinvalid
                          · dsimp only at hk
                            rw [ite_eq_right heq] at hk
                            refine holFunpowRetCallRetStep m2 k1 k1'
                              (ProgHOL.call
                                (some (rets, some (handlerId, handlerVar, handlerProgram)))
                                functionName arguments)
                              s res t (some (.exception eid exn))
                              (emptyLocalsBState state1) (by simp) (by simp) hle1 hk ?_
                            intro hffi
                            obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                            rw [evaluateHOLFiniteState_call_exception_mismatch
                              (extHOL s (k1 + 1) hffi) rets handlerId handlerVar
                              handlerProgram functionName arguments args calleeProgram
                              newLocals resultShape eid exn (extHOL state1 k1' hffi)
                              hArgsEval hLookEval hClockNe (hBodyEval hffi) heq]
                            rw [emptyLocalsExt]

/-- The `DecCall` arm of `mrec_FUNPOW_Ret_evaluate`: the callee's `Tau`
    iteration determines its answer; a matching `Return` runs the declared
    continuation and restores the result variable afterwards, and every other
    answer either errors or propagates with emptied locals. -/
private theorem holFunpowRetDecCallStep {width : Nat} {σ : Type} [NeZero width]
    (m : Nat)
    (ih : ∀ n' : Nat, n' < m + 1 →
      ∀ (p : ProgHOL width) (s : PanBStateFiniteExact width)
        (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width),
        hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
          (tau^[n']) (ret (.inr (res, t))) →
        MrecRetEvaluateResult σ p s res t)
    (resultVariable : MlS) (shape : ShapeHOL) (functionName : MlS)
    (arguments : List (ExpHOL width)) (continuation : ProgHOL width)
    (s : PanBStateFiniteExact width) (res : Option (PanSemResultExact width))
    (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        (ProgHOL.decCall resultVariable shape functionName arguments continuation) s =
      tau ((tau^[m]) (ret (.inr (res, t))))) :
    MrecRetEvaluateResult σ
      (ProgHOL.decCall resultVariable shape functionName arguments continuation) s res t := by
  classical
  rw [holMrecDecCall resultVariable shape functionName arguments continuation] at h
  cases hV : arguments.mapM (evalBStateHOLFinite s) with
  | none =>
      simp only [hV] at h
      exact absurd h (holRetNeTauIter _ _ _)
  | some args =>
      simp only [hV] at h
      cases hL : lookupCodeCanonicalHOL s.code functionName args with
      | none =>
          simp only [hL] at h
          exact absurd h (holRetNeTauIter _ _ _)
      | some entry =>
          obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
          simp only [hL] at h
          have h2 := holTauInj h
          obtain ⟨r, n1, m2, hA, hk, hsum⟩ :=
            holBindFunpowRet _ _ m ((.inr (res, t)) : PanItreePayload width) h2
          obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
            { s with locals := newLocals } n1 r hA
          rw [hy] at hA hk
          obtain ⟨k1, k1', hEq1, hle1, hne1, hffi1⟩ :=
            ih n1 (by omega) calleeProgram { s with locals := newLocals } y.1 y.2 hA
          obtain ⟨res1, state1⟩ := y
          rw [holMrecHandleDecCallRetLemma resultVariable shape continuation resultShape s
            (.inr (res1, state1))] at hk
          have hBodyEval : ∀ ffi : HolFfiState σ,
              evaluateHOLFiniteState
                (callEntryStateHOLFinite (extHOL s (k1 + 1) ffi) newLocals)
                calleeProgram = (res1, extHOL state1 k1' ffi) := by
            intro ffi
            rw [holCallEntryExt, show k1 + 1 - 1 = k1 by omega]
            exact hEq1 ffi
          have hCallFacts : ∀ ffi : HolFfiState σ,
              evalListHOLFinite (extHOL s (k1 + 1) ffi)
                  (h := fun a => Classical.propDecidable
                    ((extHOL s (k1 + 1) ffi).memaddrs a)) arguments = some args ∧
                lookupCodeHOLFinite (extHOL s (k1 + 1) ffi).code.lookup
                  functionName args = some (calleeProgram, newLocals, resultShape) ∧
                (extHOL s (k1 + 1) ffi).clock ≠ 0 := by
            intro ffi
            exact callEvalFacts (s := s) (k1 := k1) (ffi := ffi)
              (arguments := arguments) (args := args) (functionName := functionName)
              (calleeProgram := calleeProgram) (newLocals := newLocals)
              (resultShape := resultShape) hV hL
          cases res1 with
          | none =>
              dsimp only at hk
              refine holFunpowRetCallRetStep m2 k1 k1'
                (ProgHOL.decCall resultVariable shape functionName arguments continuation)
                s res t (some .error) state1 (by simp) (by simp) hle1 hk ?_
              intro hffi
              obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
              rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
              simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
          | some r1 =>
              cases r1 with
              | error =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.decCall resultVariable shape functionName arguments continuation)
                    s res t (some .error) (emptyLocalsBState state1)
                    (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                  rw [emptyLocalsExt]
              | timeOut =>
                  exact absurd rfl hne1
              | finalFfi fe =>
                  exact absurd rfl (hffi1 fe)
              | «break» =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.decCall resultVariable shape functionName arguments continuation)
                    s res t (some .error) state1 (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
              | «continue» =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.decCall resultVariable shape functionName arguments continuation)
                    s res t (some .error) state1 (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
              | exception eid exn =>
                  dsimp only at hk
                  refine holFunpowRetCallRetStep m2 k1 k1'
                    (ProgHOL.decCall resultVariable shape functionName arguments continuation)
                    s res t (some (.exception eid exn)) (emptyLocalsBState state1)
                    (by simp) (by simp) hle1 hk ?_
                  intro hffi
                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                  rw [emptyLocalsExt]
              | returned retv =>
                  dsimp only at hk
                  cases hse1 : shapeEqHOL (shapeOfHOLExact retv) shape with
                  | false =>
                      simp only [hse1, Bool.false_eq_true, false_and, ite_false] at hk
                      refine holFunpowRetCallRetStep m2 k1 k1'
                        (ProgHOL.decCall resultVariable shape functionName arguments
                          continuation) s res t (some .error) state1
                        (by simp) (by simp) hle1 hk ?_
                      intro hffi
                      obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                      rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                      simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                      rw [ite_eq_right (by simp [hse1])]
                  | true =>
                      cases hse2 : shapeEqHOL (shapeOfHOLExact retv) resultShape with
                      | false =>
                          simp only [hse1, hse2, Bool.false_eq_true] at hk
                          refine holFunpowRetCallRetStep m2 k1 k1'
                            (ProgHOL.decCall resultVariable shape functionName arguments
                              continuation) s res t (some .error) state1
                            (by simp) (by simp) hle1 hk ?_
                          intro hffi
                          obtain ⟨hArgsEval, hLookEval, hClockNe⟩ := hCallFacts hffi
                          rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                          simp only [hArgsEval, hLookEval, ite_eq_right hClockNe, hBodyEval hffi]
                          rw [ite_eq_right (by simp [hse2])]
                      | true =>
                          simp only [hse1, hse2, and_self, ite_true] at hk
                          let handlerState := setVarBState resultVariable retv
                            { state1 with locals := s.locals }
                          cases m2 with
                          | zero =>
                              rw [Function.iterate_zero_apply] at hk
                              exact absurd hk (holTauNeRet _ _)
                          | succ j =>
                              rw [Function.iterate_succ_apply'] at hk
                              have h3 := holTauInj hk
                              obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                holBindFunpowRet _ _ j
                                  ((.inr (res, t)) : PanItreePayload width) h3
                              obtain ⟨y2, hy2⟩ := holMrecFunpowRetINR
                                continuation handlerState n2 r2 hB
                              rw [hy2] at hB hk2
                              obtain ⟨k2, k2', hEq2, hle2, hne2, hffi2⟩ :=
                                ih n2 (by omega) continuation handlerState y2.1 y2.2 hB
                              obtain ⟨resH, stateH⟩ := y2
                              dsimp only at hk2
                              rw [holMrec_simps_ret] at hk2
                              have hrt := holRetEqTauIter _ m3 _ hk2
                              simp only [Sum.inr.injEq] at hrt
                              obtain ⟨hres, ht⟩ := Prod.mk.inj hrt.symm
                              rw [hres, ht]
                              by_cases hcase : k1' ≤ k2
                              · obtain ⟨c, rfl⟩ : ∃ c, k2 = k1' + c :=
                                  ⟨k2 - k1', by omega⟩
                                refine ⟨k1 + c + 1, k2', ?_, ?_, hne2, hffi2⟩
                                · intro ffi
                                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ :=
                                    callEvalFacts (s := s) (k1 := k1 + c) (ffi := ffi)
                                      (arguments := arguments) (args := args)
                                      (functionName := functionName)
                                      (calleeProgram := calleeProgram)
                                      (newLocals := newLocals)
                                      (resultShape := resultShape) hV hL
                                  have hBodyShift := holEvalAddClock calleeProgram
                                    { s with locals := newLocals } (some (.returned retv))
                                    state1 k1 k1' c hne1 hEq1 ffi
                                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe]
                                  rw [holCallEntryExt,
                                    show k1 + c + 1 - 1 = k1 + c by omega]
                                  rw [hBodyShift]
                                  simp only [hse1, hse2, Bool.and_self, ite_true]
                                  rw [holExtWithLocals, setVarExt]
                                  rw [show (extHOL s (k1 + c + 1) ffi).locals =
                                    s.locals from rfl]
                                  rw [hEq2 ffi]
                                  rw [holExtWithLocals, holResVarExt]
                                · omega
                              · have hk2le : k2 ≤ k1' := by omega
                                refine ⟨k1 + 1, k2' + (k1' - k2), ?_, ?_, hne2, hffi2⟩
                                · intro ffi
                                  obtain ⟨hArgsEval, hLookEval, hClockNe⟩ :=
                                    callEvalFacts (s := s) (k1 := k1) (ffi := ffi)
                                      (arguments := arguments) (args := args)
                                      (functionName := functionName)
                                      (calleeProgram := calleeProgram)
                                      (newLocals := newLocals)
                                      (resultShape := resultShape) hV hL
                                  have hHandlerShift := holEvalAddClock continuation
                                    handlerState resH stateH k2 k2' (k1' - k2)
                                    hne2 hEq2 ffi
                                  rw [show k2 + (k1' - k2) = k1' by omega]
                                    at hHandlerShift
                                  rw [evaluateHOLFiniteState_decCall_fixClockRewrite]
                                  simp only [hArgsEval, hLookEval, ite_eq_right hClockNe]
                                  rw [holCallEntryExt, show k1 + 1 - 1 = k1 by omega]
                                  rw [hEq1 ffi]
                                  simp only [hse1, hse2, Bool.and_self, ite_true]
                                  rw [holExtWithLocals, setVarExt]
                                  rw [show (extHOL s (k1 + 1) ffi).locals =
                                    s.locals from rfl]
                                  rw [hHandlerShift]
                                  rw [holExtWithLocals, holResVarExt]
                                · omega

/-- HOL `mrec_FUNPOW_Ret_evaluate` (`pan_itreeEquivProofScript.sml:1251`): a
    `Tau` iteration of the interpreter's tree to an internal `INR` answer fixes
    the functional evaluator's answer and clock for every FFI state.  The HOL
    proof is 230 lines; Lean splits the work into the private per-arm step
    lemmas above (about 3x HOL by total lines) because Lean lacks HOL's
    `fs`/`gvs` case-split automation.  No arm or premise is omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "mrec_FUNPOW_Ret_evaluate" 1251 (words_as_type_indexed_bitvec)]
theorem holMrecFunpowRetEvaluate {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width) (n : Nat)
    (res : Option (PanSemResultExact width)) (t : PanBStateFiniteExact width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s =
      (tau^[n]) (ret (.inr (res, t)))) :
    ∃ k k' : Nat,
      (∀ ffi : HolFfiState σ,
        PanSemStateFiniteExact.evaluateHOLFiniteState (extHOL s k ffi) p =
          (res, extHOL t k' ffi)) ∧
      k' ≤ k ∧ res ≠ some .timeOut ∧
      (∀ fe : HolFinalEvent, res ≠ some (.finalFfi fe)) := by
  classical
  induction n using Nat.strongRecOn generalizing p s res t with
  | ind n ih =>
      cases n with
      | zero =>
          rw [Function.iterate_zero_apply] at h
          obtain ⟨k, k', hEq, hne, hffi, hle⟩ := mrecRetEvaluateAux p s res t h
          exact ⟨k, k', hEq, hle, hne, hffi⟩
      | succ m =>
          cases p with
          | skip =>
              exact holFunpowRetSkipStep (Nat.succ m) s res t h
          | dec name shape initializer body =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetDecStep m ih name shape initializer body s res t h
          | assign kind name value =>
              exact holFunpowRetAssignStep (Nat.succ m) kind name value s res t h
          | primitive name operation arguments =>
              exact holFunpowRetPrimitiveStep (Nat.succ m) name operation arguments s res t h
          | store destination source =>
              exact holFunpowRetStoreStep (Nat.succ m) destination source s res t h
          | store32 destination source =>
              exact holFunpowRetStore32Step (Nat.succ m) destination source s res t h
          | storeByte destination source =>
              exact holFunpowRetStoreByteStep (Nat.succ m) destination source s res t h
          | seq first second =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetSeqStep m ih first second s res t h
          | ite guard thenBranch elseBranch =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetIteStep m ih guard thenBranch elseBranch s res t h
          | «while» guard body =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetWhileStep m ih guard body s res t h
          | «break» =>
              exact holFunpowRetBreakStep (Nat.succ m) s res t h
          | «continue» =>
              exact holFunpowRetContinueStep (Nat.succ m) s res t h
          | call info functionName arguments =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetCallStep m ih info functionName arguments s res t h
          | decCall resultVariable shape functionName arguments continuation =>
              rw [Function.iterate_succ_apply'] at h
              exact holFunpowRetDecCallStep m ih resultVariable shape functionName
                arguments continuation s res t h
          | extCall functionName configuration configurationLength array arrayLength =>
              exact holFunpowRetExtCallStep (Nat.succ m) functionName configuration
                configurationLength array arrayLength s res t h
          | raise exceptionId expression =>
              exact holFunpowRetRaiseStep (Nat.succ m) exceptionId expression s res t h
          | «return» expression =>
              exact holFunpowRetReturnStep (Nat.succ m) expression s res t h
          | shMemLoad operation kind name address =>
              exact holFunpowRetShMemLoadStep (Nat.succ m) operation kind name address s res t h
          | shMemStore operation address value =>
              exact holFunpowRetShMemStoreStep (Nat.succ m) operation address value s res t h
          | tick =>
              exact holFunpowRetTickStep (Nat.succ m) s res t h
          | annot tag text =>
              exact holFunpowRetAnnotStep (Nat.succ m) tag text s res t h

end Flapjack
