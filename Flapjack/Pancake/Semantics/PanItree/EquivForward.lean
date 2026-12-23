module

public import Flapjack.Pancake.Semantics.PanItree.Trace
public import Flapjack.Pancake.Semantics.PanItree.Eval
public import Flapjack.Pancake.Semantics.PanProps.EvalInvariant
public import Flapjack.Pancake.Semantics.PanProps.EvaluateAddClockIoEventsMono
public import Flapjack.Misc.LprefixLub
public import Flapjack.Compiler.Backend.LabToTarget.CompileCorrect.ShareMem
public import Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.ShMem

@[expose] public section

/-!
# `pan_itreeEquivProof`: shared forward and reverse evaluation observations

HOL `pan_itreeEquivProofScript.sml` proves several properties by
`recInduct evaluate_ind`.  The helpers here collect the common ltree / `comp_ffi`
/ `trace_prefix` observations used by those proofs.  They are Flapjack
infrastructure derived from the tagged `ltree`, `comp_ffi` and `trace_prefix`
definitions; no new HOL theorem is claimed here.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open PanSemStateFiniteExact
open Flapjack.HolLList
open Flapjack.Basis.Pure.MlString

abbrev evalFst {σ : Type} {width : Nat} [NeZero width]
    (s : PanSemStateFiniteExact width σ) : HolFst σ :=
  (s.ffi.oracle, s.ffi.ffiState)

private noncomputable abbrev bstMemDec {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    ∀ a : RiscV.Word width, Decidable ((bstHOL s).memaddrs a) :=
  fun a => Classical.propDecidable ((bstHOL s).memaddrs a)

noncomputable abbrev evalTree {width : Nat} [NeZero width]
    (p : ProgHOL width) (s : PanBStateFiniteExact width) : HolPtree width :=
  hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s

private theorem panWordToBytesHOL_eq_holByte {width : Nat} [NeZero width]
    (value : RiscV.Word width) :
    panWordToBytesHOL value false = HolByte.wordToBytes value false := by
  rw [Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.panWordToBytes_eq_shared,
    Flapjack.Compiler.Backend.LabToTarget.sharedMemoryWordBytes_eq]

private theorem panWordOfBytesHOL_eq_holByte {width : Nat} [NeZero width]
    (bigEndian : Bool) (address : RiscV.Word width) (bytes : List (BitVec 8)) :
    panWordOfBytesHOL bigEndian address bytes =
      HolByte.wordOfBytes bigEndian address bytes := by
  rw [Flapjack.Compiler.Backend.StackToLab.Proofs.FlattenCorrect.panWordOfBytes_eq_wordOfBytesHOL8,
    Flapjack.Compiler.Backend.LabToTarget.wordOfBytesHOL8_eq]

private theorem ofExact_self_any {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (support : state.toExact.FiniteSupport) :
    PanSemStateFiniteExact.ofExact state.toExact support = state := by
  cases state
  rfl

private theorem ofExact_update_ffi {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ)
    (support : ({ state.toExact with ffi := ffi } :
      PanSemStateExact width σ).FiniteSupport) :
    PanSemStateFiniteExact.ofExact { state.toExact with ffi := ffi } support =
      { state with ffi := ffi } := by
  have h := PanSemStateFiniteExact.ofExact_update_memory_ffi state state.memory ffi
    (by simpa using support)
  simpa using h

private theorem ofExact_update_memory_ffi_any {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateFiniteExact width σ)
    (memory : RiscV.Word width → HolWordLab width) (ffi : HolFfiState σ)
    (support : ({ state.toExact with memory := memory, ffi := ffi } :
      PanSemStateExact width σ).FiniteSupport) :
    PanSemStateFiniteExact.ofExact { state.toExact with memory := memory, ffi := ffi } support =
      { state with memory := memory, ffi := ffi } := by
  cases state
  rfl

private theorem finite_eq_of_ofExact_eq {width : Nat} {σ : Type} [NeZero width]
    (state : PanSemStateExact width σ) (support : state.FiniteSupport)
    (t desired : PanSemStateFiniteExact width σ)
    (ht : PanSemStateFiniteExact.ofExact state support = t)
    (hdes : state = desired.toExact) : t = desired := by
  have h1 := congrArg PanSemStateFiniteExact.toExact ht
  rw [PanSemStateFiniteExact.toExact_ofExact] at h1
  exact PanSemStateFiniteExact.toExact_injective (h1.symm.trans hdes)

private theorem callFFIHOL_ret_of_ne {σ : Type} (st : HolFfiState σ)
    (name : HolFfiName) (conf bytes : List (BitVec 8))
    (next : HolFfiState σ) (newBytes : List (BitVec 8))
    (hne : name ≠ .extCall (MlString.implode []))
    (h : callFFIHOL st name conf bytes = .ret next newBytes) :
    ∃ (fs' : σ) (ws' : List (BitVec 8)),
      st.oracle name st.ffiState conf bytes = .ret fs' ws' ∧
      newBytes = ws' ∧ ws'.length = bytes.length ∧
      next = { st with
        ffiState := fs'
        ioEvents := st.ioEvents ++
          [{ name := name, configuration := conf, bytes := bytes.zip ws' }] } := by
  unfold callFFIHOL at h
  rw [ite_eq_right hne] at h
  cases hor : st.oracle name st.ffiState conf bytes with
  | final outcome =>
      simp only [hor] at h
      cases h
  | ret fs' ws' =>
      simp only [hor] at h
      by_cases hlen : ws'.length = bytes.length
      · rw [ite_eq_left hlen] at h
        injection h with hnext hbytes
        exact ⟨fs', ws', rfl, hbytes.symm, hlen, hnext.symm⟩
      · rw [ite_eq_right hlen] at h
        cases h

theorem evalFst_setFfi {σ : Type} {width : Nat} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ) :
    evalFst ({ s with ffi := ffi } : PanSemStateFiniteExact width σ) =
      (ffi.oracle, ffi.ffiState) := rfl

theorem bstHOL_setLocals {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (x : HolFiniteMapExact MlS (ValueHOL width)) :
    bstHOL ({ s with locals := x } : PanSemStateFiniteExact width σ) =
      { bstHOL s with locals := x } := rfl

theorem bstHOL_setGlobals {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (x : HolFiniteMapExact MlS (ValueHOL width)) :
    bstHOL ({ s with globals := x } : PanSemStateFiniteExact width σ) =
      { bstHOL s with globals := x } := rfl

theorem panMemStores_bst {width : Nat} {σ : Type} [NeZero width]
    (address : RiscV.Word width) (values : List (HolWordLab width))
    (s : PanSemStateFiniteExact width σ) :
    @panMemStoresHOL width ‹NeZero width› address values
        (bstHOL s).memaddrs
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
        (bstHOL s).memory =
      @panMemStoresHOL width ‹NeZero width› address values
        s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.memory := rfl

theorem panMemStore32_bst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (address : RiscV.Word width)
    (value : RiscV.Word 32) :
    @panMemStore32HOL width ‹NeZero width› (bstHOL s).memory
        (bstHOL s).memaddrs
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
        (bstHOL s).be address value =
      @panMemStore32HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be address value := rfl

theorem panMemStoreByte_bst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (address : RiscV.Word width)
    (byte : BitVec 8) :
    @panMemStoreByteWord8HOL width ‹NeZero width› (bstHOL s).memory
        (bstHOL s).memaddrs
        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
        (bstHOL s).be address byte =
      @panMemStoreByteWord8HOL width ‹NeZero width› s.memory s.memaddrs
        (fun a => Classical.propDecidable (s.memaddrs a)) s.be address byte := rfl

theorem bstHOL_setMemory {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (m : RiscV.Word width → HolWordLab width) :
    bstHOL ({ s with memory := m } : PanSemStateFiniteExact width σ) =
      { bstHOL s with memory := m } := rfl

theorem bstHOL_eshapes {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).eshapes = s.eshapes := rfl

theorem bstHOL_structs {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).structs = s.structs := rfl

theorem bstHOL_memaddrs {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).memaddrs = s.memaddrs := rfl

theorem bstHOL_shMemaddrs {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).shMemaddrs = s.shMemaddrs := rfl

theorem bstHOL_memory {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).memory = s.memory := rfl

theorem bstHOL_be {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    (bstHOL s).be = s.be := rfl

theorem bstHOL_setFfi {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ) :
    bstHOL ({ s with ffi := ffi } : PanSemStateFiniteExact width σ) = bstHOL s := rfl

theorem bstHOL_setClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (k : Nat) :
    bstHOL ({ s with clock := k } : PanSemStateFiniteExact width σ) = bstHOL s := rfl

theorem bstHOL_decClock {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    bstHOL s.decClockHOLFinite = bstHOL s := rfl

theorem bstHOL_emptyLocals {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) :
    bstHOL (emptyLocalsHOLFinite s) = emptyLocalsBState (bstHOL s) := rfl

theorem bstHOL_setVar {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    bstHOL (setVarHOLFinite name value s) =
      setVarBState name value (bstHOL s) := rfl

theorem bstHOL_setGlobal {width : Nat} {σ : Type} [NeZero width]
    (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    bstHOL (setGlobalHOLFinite name value s) =
      setGlobalBState name value (bstHOL s) := rfl

theorem bstHOL_setKvar {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) :
    bstHOL (setKvarHOLFinite kind name value s) =
      setKvarBState kind name value (bstHOL s) := by
  cases kind
  · rfl
  · rfl

theorem bstHOL_setKvarFfi {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (value : ValueHOL width)
    (s : PanSemStateFiniteExact width σ) (ffi : HolFfiState σ) :
    bstHOL (setKvarFfiHOLFinite kind name value s ffi) =
      setKvarBState kind name value (bstHOL s) := by
  cases kind
  · rfl
  · rfl

theorem bstHOL_callEntry {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ)
    (callee : HolFiniteMapExact MlS (ValueHOL width)) :
    bstHOL (callEntryStateHOLFinite s callee) =
      { bstHOL s with locals := callee } := rfl

theorem bstHOL_resVar {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (name : MlS)
    (value : Option (ValueHOL width)) :
    bstHOL ({ s with locals := HolFiniteMapExact.resVarEq s.locals (name, value) }) =
      { bstHOL s with
        locals := PanSemStateFiniteExact.resVarHOLFinite s.locals (name, value) } := by
  cases value with
  | none => rfl
  | some _ => rfl

/-- The evaluator on a `panSem` state agrees with the `bstate` evaluator at the
    classical decidability instance. -/
theorem evalBst_classical {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (e : ExpHOL width) :
    @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e =
      @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
        (fun address => Classical.propDecidable (s.memaddrs address)) e :=
  @holEvalBst width σ ‹NeZero width› s
    (fun address => Classical.propDecidable (s.memaddrs address)) e

theorem evalBstMap_classical {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (es : List (ExpHOL width)) :
    es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) =
      es.mapM (fun e => @PanSemStateFiniteExact.evalHOLFinite width σ ‹NeZero width› s
        (fun address => Classical.propDecidable (s.memaddrs address)) e) :=
  @holOptMmapEvalBst width σ ‹NeZero width› s
    (fun address => Classical.propDecidable (s.memaddrs address)) es

theorem evalExact_bstate_classical {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (e : ExpHOL width) :
    @evalHOLExact width σ ‹NeZero width› s.toExact
        (fun address => Classical.propDecidable (s.memaddrs address)) e =
      @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e :=
  (evalBst_classical s e).symm

theorem evalList_bstate_classical {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (es : List (ExpHOL width)) :
    @evalListHOLExact width σ ‹NeZero width› s.toExact
        (fun address => Classical.propDecidable (s.memaddrs address)) es =
      es.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
        (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [evalListHOLExact, List.mapM_cons, ih]
      rw [evalExact_bstate_classical s e]
      cases h : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e with
      | none => rfl
      | some value =>
          cases hr : rest.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
              (fun address => Classical.propDecidable ((bstHOL s).memaddrs address)) e) with
          | none => rfl
          | some values => rfl

theorem isValidValueBst {width : Nat} {σ : Type} [NeZero width]
    (s : PanSemStateFiniteExact width σ) (kind : VarKind) (name : MlS)
    {vw : Nat} [NeZero vw] (value : ValueHOL vw) :
    PanSemStateFiniteExact.isValidValueHOLFinite s kind name value =
      isValidValueBState (bstHOL s) kind name value := rfl

theorem lookupKvarBst {width : Nat} {σ : Type} [NeZero width]
    (kind : VarKind) (name : MlS) (s : PanSemStateFiniteExact width σ) :
    PanSemStateFiniteExact.lookupKvarHOLFinite kind name s =
      lookupKvarBState kind name (bstHOL s) := rfl

theorem bstHOL_fixClock {width width' : Nat} {σ σ' : Type} [NeZero width] [NeZero width']
    {β : Type} (oldState : PanSemStateFiniteExact width σ)
    (step : β × PanSemStateFiniteExact width' σ') :
    bstHOL (fixClockHOLFinite oldState step).2 = bstHOL step.2 := rfl

/-- If the interpreter tree for `p` at `bstHOL s` is already a `Ret` carrying
    `(res, bstHOL t)`, and the FFI state is unchanged, the forward
    specification holds with zero `Tau` steps. -/
theorem evalForward_from_tree_ret {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (hTree : evalTree p (bstHOL s) = ret (.inr (res, bstHOL t)))
    (hFfi : t.ffi = s.ffi) :
    (∃ n, holLtree (γ := PanItreePayload width) (evalFst s) (evalTree p (bstHOL s)) =
      (tau^[n]) (ret (.inr (res, bstHOL t)))) ∧
    holCompFfi (evalFst s) (evalTree p (bstHOL s)) =
      (ret (.inr (res, bstHOL t)), t.ffi.ffiState) ∧
    fromList t.ffi.ioEvents =
      lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (evalFst s) (evalTree p (bstHOL s))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rw [Function.iterate_zero_apply, hTree]
    exact holLtreeRet (evalFst s) (.inr (res, bstHOL t))
  · rw [hTree, (holCompFfiSimps (evalFst s)).1 (.inr (res, bstHOL t))]
    simp only [hFfi]
  · rw [hTree, (holTracePrefixSimps (evalFst s)).1 (.inr (res, bstHOL t)), hFfi]
    exact (lappendHOL_nil_2nd (fromList s.ffi.ioEvents)).symm

/-- A `Ret` observation by `ltree` yields a `comp_ffi` pair ending at the same
    tree.  This is derived from the two definitions' shared oracle loop. -/
theorem holCompFfi_of_ltree_ret {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {t : HolPtree width} {n : Nat} {r : PanItreePayload width}
    (h : holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r)) :
    ∃ s', holCompFfi fs t = (ret r, s') := by
  induction n generalizing t fs with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs, holLtreeRet] at h
          have hr : r0 = r := (itree_11.1 r0 r).mp h
          subst r0
          rw [ret_of_holFirstStep hs]
          exact ⟨fs.2, (holCompFfiSimps fs).1 r⟩
      | tau u =>
          rw [tau_of_holFirstStep hs, holLtreeTau] at h
          exact absurd h ((itree_distinct.1 r _).symm)
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs, holLtreeVis] at h
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at h
              split_ifs at h with hlen
              · exact absurd h ((itree_distinct.1 r _).symm)
              · exact absurd h ((itree_distinct.1 r _).symm)
          | final outcome =>
              simp only [hm] at h
              exact absurd h ((itree_distinct.1 r _).symm)
  | succ m ih =>
      rw [Function.iterate_succ_apply'] at h
      cases hs : holFirstStep t with
      | ret r0 =>
          rw [ret_of_holFirstStep hs, holLtreeRet] at h
          exact absurd h (itree_distinct.1 r0 _)
      | tau u =>
          rw [tau_of_holFirstStep hs] at h ⊢
          rw [holLtreeTau] at h
          have hu : holLtree (γ := PanItreePayload width) fs u = (tau^[m]) (ret r) :=
            (itree_11.2.1 _ _).mp h
          obtain ⟨s', hs'⟩ := ih (t := u) (fs := fs) hu
          refine ⟨s', ?_⟩
          rw [(holCompFfiSimps fs).2.1 u, hs']
      | vis e g =>
          obtain ⟨s, c, ws⟩ := e
          rw [vis_of_holFirstStep hs] at h ⊢
          rw [holLtreeVis] at h
          cases hm : fs.1 s fs.2 c ws with
          | ret fs' ws' =>
              simp only [hm] at h
              by_cases hlen : ws.length = ws'.length
              · rw [ite_eq_left hlen] at h
                have hrec : holLtree (γ := PanItreePayload width) (fs.1, fs')
                    (g (.inl (.inr ws'))) = (tau^[m]) (ret r) :=
                  (itree_11.2.1 _ _).mp h
                obtain ⟨s', hs'⟩ := ih (t := g (.inl (.inr ws'))) (fs := (fs.1, fs')) hrec
                refine ⟨s', ?_⟩
                rw [(holCompFfiSimps fs).2.2 s c ws g, hm]
                simp only [hlen, ite_true]
                exact hs'
              · rw [ite_eq_right hlen] at h
                have hrec : holLtree (γ := PanItreePayload width) fs
                    (g (.inl (.inl HolFfiOutcome.failed))) = (tau^[m]) (ret r) :=
                  (itree_11.2.1 _ _).mp h
                obtain ⟨s', hs'⟩ := ih (t := g (.inl (.inl .failed))) (fs := fs) hrec
                refine ⟨s', ?_⟩
                rw [(holCompFfiSimps fs).2.2 s c ws g, hm]
                simp only [hlen, ite_false]
                exact hs'
          | final outcome =>
              simp only [hm] at h
              have hrec : holLtree (γ := PanItreePayload width) fs
                  (g (.inl (.inl outcome))) = (tau^[m]) (ret r) :=
                (itree_11.2.1 _ _).mp h
              obtain ⟨s', hs'⟩ := ih (t := g (.inl (.inl outcome))) (fs := fs) hrec
              refine ⟨s', ?_⟩
              rw [(holCompFfiSimps fs).2.2 s c ws g, hm]
              exact hs'

/-- `ltree` of a `bind` when both stages are known to reach `Ret` with Tau
    iteration counts. -/
theorem holLtree_bind_ret {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {t : HolPtree width}
    {k : PanItreePayload width → HolPtree width}
    {n m : Nat} {r r2 : PanItreePayload width}
    (hL : holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r))
    (hK : holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs t).2) (k r) =
      (tau^[m]) (ret r2)) :
    holLtree (γ := PanItreePayload width) fs (holBind t k) =
      (tau^[n + m]) (ret r2) := by
  rw [holLtree_bind, hL, holBind_funpow, holBind_ret, hK]
  exact (by rw [← Function.iterate_add_apply])

/-- `comp_ffi` of a `bind` when both stages halt. -/
theorem holCompFfi_bind_ret {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {t : HolPtree width}
    {k : PanItreePayload width → HolPtree width}
    {n : Nat} {r : PanItreePayload width} {s' s'' : σ}
    {r2 : PanItreePayload width}
    (hL : holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r))
    (hT : holCompFfi fs t = (ret r, s'))
    (hK : holCompFfi (fs.1, s') (k r) = (ret r2, s'')) :
    holCompFfi fs (holBind t k) = (ret r2, s'') := by
  rw [holCompFfi_bind fs t n r k hL, hT]
  exact hK

/-- Trace of a `bind` when the head reaches `Ret` and the continuation has the
    given trace. -/
theorem holTracePrefix_bind_ret {σ : Type} {width : Nat} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {t : HolPtree width}
    {k : PanItreePayload width → HolPtree width}
    {n : Nat} {r : PanItreePayload width} {s' : σ}
    (hL : holLtree (γ := PanItreePayload width) fs t = (tau^[n]) (ret r))
    (hT : holCompFfi fs t = (ret r, s')) :
    holTracePrefix fs (holBind t k) =
      lappendHOL (holTracePrefix fs t) (holTracePrefix (fs.1, s') (k r)) := by
  rw [holTracePrefixBindAppend fs t r k ⟨n, hL⟩, hT]

/-- Oracle preservation for the exact evaluator, read off from the tagged
    `evaluate_invariants` over the PanProps codec carrier. -/
theorem evalOraclePreserved {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ)
    (h : PanSemStateFiniteExact.evaluateHOLFiniteState s p = (res, t)) :
    t.ffi.oracle = s.ffi.oracle := by
  let sp := PanPropsEvalStateFiniteExact.ofPanSemFinite s
  let tp := PanPropsEvalStateFiniteExact.ofPanSemFinite t
  have hsp : PanPropsEvalStateFiniteExact.toPanSemFinite sp = s :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := s)
  have htp : PanPropsEvalStateFiniteExact.toPanSemFinite tp = t :=
    PanPropsEvalStateFiniteExact.toPanSemFinite_ofPanSemFinite (state := t)
  have hpair : PanPropsEvalStateFiniteExact.evaluateHOLFinitePair sp p = (res, tp) := by
    unfold PanPropsEvalStateFiniteExact.evaluateHOLFinitePair
    dsimp only
    rw [hsp, h]
  have hi := evaluateInvariantsHOLFinite p sp res tp hpair
  simpa [sp, tp, PanPropsEvalStateFiniteExact.ofPanSemFinite] using hi.2.2.2.2.2.2.2

/-- The forward observation package for an arbitrary tree `T`: its `ltree`
    observation reaches a `Ret` carrying `(res, bst t)`, its `comp_ffi` loop
    halts at that tree with the final host FFI state, and its event trace
    accounts for the evaluation's event prefix. -/
def TreeForward {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (s : PanSemStateFiniteExact width σ) (T : HolPtree width)
    (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ) : Prop :=
  (∃ n, holLtree (γ := PanItreePayload width) (evalFst s) T =
    (tau^[n]) (ret (.inr (res, bstHOL t)))) ∧
  holCompFfi (evalFst s) T = (ret (.inr (res, bstHOL t)), t.ffi.ffiState) ∧
  fromList t.ffi.ioEvents =
    lappendHOL (fromList s.ffi.ioEvents) (holTracePrefix (evalFst s) T)

theorem shapeEqHOL_comm' (left right : ShapeHOL) :
    shapeEqHOL left right = shapeEqHOL right left := by
  by_cases h : left = right
  · subst h
    rfl
  · have h1 : shapeEqHOL left right = false := by
      cases hv : shapeEqHOL left right with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true left right).mp hv) h
    have h2 : shapeEqHOL right left = false := by
      cases hv : shapeEqHOL right left with
      | false => rfl
      | true => exact absurd ((shapeEqHOL_eq_true right left).mp hv) (Ne.symm h)
    rw [h1, h2]

theorem TreeForward_of_ffi_eq {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s s' : PanSemStateFiniteExact width σ} {T : HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (hffi : s.ffi = s'.ffi) (h : TreeForward s T res t) : TreeForward s' T res t := by
  rcases h with ⟨⟨n, hn⟩, hc, ht⟩
  have hfst : evalFst s = evalFst s' := by simp [evalFst, hffi]
  refine ⟨⟨n, by simpa [hfst] using hn⟩, by simpa [hfst] using hc, ?_⟩
  simpa [hfst, ← hffi] using ht

theorem TreeForward_of_ret {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s : PanSemStateFiniteExact width σ} {T : HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (hT : T = ret (.inr (res, bstHOL t))) (hFfi : t.ffi = s.ffi) :
    TreeForward s T res t := by
  refine ⟨⟨0, ?_⟩, ?_, ?_⟩
  · rw [Function.iterate_zero_apply, hT]
    exact holLtreeRet (evalFst s) (.inr (res, bstHOL t))
  · rw [hT, (holCompFfiSimps (evalFst s)).1 (.inr (res, bstHOL t))]
    simp only [hFfi]
  · rw [hT, (holTracePrefixSimps (evalFst s)).1 (.inr (res, bstHOL t)), hFfi]
    exact (lappendHOL_nil_2nd (fromList s.ffi.ioEvents)).symm

theorem TreeForward_tau {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s : PanSemStateFiniteExact width σ} {T : HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (h : TreeForward s T res t) : TreeForward s (tau T) res t := by
  rcases h with ⟨⟨n, hn⟩, hc, ht⟩
  refine ⟨⟨n + 1, ?_⟩, ?_, ?_⟩
  · rw [Function.iterate_succ_apply', holLtreeTau, hn]
  · rw [(holCompFfiSimps (evalFst s)).2.1, hc]
  · rw [(holTracePrefixSimps (evalFst s)).2.1, ht]

theorem TreeForward_bind {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s : PanSemStateFiniteExact width σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width}
    {res1 : Option (PanSemResultExact width)} {t1 : PanSemStateFiniteExact width σ}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (hT : TreeForward s T res1 t1)
    (hOra : t1.ffi.oracle = s.ffi.oracle)
    (hK : TreeForward t1 (K (.inr (res1, bstHOL t1))) res t) :
    TreeForward s (holBind T K) res t := by
  rcases hT with ⟨⟨n, hLn⟩, hTc, hTt⟩
  rcases hK with ⟨⟨m, hKm⟩, hKc, hKt⟩
  have hFst : evalFst t1 = ((evalFst s).1, t1.ffi.ffiState) := by
    simp [evalFst, hOra]
  rw [hFst] at hKm hKc hKt
  have hKm' : holLtree (γ := PanItreePayload width)
      ((evalFst s).1, (holCompFfi (evalFst s) T).2)
      (K (.inr (res1, bstHOL t1))) =
      (tau^[m]) (ret (.inr (res, bstHOL t))) := by
    rw [hTc]
    exact hKm
  refine ⟨⟨n + m, ?_⟩, ?_, ?_⟩
  · exact holLtree_bind_ret (fs := evalFst s) (t := T) (k := K) hLn hKm'
  · rw [holCompFfi_bind_ret (fs := evalFst s) (t := T) (k := K) hLn hTc]
    exact hKc
  · rw [holTracePrefix_bind_ret (fs := evalFst s) (t := T) (k := K) hLn hTc]
    rw [← lappendHOL_assoc, ← hTt, hKt]

private theorem TreeForward_vis_ret {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s s1 : PanSemStateFiniteExact width σ}
    {name : HolFfiName} {conf ws ws' : List (BitVec 8)} {fs' : σ}
    {g : PanItreePayload width → HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (horacle : s.ffi.oracle name s.ffi.ffiState conf ws = .ret fs' ws')
    (hlen : ws.length = ws'.length)
    (hFst1 : evalFst s1 = (s.ffi.oracle, fs'))
    (hIo1 : s1.ffi.ioEvents = s.ffi.ioEvents ++
      [{ name := name, configuration := conf, bytes := ws.zip ws' }])
    (hcont : TreeForward s1 (g (.inl (.inr ws'))) res t) :
    TreeForward s (vis (name, conf, ws) g) res t := by
  rcases hcont with ⟨⟨n, hn⟩, hc, ht⟩
  have hL : holLtree (γ := PanItreePayload width) (evalFst s)
      (vis (name, conf, ws) g) =
      tau (holLtree (γ := PanItreePayload width) (evalFst s1)
        (g (.inl (.inr ws')))) := by
    rw [holLtreeVis (evalFst s) name conf ws g]
    simp only [horacle, hlen, ite_true]
    rw [← hFst1]
  have hCf : holCompFfi (evalFst s) (vis (name, conf, ws) g) =
      holCompFfi (evalFst s1) (g (.inl (.inr ws'))) := by
    rw [(holCompFfiSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle, hlen, ite_true]
    rw [← hFst1]
  have hTr : holTracePrefix (evalFst s) (vis (name, conf, ws) g) =
      lcons { name := name, configuration := conf, bytes := ws.zip ws' }
        (holTracePrefix (evalFst s1) (g (.inl (.inr ws')))) := by
    rw [(holTracePrefixSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle]
    have hnot : ¬ (ws.length ≠ ws'.length) := by
      intro hne
      exact hne hlen
    rw [ite_eq_right hnot]
    rw [← hFst1]
  refine ⟨⟨n + 1, ?_⟩, ?_, ?_⟩
  · rw [hL, hn]
    rw [Function.iterate_succ_apply']
  · rw [hCf]
    exact hc
  · calc
      fromList t.ffi.ioEvents =
          lappendHOL (fromList s1.ffi.ioEvents)
            (holTracePrefix (evalFst s1) (g (.inl (.inr ws')))) := ht
      _ = lappendHOL
          (lappendHOL (fromList s.ffi.ioEvents)
            (lcons { name := name, configuration := conf, bytes := ws.zip ws' } lnil))
          (holTracePrefix (evalFst s1) (g (.inl (.inr ws')))) := by
            rw [hIo1, ← lappendHOL_fromList]
            simp only [fromList]
      _ = lappendHOL (fromList s.ffi.ioEvents)
          (lappendHOL
            (lcons { name := name, configuration := conf, bytes := ws.zip ws' } lnil)
            (holTracePrefix (evalFst s1) (g (.inl (.inr ws'))))) := by
            rw [lappendHOL_assoc]
      _ = lappendHOL (fromList s.ffi.ioEvents)
          (holTracePrefix (evalFst s) (vis (name, conf, ws) g)) := by
            rw [hTr, lappendHOL_spec.2, lappendHOL_spec.1]

private theorem TreeForward_vis_fail {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s : PanSemStateFiniteExact width σ} {name : HolFfiName}
    {conf ws ws' : List (BitVec 8)} {fs' : σ}
    {g : PanItreePayload width → HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (horacle : s.ffi.oracle name s.ffi.ffiState conf ws = .ret fs' ws')
    (hlen : ws.length ≠ ws'.length)
    (hcont : TreeForward s (g (.inl (.inl .failed))) res t) :
    TreeForward s (vis (name, conf, ws) g) res t := by
  rcases hcont with ⟨⟨n, hn⟩, hc, ht⟩
  have hL : holLtree (γ := PanItreePayload width) (evalFst s)
      (vis (name, conf, ws) g) =
      tau (holLtree (γ := PanItreePayload width) (evalFst s)
        (g (.inl (.inl .failed)))) := by
    rw [holLtreeVis (evalFst s) name conf ws g]
    simp only [horacle, hlen, ite_false]
  have hCf : holCompFfi (evalFst s) (vis (name, conf, ws) g) =
      holCompFfi (evalFst s) (g (.inl (.inl .failed))) := by
    rw [(holCompFfiSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle, hlen, ite_false]
  have hTr : holTracePrefix (evalFst s) (vis (name, conf, ws) g) =
      holTracePrefix (evalFst s) (g (.inl (.inl .failed))) := by
    rw [(holTracePrefixSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle]
    rw [ite_eq_left hlen]
  refine ⟨⟨n + 1, ?_⟩, ?_, ?_⟩
  · rw [hL, hn]
    rw [Function.iterate_succ_apply']
  · rw [hCf]
    exact hc
  · rw [hTr]
    exact ht

private theorem TreeForward_vis_final {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s : PanSemStateFiniteExact width σ} {name : HolFfiName}
    {conf ws : List (BitVec 8)} {outcome : HolFfiOutcome}
    {g : PanItreePayload width → HolPtree width}
    {res : Option (PanSemResultExact width)} {t : PanSemStateFiniteExact width σ}
    (horacle : s.ffi.oracle name s.ffi.ffiState conf ws = .final outcome)
    (hcont : TreeForward s (g (.inl (.inl outcome))) res t) :
    TreeForward s (vis (name, conf, ws) g) res t := by
  rcases hcont with ⟨⟨n, hn⟩, hc, ht⟩
  have hL : holLtree (γ := PanItreePayload width) (evalFst s)
      (vis (name, conf, ws) g) =
      tau (holLtree (γ := PanItreePayload width) (evalFst s)
        (g (.inl (.inl outcome)))) := by
    rw [holLtreeVis (evalFst s) name conf ws g]
    simp only [horacle]
  have hCf : holCompFfi (evalFst s) (vis (name, conf, ws) g) =
      holCompFfi (evalFst s) (g (.inl (.inl outcome))) := by
    rw [(holCompFfiSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle]
  have hTr : holTracePrefix (evalFst s) (vis (name, conf, ws) g) =
      holTracePrefix (evalFst s) (g (.inl (.inl outcome))) := by
    rw [(holTracePrefixSimps (evalFst s)).2.2 name conf ws g]
    simp only [horacle]
  refine ⟨⟨n + 1, ?_⟩, ?_, ?_⟩
  · rw [hL, hn]
    rw [Function.iterate_succ_apply']
  · rw [hCf]
    exact hc
  · rw [hTr]
    exact ht

private theorem TreeForward_bind_tau_ret {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {s t1 t : PanSemStateFiniteExact width σ} {T : HolPtree width}
    {res1 res : Option (PanSemResultExact width)}
    {K : PanItreePayload width → HolPtree width}
    (hTB : TreeForward s T res1 t1)
    (hOra : t1.ffi.oracle = s.ffi.oracle)
    (hFfi : t.ffi = t1.ffi)
    (hK : K (.inr (res1, bstHOL t1)) = ret (.inr (res, bstHOL t))) :
    TreeForward s (tau (holBind T K)) res t :=
  TreeForward_tau (TreeForward_bind hTB hOra (TreeForward_of_ret hK hFfi))

/-- The forward specification package for a non-timeout evaluation. -/
def EvalForwardSpec {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ) : Prop :=
  ∀ (res : Option (PanSemResultExact width)) (t : PanSemStateFiniteExact width σ),
    PanSemStateFiniteExact.evaluateHOLFiniteState s p = (res, t) →
    res ≠ some .timeOut →
    (∃ n, holLtree (γ := PanItreePayload width) (evalFst s) (evalTree p (bstHOL s)) =
      (tau^[n]) (ret (.inr (res, bstHOL t)))) ∧
    holCompFfi (evalFst s) (evalTree p (bstHOL s)) =
      (ret (.inr (res, bstHOL t)), t.ffi.ffiState) ∧
    fromList t.ffi.ioEvents =
      lappendHOL (fromList s.ffi.ioEvents)
        (holTracePrefix (evalFst s) (evalTree p (bstHOL s)))

theorem evalForward_skip {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.skip : ProgHOL width) s := by
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_skip] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  refine evalForward_from_tree_ret _ s none s ?_ rfl
  simp [evalTree, hProgMrec, hProg, holMrec_simps_ret]

theorem evalForward_annot {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (tag text : MlS) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.annot tag text : ProgHOL width) s := by
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_annot] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  refine evalForward_from_tree_ret _ s none s ?_ rfl
  simp [evalTree, hProgMrec, hProg, holMrec_simps_ret]

theorem evalForward_break {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.break : ProgHOL width) s := by
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_break] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  refine evalForward_from_tree_ret _ s (some .break) s ?_ rfl
  simp [evalTree, hProgMrec, hProg, holMrec_simps_ret]

theorem evalForward_continue {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.continue : ProgHOL width) s := by
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_continue] at hEval
  have hres := (Prod.mk.inj hEval).1
  have ht := (Prod.mk.inj hEval).2
  subst hres
  rw [← ht]
  refine evalForward_from_tree_ret _ s (some .continue) s ?_ rfl
  simp [evalTree, hProgMrec, hProg, holMrec_simps_ret]

theorem evalForward_tick {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.tick : ProgHOL width) s := by
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_tick] at hEval
  by_cases hclock : s.clock = 0
  · rw [ite_eq_left hclock] at hEval
    have hres := (Prod.mk.inj hEval).1
    exact absurd hres.symm hnt
  · rw [ite_eq_right hclock] at hEval
    have hres := (Prod.mk.inj hEval).1
    have ht := (Prod.mk.inj hEval).2
    subst hres
    rw [← ht]
    refine evalForward_from_tree_ret _ s none (s.decClockHOLFinite) ?_ rfl
    simp [evalTree, hProgMrec, hProg, holMrec_simps_ret, bstHOL_decClock]

theorem evalForward_assign {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (kind : VarKind) (name : MlS) (expression : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.assign kind name expression : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_assign] at hEval
  rw [evalExact_bstate_classical] at hEval
  cases hval : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) expression with
  | none =>
      simp only [hval] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecAssign width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          kind name expression (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hval]
  | some value =>
      simp only [hval] at hEval
      rw [isValidValueBst s kind name value] at hEval
      cases hvalid : isValidValueBState (bstHOL s) kind name value with
      | true =>
          simp only [hvalid, ite_true] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s none
            (setKvarHOLFinite kind name value s) ?_
            (by
              cases kind
              all_goals rfl)
          rw [evalTree, bstHOL_setKvar,
            @holMrecAssign width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              kind name expression (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hval, hvalid, ite_true]
      | false =>
          simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecAssign width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              kind name expression (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hval, hvalid, Bool.false_eq_true, ite_false]

theorem evalForward_primitive {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (name : MlS) (operation : PrimOp) (arguments : List (ExpHOL width))
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.primitive name operation arguments : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_primitive] at hEval
  rw [evalList_bstate_classical] at hEval
  cases hv : arguments.mapM (fun e => @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) e) with
  | none =>
      simp only [hv] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecPrimitive width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          name operation arguments (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hv]
  | some values =>
      simp only [hv] at hEval
      cases hprim : panPrimopHOLExact operation values with
      | none =>
          simp only [hprim] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecPrimitive width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              name operation arguments (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hv, hprim]
      | some value =>
          simp only [hprim] at hEval
          rw [isValidValueBst s .local name value] at hEval
          cases hvalid : isValidValueBState (bstHOL s) .local name value with
          | true =>
              simp only [hvalid, ite_true] at hEval
              have hres := (Prod.mk.inj hEval).1
              have ht := (Prod.mk.inj hEval).2
              subst hres
              rw [← ht]
              refine evalForward_from_tree_ret _ s none
                (setVarHOLFinite name value s) ?_ rfl
              rw [evalTree, bstHOL_setVar,
                @holMrecPrimitive width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
                  name operation arguments (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hv, hprim, hvalid, ite_true]
          | false =>
              simp only [hvalid, Bool.false_eq_true, ite_false] at hEval
              have hres := (Prod.mk.inj hEval).1
              have ht := (Prod.mk.inj hEval).2
              subst hres
              rw [← ht]
              refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
              rw [evalTree,
                @holMrecPrimitive width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
                  name operation arguments (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
              simp only [hv, hprim, hvalid, Bool.false_eq_true, ite_false]

theorem evalForward_return {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (expression : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ) (.return expression : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_return] at hEval
  rw [evalExact_bstate_classical] at hEval
  cases hval : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) expression with
  | none =>
      simp only [hval] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecReturn width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          expression (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hval]
  | some value =>
      simp only [hval] at hEval
      by_cases hsize : sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
      · rw [ite_eq_left hsize] at hEval
        have hres := (Prod.mk.inj hEval).1
        have ht := (Prod.mk.inj hEval).2
        subst hres
        rw [← ht, bstHOL_emptyLocals]
        refine evalForward_from_tree_ret _ s (some (.returned value))
          (emptyLocalsHOLFinite s) ?_ rfl
        rw [evalTree, bstHOL_emptyLocals,
          @holMrecReturn width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
            expression (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        have hsizeB : sizeOfShapeWithContextHOL (bstHOL s).structs
            (shapeOfHOLExact value) ≤ 32 := hsize
        simp only [hval, hsizeB, ite_true]
      · rw [ite_eq_right hsize] at hEval
        have hres := (Prod.mk.inj hEval).1
        have ht := (Prod.mk.inj hEval).2
        subst hres
        rw [← ht]
        refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
        rw [evalTree,
          @holMrecReturn width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
            expression (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        have hsizeB : ¬ sizeOfShapeWithContextHOL (bstHOL s).structs
            (shapeOfHOLExact value) ≤ 32 := hsize
        simp only [hval, hsizeB, ite_false]

theorem evalForward_raise {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (exceptionId : MlS) (expression : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.raise exceptionId expression : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_raise] at hEval
  rw [evalExact_bstate_classical] at hEval
  cases hl : s.eshapes.lookup exceptionId with
  | none =>
      simp only [hl] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecRaise width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          exceptionId expression (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [bstHOL_eshapes, hl]
  | some shape =>
      simp only [hl] at hEval
      cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) expression with
      | none =>
          simp only [hv] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecRaise width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              exceptionId expression (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [bstHOL_eshapes, hl, hv]
      | some value =>
          simp only [hv] at hEval
          by_cases hp : shapeOfHOLExact value = shape ∧
              sizeOfShapeWithContextHOL s.structs (shapeOfHOLExact value) ≤ 32
          · rw [ite_eq_left hp] at hEval
            have hres := (Prod.mk.inj hEval).1
            have ht := (Prod.mk.inj hEval).2
            subst hres
            rw [← ht, bstHOL_emptyLocals]
            refine evalForward_from_tree_ret _ s
              (some (.exception exceptionId value))
              (emptyLocalsHOLFinite s) ?_ rfl
            rw [evalTree, bstHOL_emptyLocals,
              @holMrecRaise width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
                exceptionId expression (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            have hpB : shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                sizeOfShapeWithContextHOL (bstHOL s).structs
                  (shapeOfHOLExact value) ≤ 32 :=
              ⟨(shapeEqHOL_eq_true _ _).mpr hp.1, by simpa [bstHOL_structs] using hp.2⟩
            simp only [bstHOL_eshapes, hl, hv]
            rw [ite_eq_left hpB]
          · rw [ite_eq_right hp] at hEval
            have hres := (Prod.mk.inj hEval).1
            have ht := (Prod.mk.inj hEval).2
            subst hres
            rw [← ht]
            refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
            rw [evalTree,
              @holMrecRaise width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
                exceptionId expression (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            have hpB : ¬ (shapeEqHOL (shapeOfHOLExact value) shape = true ∧
                sizeOfShapeWithContextHOL (bstHOL s).structs
                  (shapeOfHOLExact value) ≤ 32) := by
              intro h
              exact hp ⟨(shapeEqHOL_eq_true _ _).mp h.1,
                by simpa [bstHOL_structs] using h.2⟩
            simp only [bstHOL_eshapes, hl, hv]
            rw [ite_eq_right hpB]

theorem evalForward_store {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.store destination source : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_store] at hEval
  rw [evalExact_bstate_classical s destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecStore width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hd]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExact_bstate_classical s source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                  rw [evalTree,
                    @holMrecStore width ‹NeZero width›
                      (HolFfiOutcome ⊕ List (BitVec 8))
                      destination source (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hd, hs]
              | some value =>
                  simp only [hd, hs] at hEval
                  cases hm : @panMemStoresHOL width ‹NeZero width› address
                      (flattenHOL value) s.memaddrs
                      (fun a => Classical.propDecidable (s.memaddrs a)) s.memory with
                  | none =>
                      simp only [hm] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                      rw [evalTree,
                        @holMrecStore width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs, hm, panMemStores_bst]
                  | some memory =>
                      simp only [hm] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s none
                        { s with memory := memory } ?_ rfl
                      rw [evalTree]
                      conv_rhs => rw [bstHOL_setMemory]
                      rw [@holMrecStore width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs, hm, panMemStores_bst]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStore width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStore width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]

theorem evalForward_store32 {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.store32 destination source : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_store32] at hEval
  rw [evalExact_bstate_classical s destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecStore32 width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hd]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExact_bstate_classical s source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                  rw [evalTree,
                    @holMrecStore32 width ‹NeZero width›
                      (HolFfiOutcome ⊕ List (BitVec 8))
                      destination source (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hd, hs]
              | some value =>
                  simp only [hd, hs] at hEval
                  cases value with
                  | val v2 =>
                      cases v2 with
                      | word bits =>
                          dsimp only at hEval
                          cases hm : @panMemStore32HOL width ‹NeZero width› s.memory
                              s.memaddrs
                              (fun a => Classical.propDecidable (s.memaddrs a))
                              s.be address (BitVec.ofNat 32 bits.toNat) with
                          | none =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                              rw [evalTree,
                                @holMrecStore32 width ‹NeZero width›
                                  (HolFfiOutcome ⊕ List (BitVec 8))
                                  destination source (bstHOL s)
                                  (fun a => Classical.propDecidable
                                    ((bstHOL s).memaddrs a))]
                              simp only [hd, hs, hm, panMemStore32_bst]
                          | some memory =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine evalForward_from_tree_ret _ s none
                                { s with memory := memory } ?_ rfl
                              rw [evalTree]
                              conv_rhs => rw [bstHOL_setMemory]
                              rw [@holMrecStore32 width ‹NeZero width›
                                  (HolFfiOutcome ⊕ List (BitVec 8))
                                  destination source (bstHOL s)
                                  (fun a => Classical.propDecidable
                                    ((bstHOL s).memaddrs a))]
                              simp only [hd, hs, hm, panMemStore32_bst]
                  | rStruct fields =>
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                      rw [evalTree,
                        @holMrecStore32 width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs]
                  | nStruct name fields =>
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                      rw [evalTree,
                        @holMrecStore32 width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStore32 width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStore32 width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]

theorem evalForward_storeByte {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (destination source : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.storeByte destination source : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_storeByte] at hEval
  rw [evalExact_bstate_classical s destination] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) destination with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
      rw [evalTree,
        @holMrecStoreByte width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
      simp only [hd]
  | some d =>
      cases d with
      | val v =>
          cases v with
          | word address =>
              rw [evalExact_bstate_classical s source] at hEval
              cases hs : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) source with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                  rw [evalTree,
                    @holMrecStoreByte width ‹NeZero width›
                      (HolFfiOutcome ⊕ List (BitVec 8))
                      destination source (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hd, hs]
              | some value =>
                  simp only [hd, hs] at hEval
                  cases value with
                  | val v2 =>
                      cases v2 with
                      | word bits =>
                          dsimp only at hEval
                          cases hm : @panMemStoreByteWord8HOL width ‹NeZero width›
                              s.memory s.memaddrs
                              (fun a => Classical.propDecidable (s.memaddrs a))
                              s.be address (BitVec.ofNat 8 bits.toNat) with
                          | none =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                              rw [evalTree,
                                @holMrecStoreByte width ‹NeZero width›
                                  (HolFfiOutcome ⊕ List (BitVec 8))
                                  destination source (bstHOL s)
                                  (fun a => Classical.propDecidable
                                    ((bstHOL s).memaddrs a))]
                              simp only [hd, hs, hm, panMemStoreByte_bst]
                          | some memory =>
                              simp only [hm] at hEval
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              refine evalForward_from_tree_ret _ s none
                                { s with memory := memory } ?_ rfl
                              rw [evalTree]
                              conv_rhs => rw [bstHOL_setMemory]
                              rw [@holMrecStoreByte width ‹NeZero width›
                                  (HolFfiOutcome ⊕ List (BitVec 8))
                                  destination source (bstHOL s)
                                  (fun a => Classical.propDecidable
                                    ((bstHOL s).memaddrs a))]
                              simp only [hd, hs, hm, panMemStoreByte_bst]
                  | rStruct fields =>
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                      rw [evalTree,
                        @holMrecStoreByte width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs]
                  | nStruct name fields =>
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
                      rw [evalTree,
                        @holMrecStoreByte width ‹NeZero width›
                          (HolFfiOutcome ⊕ List (BitVec 8))
                          destination source (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hd, hs]
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStoreByte width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          refine evalForward_from_tree_ret _ s (some .error) s ?_ rfl
          rw [evalTree,
            @holMrecStoreByte width ‹NeZero width› (HolFfiOutcome ⊕ List (BitVec 8))
              destination source (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
          simp only [hd]

theorem evalForward_dec {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (name : MlS) (shape : ShapeHOL) (initializer : ExpHOL width) (body : ProgHOL width)
    (s : PanSemStateFiniteExact width σ)
    (ih : ∀ value : ValueHOL width,
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun a => Classical.propDecidable (s.memaddrs a)) initializer = some value ∧
        shape = shapeOfHOLExact value →
      EvalForwardSpec (width := width) (σ := σ) body
        ({ s with locals := s.locals.update (name, value) } :
          PanSemStateFiniteExact width σ)) :
    EvalForwardSpec (width := width) (σ := σ)
      (.dec name shape initializer body : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_dec_total] at hEval
  dsimp only at hEval
  rw [evalExact_bstate_classical s initializer] at hEval
  cases hinit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) initializer with
  | none =>
      simp only [hinit] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      have hTree : evalTree (.dec name shape initializer body) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [evalTree,
          @holMrecDec width ‹NeZero width› name shape initializer body (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hinit]
      exact TreeForward_of_ret hTree rfl
  | some value =>
      simp only [hinit] at hEval
      cases hs : shapeEqHOL shape (shapeOfHOLExact value) with
      | false =>
          have hs' : shapeEqHOL (shapeOfHOLExact value) shape = false := by
            rw [shapeEqHOL_comm', hs]
          simp only [hs, Bool.false_eq_true, ite_false] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          have hTree : evalTree (.dec name shape initializer body) (bstHOL s) =
              ret (.inr (some .error, bstHOL s)) := by
            rw [evalTree,
              @holMrecDec width ‹NeZero width› name shape initializer body (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hinit, hs', Bool.false_eq_true, ite_false]
          exact TreeForward_of_ret hTree rfl
      | true =>
          simp only [hs, ite_true] at hEval
          try dsimp only at hEval
          obtain ⟨resB, tB, hbody⟩ :
              ∃ (resB : Option (PanSemResultExact width))
                (tB : PanSemStateFiniteExact width σ),
                evaluateHOLFiniteState (setVarHOLFinite name value s) body =
                  (resB, tB) := ⟨_, _, Prod.mk.eta.symm⟩
          rw [show evaluateHOLFiniteState (setVarHOLFinite name value s) body =
              (resB, tB) from hbody] at hEval
          try dsimp only at hEval
          have hresEq : resB = res := (Prod.mk.inj hEval).1
          have htEq : ({ tB with
              locals := HolFiniteMapExact.resVarEq tB.locals
                (name, s.locals.lookup name) } : PanSemStateFiniteExact width σ) = t :=
            (Prod.mk.inj hEval).2
          have hntB : resB ≠ some .timeOut := by
            intro hto
            apply hnt
            rw [← hresEq, hto]
          have hInitEx : @evalHOLExact width σ ‹NeZero width› s.toExact
              (fun a => Classical.propDecidable (s.memaddrs a)) initializer = some value := by
            rw [evalExact_bstate_classical]
            exact hinit
          have hShape : shape = shapeOfHOLExact value :=
            (shapeEqHOL_eq_true shape (shapeOfHOLExact value)).mp hs
          have hBodyState :
              ({ s with locals := s.locals.update (name, value) } :
                PanSemStateFiniteExact width σ) = setVarHOLFinite name value s := rfl
          have hSpecB := ih value ⟨hInitEx, hShape⟩ resB tB hbody hntB
          have hTB : TreeForward s
              (evalTree body (setVarBState name value (bstHOL s))) resB tB := by
            rw [← bstHOL_setVar, ← hBodyState]
            exact hSpecB
          have hOra : tB.ffi.oracle = s.ffi.oracle := by
            have ho := evalOraclePreserved body (setVarHOLFinite name value s)
              resB tB hbody
            simpa [setVarHOLFinite] using ho
          let K : PanItreePayload width → HolPtree width := fun a =>
            ret (.inr (match a with
              | .inl _ => (some .error, bstHOL s)
              | .inr (result, state') =>
                  (result, { state' with
                    locals := PanSemStateFiniteExact.resVarHOLFinite state'.locals
                      (name, (bstHOL s).locals.lookup name) })))
          have hKPayload :
              ({ bstHOL tB with
                locals := PanSemStateFiniteExact.resVarHOLFinite (bstHOL tB).locals
                  (name, (bstHOL s).locals.lookup name) } :
                PanBStateFiniteExact width) = bstHOL t := by
            rw [← htEq, bstHOL_resVar]
            rfl
          have hKTree : K (.inr (resB, bstHOL tB)) =
              ret (.inr (res, bstHOL t)) := by
            simp only [K, hKPayload]
            rw [hresEq]
          have hKTF : TreeForward tB (K (.inr (resB, bstHOL tB))) res t :=
            TreeForward_of_ret hKTree (by rw [← htEq])
          have hTreeEq : evalTree (.dec name shape initializer body) (bstHOL s) =
              tau (holBind (evalTree body (setVarBState name value (bstHOL s))) K) := by
            rw [evalTree,
              @holMrecDec width ‹NeZero width› name shape initializer body (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hinit, shapeEqHOL_comm', hs]
            rw [← bstHOL_setVar]
            rfl
          rw [hTreeEq]
          exact TreeForward_tau (TreeForward_bind hTB hOra hKTF)

theorem evalForward_ite {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (guard : ExpHOL width) (thenBranch elseBranch : ProgHOL width)
    (s : PanSemStateFiniteExact width σ)
    (ih : ∀ (v1 : ValueHOL width) (v6 : HolWordLab width) (w : BitVec width),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun a => Classical.propDecidable (s.memaddrs a)) guard = some v1 ∧
        v1 = .val v6 ∧ v6 = .word w →
      EvalForwardSpec (width := width) (σ := σ)
        (if w ≠ 0 then thenBranch else elseBranch) s) :
    EvalForwardSpec (width := width) (σ := σ)
      (.ite guard thenBranch elseBranch : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_ite] at hEval
  rw [evalExact_bstate_classical s guard] at hEval
  cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
  | none =>
      simp only [hg] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      have hTree : evalTree (.ite guard thenBranch elseBranch) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [evalTree,
          @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hg]
      exact TreeForward_of_ret hTree rfl
  | some value =>
      cases value with
      | val wordValue =>
          cases wordValue with
          | word w =>
              simp only [hg] at hEval
              have hEvalEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                  (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                    some (.val (.word w)) := by
                rw [evalExact_bstate_classical]
                exact hg
              have hSpecW := ih (.val (.word w)) (.word w) w ⟨hEvalEx, rfl, rfl⟩
              by_cases hw : w = 0
              · have hEval' : evaluateHOLFiniteState s elseBranch = (res, t) := by
                  rw [ite_eq_left hw] at hEval
                  exact hEval
                have hSpec : EvalForwardSpec (width := width) (σ := σ) elseBranch s := by
                  have hnot : ¬ (w ≠ 0) := by
                    intro hne
                    exact hne hw
                  rw [ite_eq_right hnot] at hSpecW
                  exact hSpecW
                have hTB : TreeForward s (evalTree elseBranch (bstHOL s)) res t :=
                  hSpec res t hEval' hnt
                have hOra := evalOraclePreserved elseBranch s res t hEval'
                let K : PanItreePayload width → HolPtree width := fun a =>
                  ret (.inr (match a with
                    | .inl _ => (some .error, bstHOL s)
                    | .inr answer => answer))
                have hKTree : K (.inr (res, bstHOL t)) =
                    ret (.inr (res, bstHOL t)) := rfl
                have hKTF : TreeForward t (K (.inr (res, bstHOL t))) res t :=
                  TreeForward_of_ret hKTree rfl
                have hTreeEq : evalTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                    tau (holBind (evalTree elseBranch (bstHOL s)) K) := by
                  rw [evalTree,
                    @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hg]
                  have hnot : ¬ (w ≠ 0) := by
                    intro hne
                    exact hne hw
                  rw [ite_eq_right hnot]
                  rfl
                rw [hTreeEq]
                exact TreeForward_tau (TreeForward_bind hTB hOra hKTF)
              · have hEval' : evaluateHOLFiniteState s thenBranch = (res, t) := by
                  rw [ite_eq_right hw] at hEval
                  exact hEval
                have hSpec : EvalForwardSpec (width := width) (σ := σ) thenBranch s := by
                  rw [ite_eq_left hw] at hSpecW
                  exact hSpecW
                have hTB : TreeForward s (evalTree thenBranch (bstHOL s)) res t :=
                  hSpec res t hEval' hnt
                have hOra := evalOraclePreserved thenBranch s res t hEval'
                let K : PanItreePayload width → HolPtree width := fun a =>
                  ret (.inr (match a with
                    | .inl _ => (some .error, bstHOL s)
                    | .inr answer => answer))
                have hKTree : K (.inr (res, bstHOL t)) =
                    ret (.inr (res, bstHOL t)) := rfl
                have hKTF : TreeForward t (K (.inr (res, bstHOL t))) res t :=
                  TreeForward_of_ret hKTree rfl
                have hTreeEq : evalTree (.ite guard thenBranch elseBranch) (bstHOL s) =
                    tau (holBind (evalTree thenBranch (bstHOL s)) K) := by
                  rw [evalTree,
                    @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hg]
                  rw [ite_eq_left hw]
                  rfl
                rw [hTreeEq]
                exact TreeForward_tau (TreeForward_bind hTB hOra hKTF)
      | rStruct fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          have hTree : evalTree (.ite guard thenBranch elseBranch) (bstHOL s) =
              ret (.inr (some .error, bstHOL s)) := by
            rw [evalTree,
              @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hg]
          exact TreeForward_of_ret hTree rfl
      | nStruct name fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          have hTree : evalTree (.ite guard thenBranch elseBranch) (bstHOL s) =
              ret (.inr (some .error, bstHOL s)) := by
            rw [evalTree,
              @holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hg]
          exact TreeForward_of_ret hTree rfl

theorem evalForward_seq {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (first second : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (ihFirst : EvalForwardSpec (width := width) (σ := σ) first s)
    (ihSecond : ∀ (res : Option (PanSemResultExact width))
        (s1 : PanSemStateFiniteExact width σ),
      (res, s1) = evaluateHOLFiniteState s first ∧ res = none →
      EvalForwardSpec (width := width) (σ := σ) second s1) :
    EvalForwardSpec (width := width) (σ := σ)
      (.seq first second : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [evaluateHOLFiniteState_seq_line780] at hEval
  dsimp only at hEval
  let K2 : PanItreePayload width → HolPtree width := fun a' =>
    ret (.inr (match a' with
      | .inl _ => (some .error, bstHOL s)
      | .inr answer => answer))
  let K : PanItreePayload width → HolPtree width := fun a =>
    match a with
    | .inl _ => ret (.inr (some .error, bstHOL s))
    | .inr (result, state') =>
        match result with
        | none => tau (holBind (evalTree second state') K2)
        | some result => ret (.inr (some result, state'))
  cases hFirst : evaluateHOLFiniteState s first with
  | mk res1 t1 =>
      rw [hFirst] at hEval
      dsimp only at hEval
      cases res1 with
      | none =>
          have hTB1 : TreeForward s (evalTree first (bstHOL s)) none t1 :=
            ihFirst none t1 hFirst (by
              intro h
              cases h)
          have hOra1 := evalOraclePreserved first s none t1 hFirst
          have hSpec2 := ihSecond none t1 ⟨hFirst.symm, rfl⟩ res t hEval hnt
          have hTB2 : TreeForward t1 (evalTree second (bstHOL t1)) res t := hSpec2
          have hOra2 := evalOraclePreserved second t1 res t hEval
          have hK2Tree : K2 (.inr (res, bstHOL t)) =
              ret (.inr (res, bstHOL t)) := rfl
          have hK2TF : TreeForward t (K2 (.inr (res, bstHOL t))) res t :=
            TreeForward_of_ret hK2Tree rfl
          have hBind2 : TreeForward t1 (holBind (evalTree second (bstHOL t1)) K2) res t :=
            TreeForward_bind hTB2 hOra2 hK2TF
          have hKTF : TreeForward t1 (K (.inr (none, bstHOL t1))) res t := by
            exact TreeForward_tau hBind2
          have hBind1 : TreeForward s (holBind (evalTree first (bstHOL s)) K) res t :=
            TreeForward_bind hTB1 hOra1 hKTF
          have hTreeEq : evalTree (.seq first second) (bstHOL s) =
              tau (holBind (evalTree first (bstHOL s)) K) := by
            rw [evalTree, @holMrecSeq width ‹NeZero width› first second (bstHOL s)]
            rfl
          rw [hTreeEq]
          exact TreeForward_tau hBind1
      | some r =>
          have hEq := Prod.mk.inj hEval
          have hnt1 : some r ≠ some .timeOut := by
            intro h
            apply hnt
            rw [← hEq.1]
            exact h
          have hTB1 : TreeForward s (evalTree first (bstHOL s)) (some r) t1 :=
            ihFirst (some r) t1 hFirst hnt1
          have hOra1 := evalOraclePreserved first s (some r) t1 hFirst
          have hKTF : TreeForward t1 (K (.inr (some r, bstHOL t1))) (some r) t1 := by
            exact TreeForward_of_ret rfl rfl
          have hBind1 : TreeForward s (holBind (evalTree first (bstHOL s)) K)
              (some r) t1 :=
            TreeForward_bind hTB1 hOra1 hKTF
          have hTreeEq : evalTree (.seq first second) (bstHOL s) =
              tau (holBind (evalTree first (bstHOL s)) K) := by
            rw [evalTree, @holMrecSeq width ‹NeZero width› first second (bstHOL s)]
            rfl
          have hres : res = some r := hEq.1.symm
          have ht : t = t1 := hEq.2.symm
          rw [hres, ht, hTreeEq]
          exact TreeForward_tau hBind1

theorem evalForward_while {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (guard : ExpHOL width) (body : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (ihContinue : ∀ (v2 : ValueHOL width) (v11 : HolWordLab width) (w : BitVec width)
        (resBody : Option (PanSemResultExact width))
        (tBody : PanSemStateFiniteExact width σ)
        (v1 : PanSemResultExact width),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun address => Classical.propDecidable (s.memaddrs address)) guard = some v2 ∧
        v2 = .val v11 ∧ v11 = .word w ∧ w ≠ 0 ∧ s.clock ≠ 0 ∧
        (resBody, tBody) =
          evaluateHOLFiniteState s.decClockHOLFinite body ∧
        resBody = some v1 ∧ v1 = .continue →
      EvalForwardSpec (width := width) (σ := σ)
        (.while guard body : ProgHOL width) tBody)
    (ihNone : ∀ (v2 : ValueHOL width) (v11 : HolWordLab width) (w : BitVec width)
        (resBody : Option (PanSemResultExact width))
        (tBody : PanSemStateFiniteExact width σ),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun address => Classical.propDecidable (s.memaddrs address)) guard = some v2 ∧
        v2 = .val v11 ∧ v11 = .word w ∧ w ≠ 0 ∧ s.clock ≠ 0 ∧
        (resBody, tBody) =
          evaluateHOLFiniteState s.decClockHOLFinite body ∧
        resBody = none →
      EvalForwardSpec (width := width) (σ := σ)
        (.while guard body : ProgHOL width) tBody)
    (ihBody : ∀ (v2 : ValueHOL width) (v11 : HolWordLab width) (w : BitVec width),
      @evalHOLExact width σ ‹NeZero width› s.toExact
          (fun address => Classical.propDecidable (s.memaddrs address)) guard = some v2 ∧
        v2 = .val v11 ∧ v11 = .word w ∧ w ≠ 0 ∧ s.clock ≠ 0 →
      EvalForwardSpec (width := width) (σ := σ)
        (body : ProgHOL width) s.decClockHOLFinite) :
    EvalForwardSpec (width := width) (σ := σ)
      (.while guard body : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_while_fixClockRewrite] at hEval
  simp only [evalHOLFinite_eq_toExact] at hEval
  rw [evalExact_bstate_classical s guard] at hEval
  cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
  | none =>
      simp only [hg] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      have hTree : evalTree (.while guard body) (bstHOL s) =
          ret (.inr (some .error, bstHOL s)) := by
        rw [evalTree,
          @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
        simp only [hg]
      exact TreeForward_of_ret hTree rfl
  | some v =>
      cases v with
      | val wv =>
          cases wv with
          | word value =>
              by_cases hz : value = 0
              · simp only [hg] at hEval
                rw [ite_eq_right (by simp [hz])] at hEval
                have hres := (Prod.mk.inj hEval).1
                have ht := (Prod.mk.inj hEval).2
                subst hres
                rw [← ht]
                have hTree : evalTree (.while guard body) (bstHOL s) =
                    ret (.inr (none, bstHOL s)) := by
                  rw [evalTree,
                    @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                  simp only [hg]
                  rw [ite_eq_left hz]
                exact TreeForward_of_ret hTree rfl
              · have hne : value ≠ 0 := hz
                have hgEx : @evalHOLExact width σ ‹NeZero width› s.toExact
                    (fun a => Classical.propDecidable (s.memaddrs a)) guard =
                      some (.val (.word value)) := by
                  rw [evalExact_bstate_classical]
                  exact hg
                simp only [hg] at hEval
                rw [ite_eq_left hne] at hEval
                by_cases hclock : s.clock = 0
                · rw [ite_eq_left hclock] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  exact absurd hres.symm hnt
                · rw [ite_eq_right hclock] at hEval
                  cases hBody : evaluateHOLFiniteState s.decClockHOLFinite body with
                  | mk resB tB =>
                      rw [hBody] at hEval
                      dsimp only at hEval
                      let K : PanItreePayload width → HolPtree width := fun a =>
                        match a with
                        | .inl _ => ret (.inr (some .error, bstHOL s))
                        | .inr (result, state') =>
                            match result with
                            | none => tau (evalTree (.while guard body) state')
                            | some .break => ret (.inr (none, state'))
                            | some .continue => tau (evalTree (.while guard body) state')
                            | _ => ret (.inr (result, state'))
                      have hTreeEq : evalTree (.while guard body) (bstHOL s) =
                          tau (holBind (evalTree body (bstHOL s)) K) := by
                        rw [evalTree,
                          @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                        simp only [hg]
                        rw [ite_eq_right hne]
                        rfl
                      cases resB with
                      | none =>
                          have hntB : (none : Option (PanSemResultExact width)) ≠
                              some .timeOut := by
                            intro h
                            cases h
                          have hBodyTF : TreeForward s.decClockHOLFinite
                              (evalTree body (bstHOL s)) none tB :=
                            ihBody (.val (.word value)) (.word value) value
                              ⟨hgEx, rfl, rfl, hne, hclock⟩ none tB hBody hntB
                          have hOraBody := evalOraclePreserved body
                            s.decClockHOLFinite none tB hBody
                          have hSpecWhile := ihNone (.val (.word value)) (.word value)
                            value none tB ⟨hgEx, rfl, rfl, hne, hclock, hBody.symm, rfl⟩
                          have hTBWhile : TreeForward tB
                              (evalTree (.while guard body) (bstHOL tB)) res t :=
                            hSpecWhile res t hEval hnt
                          have hKTF : TreeForward tB (K (.inr (none, bstHOL tB))) res t :=
                            TreeForward_tau hTBWhile
                          have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                          rw [hTreeEq]
                          exact TreeForward_tau hBind
                      | some result =>
                          cases result with
                          | «continue» =>
                              have hntB : (some .continue : Option (PanSemResultExact width)) ≠
                                  some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s)) (some .continue) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩ (some .continue) tB hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite (some .continue) tB hBody
                              have hSpecWhile := ihContinue (.val (.word value))
                                (.word value) value (some .continue) tB .continue
                                ⟨hgEx, rfl, rfl, hne, hclock, hBody.symm, rfl, rfl⟩
                              have hTBWhile : TreeForward tB
                                  (evalTree (.while guard body) (bstHOL tB)) res t :=
                                hSpecWhile res t hEval hnt
                              have hKTF : TreeForward tB
                                  (K (.inr (some .continue, bstHOL tB))) res t :=
                                TreeForward_tau hTBWhile
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              rw [hTreeEq]
                              exact TreeForward_tau hBind
                          | «break» =>
                              have hntB : (some .break : Option (PanSemResultExact width)) ≠
                                  some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s)) (some .break) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩ (some .break) tB hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite (some .break) tB hBody
                              have hKTF : TreeForward tB
                                  (K (.inr (some .break, bstHOL tB))) none tB :=
                                TreeForward_of_ret rfl rfl
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              have hEq := Prod.mk.inj hEval
                              have hres : res = none := hEq.1.symm
                              have ht : t = tB := hEq.2.symm
                              rw [hres, ht, hTreeEq]
                              exact TreeForward_tau hBind
                          | timeOut =>
                              have hEq := Prod.mk.inj hEval
                              have hbad : res = some .timeOut := hEq.1.symm
                              exact absurd hbad hnt
                          | error =>
                              have hntB : (some .error : Option (PanSemResultExact width)) ≠
                                  some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s)) (some .error) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩ (some .error) tB hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite (some .error) tB hBody
                              have hKTF : TreeForward tB
                                  (K (.inr (some .error, bstHOL tB))) (some .error) tB :=
                                TreeForward_of_ret rfl rfl
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              have hEq := Prod.mk.inj hEval
                              have hres : res = some .error := hEq.1.symm
                              have ht : t = tB := hEq.2.symm
                              rw [hres, ht, hTreeEq]
                              exact TreeForward_tau hBind
                          | returned value' =>
                              have hntB : (some (.returned value') :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s)) (some (.returned value')) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩
                                  (some (.returned value')) tB hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite (some (.returned value')) tB hBody
                              have hKTF : TreeForward tB
                                  (K (.inr (some (.returned value'), bstHOL tB)))
                                  (some (.returned value')) tB :=
                                TreeForward_of_ret rfl rfl
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              have hEq := Prod.mk.inj hEval
                              have hres : res = some (.returned value') := hEq.1.symm
                              have ht : t = tB := hEq.2.symm
                              rw [hres, ht, hTreeEq]
                              exact TreeForward_tau hBind
                          | exception exceptionId exceptionValue =>
                              have hntB : (some (.exception exceptionId exceptionValue) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s))
                                  (some (.exception exceptionId exceptionValue)) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩
                                  (some (.exception exceptionId exceptionValue)) tB hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite
                                (some (.exception exceptionId exceptionValue)) tB hBody
                              have hKTF : TreeForward tB
                                  (K (.inr (some (.exception exceptionId exceptionValue),
                                    bstHOL tB)))
                                  (some (.exception exceptionId exceptionValue)) tB :=
                                TreeForward_of_ret rfl rfl
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              have hEq := Prod.mk.inj hEval
                              have hres : res = some (.exception exceptionId exceptionValue) :=
                                hEq.1.symm
                              have ht : t = tB := hEq.2.symm
                              rw [hres, ht, hTreeEq]
                              exact TreeForward_tau hBind
                          | finalFfi event =>
                              have hntB : (some (.finalFfi event) :
                                  Option (PanSemResultExact width)) ≠ some .timeOut := by
                                intro h
                                cases h
                              have hBodyTF : TreeForward s.decClockHOLFinite
                                  (evalTree body (bstHOL s)) (some (.finalFfi event)) tB :=
                                ihBody (.val (.word value)) (.word value) value
                                  ⟨hgEx, rfl, rfl, hne, hclock⟩ (some (.finalFfi event)) tB
                                  hBody hntB
                              have hOraBody := evalOraclePreserved body
                                s.decClockHOLFinite (some (.finalFfi event)) tB hBody
                              have hKTF : TreeForward tB
                                  (K (.inr (some (.finalFfi event), bstHOL tB)))
                                  (some (.finalFfi event)) tB :=
                                TreeForward_of_ret rfl rfl
                              have hBind := TreeForward_bind hBodyTF hOraBody hKTF
                              have hEq := Prod.mk.inj hEval
                              have hres : res = some (.finalFfi event) := hEq.1.symm
                              have ht : t = tB := hEq.2.symm
                              rw [hres, ht, hTreeEq]
                              exact TreeForward_tau hBind
      | rStruct fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          have hTree : evalTree (.while guard body) (bstHOL s) =
              ret (.inr (some .error, bstHOL s)) := by
            rw [evalTree,
              @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hg]
          exact TreeForward_of_ret hTree rfl
      | nStruct name fields =>
          simp only [hg] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          have hTree : evalTree (.while guard body) (bstHOL s) =
              ret (.inr (some .error, bstHOL s)) := by
            rw [evalTree,
              @holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
            simp only [hg]
          exact TreeForward_of_ret hTree rfl

theorem evalForward_shMemStore {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (operation : OpSize) (address value : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.shMemStore operation address value : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  let shmName : HolFfiName := HolFfiName.sharedMem HolShmemOp.mappedWrite
  have hne : HolFfiName.sharedMem HolShmemOp.mappedWrite ≠
      .extCall (MlString.implode []) := by
    intro h
    cases h
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemStore_total] at hEval
  dsimp only at hEval
  rw [evalExact_bstate_classical s address, evalExact_bstate_classical s value] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      rw [evalTree,
        @holMrecShMemStore width ‹NeZero width› operation address value (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
      simp only [hd]
      exact TreeForward_of_ret rfl rfl
  | some dv =>
      cases dv with
      | val wv =>
          cases wv with
          | word addr =>
              cases hs : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) value with
              | none =>
                  simp only [hd, hs] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  rw [evalTree,
                    @holMrecShMemStore width ‹NeZero width› operation address value (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                      (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                  simp only [hd, hs]
                  exact TreeForward_of_ret rfl rfl
              | some sv =>
                  cases sv with
                  | val wv2 =>
                      cases wv2 with
                      | word bytes =>
                          simp only [hd, hs] at hEval
                          try dsimp only at hEval
                          have hres0 := (Prod.mk.inj hEval).1
                          have ht0 := (Prod.mk.inj hEval).2
                          rw [evalTree,
                            @holMrecShMemStore width ‹NeZero width› operation address value
                              (bstHOL s)
                              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                              (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                          simp only [hd, hs]
                          by_cases hnb : nbOpHOL operation = 0
                          · rw [ite_eq_left hnb]
                            have hcfg : (BitVec.ofNat 8 (nbOpHOL operation) : BitVec 8) = 0 := by
                              rw [hnb]
                              decide
                            by_cases hm : s.shMemaddrs addr
                            · have hmB : (bstHOL s).shMemaddrs addr := by
                                rw [bstHOL_shMemaddrs]
                                exact hm
                              rw [ite_eq_left hmB]
                              have hmE : s.toExact.shMemaddrs addr := hm
                              cases hor : s.ffi.oracle (.sharedMem HolShmemOp.mappedWrite)
                                  s.ffi.ffiState [0]
                                  (HolByte.wordToBytes bytes false ++
                                    HolByte.wordToBytes addr false) with
                              | ret fs' ws' =>
                                  by_cases hlen : ws'.length =
                                      (HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false).length
                                  · let hnewFfi : HolFfiState σ := { s.ffi with
                                      ffiState := fs',
                                      ioEvents := s.ffi.ioEvents ++
                                        [{
                                        name := shmName,
                                              
                                           configuration := [0],
                                           bytes := (HolByte.wordToBytes bytes false ++
                                             HolByte.wordToBytes addr false).zip ws' }] }
                                    have hcall : callFFIHOL s.ffi
                                        (.sharedMem HolShmemOp.mappedWrite) [0]
                                        (HolByte.wordToBytes bytes false ++
                                          HolByte.wordToBytes addr false) =
                                        .ret hnewFfi ws' := by
                                      unfold callFFIHOL
                                      rw [ite_eq_right hne]
                                      simp only [hor, hlen, ite_true, hnewFfi, shmName]
                                    have hout' : shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation) =
                                        (none, { s.toExact with ffi := hnewFfi }) := by
                                      unfold shMemStoreHOLExact
                                      rw [ite_eq_left hnb]
                                      rw [ite_eq_left hmE]
                                      rw [hcfg]
                                      simp only [panWordToBytesHOL_eq_holByte]
                                      rw [hcall]
                                    have hresD : res = none := by
                                      have h := congrArg Prod.fst hout'
                                      exact hres0.symm.trans h
                                    have htSnd := congrArg Prod.snd hout'
                                    have hdes : (shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation)).2 =
                                        ({ s with ffi := hnewFfi } :
                                          PanSemStateFiniteExact width σ).toExact := by
                                      rw [htSnd]
                                    have htEq : t = { s with ffi := hnewFfi } :=
                                      finite_eq_of_ofExact_eq _ _ _ _ ht0 hdes
                                    have hbst : bstHOL t = bstHOL s := by
                                      rw [htEq]
                                      rfl
                                    have hFst1 : evalFst t = (s.ffi.oracle, fs') := by
                                      simp [evalFst, htEq, hnewFfi]
                                    have hIo1 : t.ffi.ioEvents = s.ffi.ioEvents ++
                                        [{
                                        name := shmName,
                                           configuration := [0],
                                           bytes := (HolByte.wordToBytes bytes false ++
                                             HolByte.wordToBytes addr false).zip ws' }] := by
                                      simp [htEq, hnewFfi]
                                    refine TreeForward_vis_ret
                                      (name := shmName)
                                      (conf := [0])
                                      (ws := HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false)
                                      (fs' := fs') (s1 := t) hor hlen.symm hFst1 hIo1 ?_
                                    simp only [hlen, ite_true, holMrec_simps_ret]
                                    rw [hresD, ← hbst]
                                    exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                                  · have hcall : callFFIHOL s.ffi
                                        (.sharedMem HolShmemOp.mappedWrite) [0]
                                        (HolByte.wordToBytes bytes false ++
                                          HolByte.wordToBytes addr false) =
                                        .final {
                                        name := shmName,
                                            
                                          configuration := [0],
                                          bytes := HolByte.wordToBytes bytes false ++
                                            HolByte.wordToBytes addr false,
                                          outcome := HolFfiOutcome.failed } := by
                                      unfold callFFIHOL
                                      rw [ite_eq_right hne]
                                      simp only [hor, hlen, ite_false, shmName]
                                    have hout' : shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation) =
                                        (some (.finalFfi {
                                        name := shmName,
                                            
                                          configuration := [0],
                                          bytes := HolByte.wordToBytes bytes false ++
                                            HolByte.wordToBytes addr false,
                                          outcome := HolFfiOutcome.failed }),
                                          s.toExact) := by
                                      unfold shMemStoreHOLExact
                                      rw [ite_eq_left hnb]
                                      rw [ite_eq_left hmE]
                                      rw [hcfg]
                                      simp only [panWordToBytesHOL_eq_holByte]
                                      rw [hcall]
                                    have hresD : res = some (.finalFfi {
                                        name := shmName,
                                        configuration := [0],
                                        bytes := HolByte.wordToBytes bytes false ++
                                          HolByte.wordToBytes addr false,
                                        outcome := HolFfiOutcome.failed }) := by
                                      have h := congrArg Prod.fst hout'
                                      exact hres0.symm.trans h
                                    have htSnd := congrArg Prod.snd hout'
                                    have htEq : t = s :=
                                      finite_eq_of_ofExact_eq _ _ _ _
                                        ht0 htSnd
                                    have hlen' : (HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false).length ≠ ws'.length := by
                                      intro h
                                      exact hlen h.symm
                                    refine TreeForward_vis_fail
                                      (name := shmName)
                                      (conf := [0])
                                      (ws := HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false)
                                      (fs' := fs') hor hlen' ?_
                                    rw [hresD, htEq]
                                    simp only [holMrec_simps_ret]
                                    exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                              | final outcome =>
                                  have hcall : callFFIHOL s.ffi
                                      (.sharedMem HolShmemOp.mappedWrite) [0]
                                      (HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false) =
                                      .final {
                                        name := shmName,
                                          
                                        configuration := [0],
                                        bytes := HolByte.wordToBytes bytes false ++
                                          HolByte.wordToBytes addr false,
                                        outcome := outcome } := by
                                    unfold callFFIHOL
                                    rw [ite_eq_right hne]
                                    simp only [hor, shmName]
                                  have hout' : shMemStoreHOLExact s.toExact bytes addr
                                      (nbOpHOL operation) =
                                      (some (.finalFfi {
                                        name := shmName,
                                          
                                        configuration := [0],
                                        bytes := HolByte.wordToBytes bytes false ++
                                          HolByte.wordToBytes addr false,
                                        outcome := outcome }),
                                        s.toExact) := by
                                    unfold shMemStoreHOLExact
                                    rw [ite_eq_left hnb]
                                    rw [ite_eq_left hmE]
                                    rw [hcfg]
                                    simp only [panWordToBytesHOL_eq_holByte]
                                    rw [hcall]
                                  have hresD : res = some (.finalFfi {
                                      name := shmName,
                                      configuration := [0],
                                      bytes := HolByte.wordToBytes bytes false ++
                                        HolByte.wordToBytes addr false,
                                      outcome := outcome }) := by
                                    have h := congrArg Prod.fst hout'
                                    exact hres0.symm.trans h
                                  have htSnd := congrArg Prod.snd hout'
                                  have htEq : t = s :=
                                    finite_eq_of_ofExact_eq _ _ _ _ ht0 htSnd
                                  refine TreeForward_vis_final
                                    (name := shmName)
                                    (conf := [0])
                                    (ws := HolByte.wordToBytes bytes false ++
                                      HolByte.wordToBytes addr false)
                                    (outcome := outcome) hor ?_
                                  rw [hresD, htEq]
                                  simp only [holMrec_simps_ret]
                                  exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                            · have hmB : ¬ (bstHOL s).shMemaddrs addr := by
                                rw [bstHOL_shMemaddrs]
                                exact hm
                              rw [ite_eq_right hmB]
                              have hmE : ¬ s.toExact.shMemaddrs addr := hm
                              have hout' : shMemStoreHOLExact s.toExact bytes addr
                                  (nbOpHOL operation) = (some .error, s.toExact) := by
                                unfold shMemStoreHOLExact
                                rw [ite_eq_left hnb]
                                rw [ite_eq_right hmE]
                              have hresD : res = some .error := by
                                have h := congrArg Prod.fst hout'
                                exact hres0.symm.trans h
                              have htSnd := congrArg Prod.snd hout'
                              have htEq : t = s :=
                                finite_eq_of_ofExact_eq _ _ _ _ ht0 htSnd
                              rw [hresD, htEq]
                              exact TreeForward_of_ret rfl rfl
                          · rw [ite_eq_right hnb]
                            by_cases hm : s.shMemaddrs (panByteAlignHOL addr)
                            · have hmB : (bstHOL s).shMemaddrs (panByteAlignHOL addr) := by
                                rw [bstHOL_shMemaddrs]
                                exact hm
                              rw [ite_eq_left hmB]
                              have hmE : s.toExact.shMemaddrs (panByteAlignHOL addr) := hm
                              cases hor : s.ffi.oracle (.sharedMem HolShmemOp.mappedWrite)
                                  s.ffi.ffiState [BitVec.ofNat 8 (nbOpHOL operation)]
                                  (List.take (nbOpHOL operation)
                                      (HolByte.wordToBytes bytes false) ++
                                    HolByte.wordToBytes addr false) with
                              | ret fs' ws' =>
                                  by_cases hlen : ws'.length =
                                      (List.take (nbOpHOL operation)
                                          (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false).length
                                  · let hnewFfi : HolFfiState σ := { s.ffi with
                                      ffiState := fs',
                                      ioEvents := s.ffi.ioEvents ++
                                        [{
                                        name := shmName,
                                              
                                           configuration := [BitVec.ofNat 8
                                             (nbOpHOL operation)],
                                           bytes := (List.take (nbOpHOL operation)
                                               (HolByte.wordToBytes bytes false) ++
                                             HolByte.wordToBytes addr false).zip ws' }] }
                                    have hcall : callFFIHOL s.ffi
                                        (.sharedMem HolShmemOp.mappedWrite)
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        (List.take (nbOpHOL operation)
                                            (HolByte.wordToBytes bytes false) ++
                                          HolByte.wordToBytes addr false) =
                                        .ret hnewFfi ws' := by
                                      unfold callFFIHOL
                                      rw [ite_eq_right hne]
                                      simp only [hor, hlen, ite_true, hnewFfi, shmName]
                                    have hout' : shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation) =
                                        (none, { s.toExact with ffi := hnewFfi }) := by
                                      unfold shMemStoreHOLExact
                                      rw [ite_eq_right hnb]
                                      rw [ite_eq_left hmE]
                                      simp only [panWordToBytesHOL_eq_holByte]
                                      rw [hcall]
                                    have hresD : res = none := by
                                      have h := congrArg Prod.fst hout'
                                      exact hres0.symm.trans h
                                    have htSnd := congrArg Prod.snd hout'
                                    have hdes : (shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation)).2 =
                                        ({ s with ffi := hnewFfi } :
                                          PanSemStateFiniteExact width σ).toExact := by
                                      rw [htSnd]
                                    have htEq : t = { s with ffi := hnewFfi } :=
                                      finite_eq_of_ofExact_eq _ _ _ _ ht0 hdes
                                    have hbst : bstHOL t = bstHOL s := by
                                      rw [htEq]
                                      rfl
                                    have hFst1 : evalFst t = (s.ffi.oracle, fs') := by
                                      simp [evalFst, htEq, hnewFfi]
                                    have hIo1 : t.ffi.ioEvents = s.ffi.ioEvents ++
                                        [{
                                        name := shmName,
                                           configuration := [BitVec.ofNat 8
                                             (nbOpHOL operation)],
                                           bytes := (List.take (nbOpHOL operation)
                                               (HolByte.wordToBytes bytes false) ++
                                             HolByte.wordToBytes addr false).zip ws' }] := by
                                      simp [htEq, hnewFfi]
                                    refine TreeForward_vis_ret
                                      (name := shmName)
                                      (conf := [BitVec.ofNat 8 (nbOpHOL operation)])
                                      (ws := List.take (nbOpHOL operation)
                                          (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false)
                                      (fs' := fs') (s1 := t) hor hlen.symm hFst1 hIo1 ?_
                                    simp only [hlen, ite_true, holMrec_simps_ret]
                                    rw [hresD, ← hbst]
                                    exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                                  · have hcall : callFFIHOL s.ffi
                                        (.sharedMem HolShmemOp.mappedWrite)
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        (List.take (nbOpHOL operation)
                                            (HolByte.wordToBytes bytes false) ++
                                          HolByte.wordToBytes addr false) =
                                        .final {
                                        name := shmName,
                                            
                                          configuration := [BitVec.ofNat 8
                                            (nbOpHOL operation)],
                                          bytes := List.take (nbOpHOL operation)
                                              (HolByte.wordToBytes bytes false) ++
                                            HolByte.wordToBytes addr false,
                                          outcome := HolFfiOutcome.failed } := by
                                      unfold callFFIHOL
                                      rw [ite_eq_right hne]
                                      simp only [hor, hlen, ite_false, shmName]
                                    have hout' : shMemStoreHOLExact s.toExact bytes addr
                                        (nbOpHOL operation) =
                                        (some (.finalFfi {
                                        name := shmName,
                                            
                                          configuration := [BitVec.ofNat 8
                                            (nbOpHOL operation)],
                                          bytes := List.take (nbOpHOL operation)
                                              (HolByte.wordToBytes bytes false) ++
                                            HolByte.wordToBytes addr false,
                                          outcome := HolFfiOutcome.failed }),
                                          s.toExact) := by
                                      unfold shMemStoreHOLExact
                                      rw [ite_eq_right hnb]
                                      rw [ite_eq_left hmE]
                                      simp only [panWordToBytesHOL_eq_holByte]
                                      rw [hcall]
                                    have hresD : res = some (.finalFfi {
                                        name := shmName,
                                        configuration := [BitVec.ofNat 8 (nbOpHOL operation)],
                                        bytes := List.take (nbOpHOL operation)
                                            (HolByte.wordToBytes bytes false) ++
                                          HolByte.wordToBytes addr false,
                                        outcome := HolFfiOutcome.failed }) := by
                                      have h := congrArg Prod.fst hout'
                                      exact hres0.symm.trans h
                                    have htSnd := congrArg Prod.snd hout'
                                    have htEq : t = s :=
                                      finite_eq_of_ofExact_eq _ _ _ _ ht0 htSnd
                                    have hlen' : (List.take (nbOpHOL operation)
                                        (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false).length ≠ ws'.length := by
                                      intro h
                                      exact hlen h.symm
                                    refine TreeForward_vis_fail
                                      (name := shmName)
                                      (conf := [BitVec.ofNat 8 (nbOpHOL operation)])
                                      (ws := List.take (nbOpHOL operation)
                                          (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false)
                                      (fs' := fs') hor hlen' ?_
                                    rw [hresD, htEq]
                                    simp only [holMrec_simps_ret]
                                    exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                              | final outcome =>
                                  have hcall : callFFIHOL s.ffi
                                      (.sharedMem HolShmemOp.mappedWrite)
                                      [BitVec.ofNat 8 (nbOpHOL operation)]
                                      (List.take (nbOpHOL operation)
                                          (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false) =
                                      .final {
                                        name := shmName,
                                          
                                        configuration := [BitVec.ofNat 8
                                          (nbOpHOL operation)],
                                        bytes := List.take (nbOpHOL operation)
                                            (HolByte.wordToBytes bytes false) ++
                                          HolByte.wordToBytes addr false,
                                        outcome := outcome } := by
                                    unfold callFFIHOL
                                    rw [ite_eq_right hne]
                                    simp only [hor, shmName]
                                  have hout' : shMemStoreHOLExact s.toExact bytes addr
                                      (nbOpHOL operation) =
                                      (some (.finalFfi {
                                        name := shmName,
                                          
                                        configuration := [BitVec.ofNat 8
                                          (nbOpHOL operation)],
                                        bytes := List.take (nbOpHOL operation)
                                            (HolByte.wordToBytes bytes false) ++
                                          HolByte.wordToBytes addr false,
                                        outcome := outcome }),
                                        s.toExact) := by
                                    unfold shMemStoreHOLExact
                                    rw [ite_eq_right hnb]
                                    rw [ite_eq_left hmE]
                                    simp only [panWordToBytesHOL_eq_holByte]
                                    rw [hcall]
                                  have hresD : res = some (.finalFfi {
                                      name := shmName,
                                      configuration := [BitVec.ofNat 8 (nbOpHOL operation)],
                                      bytes := List.take (nbOpHOL operation)
                                          (HolByte.wordToBytes bytes false) ++
                                        HolByte.wordToBytes addr false,
                                      outcome := outcome }) := by
                                    have h := congrArg Prod.fst hout'
                                    exact hres0.symm.trans h
                                  have htSnd := congrArg Prod.snd hout'
                                  have htEq : t = s :=
                                    finite_eq_of_ofExact_eq _ _ _ _ ht0 htSnd
                                  refine TreeForward_vis_final
                                    (name := shmName)
                                    (conf := [BitVec.ofNat 8 (nbOpHOL operation)])
                                    (ws := List.take (nbOpHOL operation)
                                        (HolByte.wordToBytes bytes false) ++
                                      HolByte.wordToBytes addr false)
                                    (outcome := outcome) hor ?_
                                  rw [hresD, htEq]
                                  simp only [holMrec_simps_ret]
                                  exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                            · have hmB : ¬ (bstHOL s).shMemaddrs (panByteAlignHOL addr) := by
                                rw [bstHOL_shMemaddrs]
                                exact hm
                              rw [ite_eq_right hmB]
                              have hmE : ¬ s.toExact.shMemaddrs (panByteAlignHOL addr) := hm
                              have hout' : shMemStoreHOLExact s.toExact bytes addr
                                  (nbOpHOL operation) = (some .error, s.toExact) := by
                                unfold shMemStoreHOLExact
                                rw [ite_eq_right hnb]
                                rw [ite_eq_right hmE]
                              have hresD : res = some .error := by
                                have h := congrArg Prod.fst hout'
                                exact hres0.symm.trans h
                              have htSnd := congrArg Prod.snd hout'
                              have htEq : t = s :=
                                finite_eq_of_ofExact_eq _ _ _ _ ht0 htSnd
                              rw [hresD, htEq]
                              exact TreeForward_of_ret rfl rfl
                  | rStruct fields =>
                      simp only [hd, hs] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      rw [evalTree,
                        @holMrecShMemStore width ‹NeZero width› operation address value
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                      simp only [hd, hs]
                      exact TreeForward_of_ret rfl rfl
                  | nStruct name fields =>
                      simp only [hd, hs] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      rw [evalTree,
                        @holMrecShMemStore width ‹NeZero width› operation address value
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                      simp only [hd, hs]
                      exact TreeForward_of_ret rfl rfl
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          rw [evalTree,
            @holMrecShMemStore width ‹NeZero width› operation address value (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
              (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
          simp only [hd]
          exact TreeForward_of_ret rfl rfl
      | nStruct name fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          rw [evalTree,
            @holMrecShMemStore width ‹NeZero width› operation address value (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
              (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
          simp only [hd]
          exact TreeForward_of_ret rfl rfl

theorem evalForward_shMemLoad {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (operation : OpSize) (kind : VarKind) (name : MlS)
    (address : ExpHOL width) (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.shMemLoad operation kind name address : ProgHOL width) s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  let shmName : HolFfiName := HolFfiName.sharedMem HolShmemOp.mappedRead
  have hne : shmName ≠
      .extCall (MlString.implode []) := by
    intro h
    dsimp [shmName] at h
    cases h
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_shMemLoad_source] at hEval
  dsimp only at hEval
  simp only [PanSemStateFiniteExact.evalHOLFinite_eq_toExact] at hEval
  rw [evalExact_bstate_classical s address] at hEval
  rw [lookupKvarBst kind name s] at hEval
  cases hd : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
  | none =>
      simp only [hd] at hEval
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      rw [evalTree,
        @holMrecShMemLoad width ‹NeZero width› operation kind name address (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
      simp only [hd]
      exact TreeForward_of_ret rfl rfl
  | some dv =>
      cases dv with
      | val wv =>
          cases wv with
          | word addr =>
              cases hk : lookupKvarBState kind name (bstHOL s) with
              | none =>
                  simp only [hd, hk] at hEval
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  rw [evalTree,
                    @holMrecShMemLoad width ‹NeZero width› operation kind name address
                      (bstHOL s)
                      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                      (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                  simp only [hd, hk]
                  exact TreeForward_of_ret rfl rfl
              | some kv =>
                  cases kv with
                  | val _ =>
                      simp only [hd, hk] at hEval
                      try dsimp only at hEval
                      have hres0 := (Prod.mk.inj hEval).1
                      have ht0 := (Prod.mk.inj hEval).2
                      rw [evalTree,
                        @holMrecShMemLoad width ‹NeZero width› operation kind name address
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                      simp only [hd, hk]
                      let bts : List (BitVec 8) := HolByte.wordToBytes addr false
                      by_cases hnb : nbOpHOL operation = 0
                      · rw [ite_eq_left hnb]
                        have hcfg : (BitVec.ofNat 8 (nbOpHOL operation) : BitVec 8) = 0 := by
                          rw [hnb]
                          decide
                        let cfg : List (BitVec 8) := [0]
                        by_cases hm : s.shMemaddrs addr
                        · have hmB : (bstHOL s).shMemaddrs addr := hm
                          rw [ite_eq_left hmB]
                          have hmE : s.shMemaddrs addr := hm
                          cases hor : s.ffi.oracle shmName s.ffi.ffiState cfg bts with
                          | ret fs' ws' =>
                              by_cases hlen : ws'.length = bts.length
                              · let ev : HolIoEvent :=
                                  HolIoEvent.mk shmName cfg (bts.zip ws')
                                let hnewFfi : HolFfiState σ :=
                                  HolFfiState.mk s.ffi.oracle fs'
                                    (s.ffi.ioEvents ++ [ev])
                                have hcall : callFFIHOL s.ffi shmName cfg bts =
                                    .ret hnewFfi ws' := by
                                  unfold callFFIHOL
                                  rw [ite_eq_right hne]
                                  simp only [hor, hlen, ite_true, hnewFfi, ev]
                                have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                    width ‹NeZero width› kind name addr
                                    (nbOpHOL operation) s (fun current =>
                                      Classical.propDecidable (s.shMemaddrs current)) =
                                    (none, setKvarFfiHOLFinite kind name
                                      (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                      s hnewFfi) := by
                                  unfold shMemLoadHOLFiniteExact
                                  rw [ite_eq_left hnb]
                                  rw [ite_eq_left hmE]
                                  rw [hcfg]
                                  simp only [panWordToBytesHOL_eq_holByte]
                                  rw [hcall]
                                  simp only [← panWordOfBytesHOL_eq_holByte]
                                have hresD : res = none := by
                                  have h := congrArg Prod.fst hout'
                                  exact hres0.symm.trans h
                                have htSnd := congrArg Prod.snd hout'
                                have htEq : t = setKvarFfiHOLFinite kind name
                                    (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                    s hnewFfi := ht0.symm.trans htSnd
                                have hbst : bstHOL t =
                                    setKvarBState kind name
                                      (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                      (bstHOL s) := by
                                  rw [htEq]
                                  exact bstHOL_setKvarFfi kind name _ s hnewFfi
                                have hFst1 : evalFst t = (s.ffi.oracle, fs') := by
                                  simp [evalFst, htEq, hnewFfi, setKvarFfiHOLFinite]
                                have hIo1 : t.ffi.ioEvents = s.ffi.ioEvents ++
                                    [HolIoEvent.mk shmName cfg (bts.zip ws')] := by
                                  simp [htEq, hnewFfi, ev, setKvarFfiHOLFinite]
                                refine TreeForward_vis_ret
                                  (name := shmName) (conf := cfg) (ws := bts)
                                  (fs' := fs') (s1 := t) hor hlen.symm hFst1 hIo1 ?_
                                simp only [bts, hlen, ite_true, holMrec_simps_ret]
                                rw [hresD, ← hbst]
                                exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                              · have hcall : callFFIHOL s.ffi shmName cfg bts =
                                    .final (HolFinalEvent.mk shmName cfg bts
                                      HolFfiOutcome.failed) := by
                                  unfold callFFIHOL
                                  rw [ite_eq_right hne]
                                  simp only [hor, hlen, ite_false]
                                have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                    width ‹NeZero width› kind name addr
                                    (nbOpHOL operation) s (fun current =>
                                      Classical.propDecidable (s.shMemaddrs current)) =
                                    (some (.finalFfi (HolFinalEvent.mk shmName cfg bts
                                        HolFfiOutcome.failed)),
                                      emptyLocalsHOLFinite s) := by
                                  unfold shMemLoadHOLFiniteExact
                                  rw [ite_eq_left hnb]
                                  rw [ite_eq_left hmE]
                                  rw [hcfg]
                                  simp only [panWordToBytesHOL_eq_holByte]
                                  rw [hcall]
                                have hresD : res = some (.finalFfi
                                    (HolFinalEvent.mk shmName cfg bts
                                      HolFfiOutcome.failed)) := by
                                  have h := congrArg Prod.fst hout'
                                  exact hres0.symm.trans h
                                have htSnd := congrArg Prod.snd hout'
                                have htEq : t = emptyLocalsHOLFinite s :=
                                  ht0.symm.trans htSnd
                                have hlen' : bts.length ≠ ws'.length := by
                                  intro h
                                  exact hlen h.symm
                                refine TreeForward_vis_fail
                                  (name := shmName) (conf := cfg) (ws := bts)
                                  (fs' := fs') hor hlen' ?_
                                rw [hresD, htEq]
                                simp only [holMrec_simps_ret]
                                have hbstE : bstHOL (emptyLocalsHOLFinite s) =
                                    emptyLocalsBState (bstHOL s) := bstHOL_emptyLocals s
                                rw [← hbstE]
                                exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                          | final outcome =>
                              let evt : HolFinalEvent :=
                                HolFinalEvent.mk shmName cfg bts outcome
                              have hcall : callFFIHOL s.ffi shmName cfg bts =
                                  .final evt := by
                                unfold callFFIHOL
                                rw [ite_eq_right hne]
                                simp only [hor, evt]
                              have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                  width ‹NeZero width› kind name addr
                                  (nbOpHOL operation) s (fun current =>
                                    Classical.propDecidable (s.shMemaddrs current)) =
                                  (some (.finalFfi evt), emptyLocalsHOLFinite s) := by
                                unfold shMemLoadHOLFiniteExact
                                rw [ite_eq_left hnb]
                                rw [ite_eq_left hmE]
                                rw [hcfg]
                                simp only [panWordToBytesHOL_eq_holByte]
                                rw [hcall]
                              have hresD : res = some (.finalFfi evt) := by
                                have h := congrArg Prod.fst hout'
                                exact hres0.symm.trans h
                              have htSnd := congrArg Prod.snd hout'
                              have htEq : t = emptyLocalsHOLFinite s :=
                                ht0.symm.trans htSnd
                              refine TreeForward_vis_final
                                (name := shmName) (conf := cfg) (ws := bts)
                                (outcome := outcome) hor ?_
                              rw [hresD, htEq]
                              simp only [holMrec_simps_ret]
                              have hbstE : bstHOL (emptyLocalsHOLFinite s) =
                                  emptyLocalsBState (bstHOL s) := bstHOL_emptyLocals s
                              rw [← hbstE]
                              exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                        · have hmB : ¬ (bstHOL s).shMemaddrs addr := hm
                          rw [ite_eq_right hmB]
                          have hmE : ¬ s.shMemaddrs addr := hm
                          have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                              width ‹NeZero width› kind name addr
                              (nbOpHOL operation) s (fun current =>
                                Classical.propDecidable (s.shMemaddrs current)) =
                              (some .error, s) := by
                            unfold shMemLoadHOLFiniteExact
                            rw [ite_eq_left hnb]
                            rw [ite_eq_right hmE]
                          have hresD : res = some .error := by
                            have h := congrArg Prod.fst hout'
                            exact hres0.symm.trans h
                          have htSnd := congrArg Prod.snd hout'
                          have htEq : t = s := ht0.symm.trans htSnd
                          rw [hresD, htEq]
                          exact TreeForward_of_ret rfl rfl
                      · rw [ite_eq_right hnb]
                        let cfg : List (BitVec 8) := [BitVec.ofNat 8 (nbOpHOL operation)]
                        by_cases hm : s.shMemaddrs (panByteAlignHOL addr)
                        · have hmB : (bstHOL s).shMemaddrs (panByteAlignHOL addr) := hm
                          rw [ite_eq_left hmB]
                          have hmE : s.shMemaddrs (panByteAlignHOL addr) := hm
                          cases hor : s.ffi.oracle shmName s.ffi.ffiState cfg bts with
                          | ret fs' ws' =>
                              by_cases hlen : ws'.length = bts.length
                              · let ev : HolIoEvent :=
                                  HolIoEvent.mk shmName cfg (bts.zip ws')
                                let hnewFfi : HolFfiState σ :=
                                  HolFfiState.mk s.ffi.oracle fs'
                                    (s.ffi.ioEvents ++ [ev])
                                have hcall : callFFIHOL s.ffi shmName cfg bts =
                                    .ret hnewFfi ws' := by
                                  unfold callFFIHOL
                                  rw [ite_eq_right hne]
                                  simp only [hor, hlen, ite_true, hnewFfi, ev]
                                have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                    width ‹NeZero width› kind name addr
                                    (nbOpHOL operation) s (fun current =>
                                      Classical.propDecidable (s.shMemaddrs current)) =
                                    (none, setKvarFfiHOLFinite kind name
                                      (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                      s hnewFfi) := by
                                  unfold shMemLoadHOLFiniteExact
                                  rw [ite_eq_right hnb]
                                  rw [ite_eq_left hmE]
                                  simp only [panWordToBytesHOL_eq_holByte]
                                  rw [hcall]
                                  simp only [← panWordOfBytesHOL_eq_holByte]
                                have hresD : res = none := by
                                  have h := congrArg Prod.fst hout'
                                  exact hres0.symm.trans h
                                have htSnd := congrArg Prod.snd hout'
                                have htEq : t = setKvarFfiHOLFinite kind name
                                    (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                    s hnewFfi := ht0.symm.trans htSnd
                                have hbst : bstHOL t =
                                    setKvarBState kind name
                                      (.val (.word (HolByte.wordOfBytes false 0 ws')))
                                      (bstHOL s) := by
                                  rw [htEq]
                                  exact bstHOL_setKvarFfi kind name _ s hnewFfi
                                have hFst1 : evalFst t = (s.ffi.oracle, fs') := by
                                  simp [evalFst, htEq, hnewFfi, setKvarFfiHOLFinite]
                                have hIo1 : t.ffi.ioEvents = s.ffi.ioEvents ++
                                    [HolIoEvent.mk shmName cfg (bts.zip ws')] := by
                                  simp [htEq, hnewFfi, ev, setKvarFfiHOLFinite]
                                refine TreeForward_vis_ret
                                  (name := shmName) (conf := cfg) (ws := bts)
                                  (fs' := fs') (s1 := t) hor hlen.symm hFst1 hIo1 ?_
                                simp only [bts, hlen, ite_true, holMrec_simps_ret]
                                rw [hresD, ← hbst]
                                exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                              · have hcall : callFFIHOL s.ffi shmName cfg bts =
                                    .final (HolFinalEvent.mk shmName cfg bts
                                      HolFfiOutcome.failed) := by
                                  unfold callFFIHOL
                                  rw [ite_eq_right hne]
                                  simp only [hor, hlen, ite_false]
                                have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                    width ‹NeZero width› kind name addr
                                    (nbOpHOL operation) s (fun current =>
                                      Classical.propDecidable (s.shMemaddrs current)) =
                                    (some (.finalFfi (HolFinalEvent.mk shmName cfg bts
                                      HolFfiOutcome.failed)), emptyLocalsHOLFinite s) := by
                                  unfold shMemLoadHOLFiniteExact
                                  rw [ite_eq_right hnb]
                                  rw [ite_eq_left hmE]
                                  simp only [panWordToBytesHOL_eq_holByte]
                                  rw [hcall]
                                have hresD : res = some (.finalFfi
                                    (HolFinalEvent.mk shmName cfg bts
                                      HolFfiOutcome.failed)) := by
                                  have h := congrArg Prod.fst hout'
                                  exact hres0.symm.trans h
                                have htSnd := congrArg Prod.snd hout'
                                have htEq : t = emptyLocalsHOLFinite s :=
                                  ht0.symm.trans htSnd
                                have hlen' : bts.length ≠ ws'.length := by
                                  intro h
                                  exact hlen h.symm
                                refine TreeForward_vis_fail
                                  (name := shmName) (conf := cfg) (ws := bts)
                                  (fs' := fs') hor hlen' ?_
                                rw [hresD, htEq]
                                simp only [holMrec_simps_ret]
                                have hbstE : bstHOL (emptyLocalsHOLFinite s) =
                                    emptyLocalsBState (bstHOL s) := bstHOL_emptyLocals s
                                rw [← hbstE]
                                exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                          | final outcome =>
                              let evt : HolFinalEvent :=
                                HolFinalEvent.mk shmName cfg bts outcome
                              have hcall : callFFIHOL s.ffi shmName cfg bts =
                                  .final evt := by
                                unfold callFFIHOL
                                rw [ite_eq_right hne]
                                simp only [hor, evt]
                              have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                                  width ‹NeZero width› kind name addr
                                  (nbOpHOL operation) s (fun current =>
                                    Classical.propDecidable (s.shMemaddrs current)) =
                                  (some (.finalFfi evt), emptyLocalsHOLFinite s) := by
                                unfold shMemLoadHOLFiniteExact
                                rw [ite_eq_right hnb]
                                rw [ite_eq_left hmE]
                                simp only [panWordToBytesHOL_eq_holByte]
                                rw [hcall]
                              have hresD : res = some (.finalFfi evt) := by
                                have h := congrArg Prod.fst hout'
                                exact hres0.symm.trans h
                              have htSnd := congrArg Prod.snd hout'
                              have htEq : t = emptyLocalsHOLFinite s :=
                                ht0.symm.trans htSnd
                              refine TreeForward_vis_final
                                (name := shmName) (conf := cfg) (ws := bts)
                                (outcome := outcome) hor ?_
                              rw [hresD, htEq]
                              simp only [holMrec_simps_ret]
                              have hbstE : bstHOL (emptyLocalsHOLFinite s) =
                                  emptyLocalsBState (bstHOL s) := bstHOL_emptyLocals s
                              rw [← hbstE]
                              exact TreeForward_tau (TreeForward_of_ret rfl rfl)
                        · have hmB : ¬ (bstHOL s).shMemaddrs (panByteAlignHOL addr) := hm
                          rw [ite_eq_right hmB]
                          have hmE : ¬ s.shMemaddrs (panByteAlignHOL addr) := hm
                          have hout' : @shMemLoadHOLFiniteExact width σ ‹NeZero width›
                              width ‹NeZero width› kind name addr
                              (nbOpHOL operation) s (fun current =>
                                Classical.propDecidable (s.shMemaddrs current)) =
                              (some .error, s) := by
                            unfold shMemLoadHOLFiniteExact
                            rw [ite_eq_right hnb]
                            rw [ite_eq_right hmE]
                          have hresD : res = some .error := by
                            have h := congrArg Prod.fst hout'
                            exact hres0.symm.trans h
                          have htSnd := congrArg Prod.snd hout'
                          have htEq : t = s := ht0.symm.trans htSnd
                          rw [hresD, htEq]
                          exact TreeForward_of_ret rfl rfl
                  | rStruct fields =>
                      simp only [hd, hk] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      rw [evalTree,
                        @holMrecShMemLoad width ‹NeZero width› operation kind name address
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                      simp only [hd, hk]
                      exact TreeForward_of_ret rfl rfl
                  | nStruct name' fields =>
                      simp only [hd, hk] at hEval
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      rw [evalTree,
                        @holMrecShMemLoad width ‹NeZero width› operation kind name address
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
                      simp only [hd, hk]
                      exact TreeForward_of_ret rfl rfl
      | rStruct fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          rw [evalTree,
            @holMrecShMemLoad width ‹NeZero width› operation kind name address (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
              (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
          simp only [hd]
          exact TreeForward_of_ret rfl rfl
      | nStruct name' fields =>
          simp only [hd] at hEval
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          rw [evalTree,
            @holMrecShMemLoad width ‹NeZero width› operation kind name address (bstHOL s)
              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
              (fun a => Classical.propDecidable ((bstHOL s).shMemaddrs a))]
          simp only [hd]
          exact TreeForward_of_ret rfl rfl

theorem evalForward_extCall {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (functionName : MlS) (configuration configurationLength array arrayLength : ExpHOL width)
    (s : PanSemStateFiniteExact width σ) :
    EvalForwardSpec (width := width) (σ := σ)
      (.extCall functionName configuration configurationLength array arrayLength : ProgHOL width)
      s := by
  classical
  unfold EvalForwardSpec
  intro res t hEval hnt
  let extName : HolFfiName := HolFfiName.extCall functionName
  rw [PanSemStateFiniteExact.evaluateHOLFiniteState_extCall_source] at hEval
  dsimp only at hEval
  simp only [PanSemStateFiniteExact.evalHOLFinite_eq_toExact] at hEval
  rw [evalExact_bstate_classical s configuration] at hEval
  rw [evalExact_bstate_classical s configurationLength] at hEval
  rw [evalExact_bstate_classical s array] at hEval
  rw [evalExact_bstate_classical s arrayLength] at hEval
  rw [evalTree,
    @holMrecExtCall width ‹NeZero width› functionName configuration configurationLength array
      arrayLength (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
  cases h1 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
      (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) configuration with
  | none =>
      simp only [h1] at hEval ⊢
      have hres := (Prod.mk.inj hEval).1
      have ht := (Prod.mk.inj hEval).2
      subst hres
      rw [← ht]
      exact TreeForward_of_ret rfl rfl
  | some v1 =>
      cases v1 with
      | val w1 =>
          cases w1 with
          | word configAddress =>
              cases h2 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                  (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                  configurationLength with
              | none =>
                  simp only [h1, h2] at hEval ⊢
                  have hres := (Prod.mk.inj hEval).1
                  have ht := (Prod.mk.inj hEval).2
                  subst hres
                  rw [← ht]
                  exact TreeForward_of_ret rfl rfl
              | some v2 =>
                  cases v2 with
                  | val w2 =>
                      cases w2 with
                      | word configSize =>
                          cases h3 : @evalBStateHOLFinite width ‹NeZero width›
                              (bstHOL s)
                              (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                              array with
                          | none =>
                              simp only [h1, h2, h3] at hEval ⊢
                              have hres := (Prod.mk.inj hEval).1
                              have ht := (Prod.mk.inj hEval).2
                              subst hres
                              rw [← ht]
                              exact TreeForward_of_ret rfl rfl
                          | some v3 =>
                              cases v3 with
                              | val w3 =>
                                  cases w3 with
                                  | word arrayAddress =>
                                      cases h4 : @evalBStateHOLFinite width
                                          ‹NeZero width› (bstHOL s)
                                          (fun a => Classical.propDecidable
                                            ((bstHOL s).memaddrs a)) arrayLength with
                                      | none =>
                                          simp only [h1, h2, h3, h4] at hEval ⊢
                                          have hres := (Prod.mk.inj hEval).1
                                          have ht := (Prod.mk.inj hEval).2
                                          subst hres
                                          rw [← ht]
                                          exact TreeForward_of_ret rfl rfl
                                      | some v4 =>
                                          cases v4 with
                                          | val w4 =>
                                              cases w4 with
                                              | word arraySize =>
                                                  simp only [h1, h2, h3, h4] at hEval ⊢
                                                  try dsimp only at hEval ⊢
                                                  have hreadCfg : readBytearrayWordHOL
                                                      (byteWidth := 8) configAddress
                                                      configSize.toNat
                                                      (@panMemLoadByteWord8HOL width
                                                        ‹NeZero width› (bstHOL s).memory
                                                        (bstHOL s).memaddrs
                                                        (fun a => Classical.propDecidable
                                                          ((bstHOL s).memaddrs a))
                                                        (bstHOL s).be) =
                                                      readBytearrayWordHOL
                                                        (byteWidth := 8) configAddress
                                                        configSize.toNat
                                                        (@panMemLoadByteWord8HOL width
                                                          ‹NeZero width› s.memory
                                                          s.memaddrs
                                                          (fun a => Classical.propDecidable
                                                            (s.memaddrs a)) s.be) := rfl
                                                  have hreadArr : readBytearrayWordHOL
                                                      (byteWidth := 8) arrayAddress
                                                      arraySize.toNat
                                                      (@panMemLoadByteWord8HOL width
                                                        ‹NeZero width› (bstHOL s).memory
                                                        (bstHOL s).memaddrs
                                                        (fun a => Classical.propDecidable
                                                          ((bstHOL s).memaddrs a))
                                                        (bstHOL s).be) =
                                                      readBytearrayWordHOL
                                                        (byteWidth := 8) arrayAddress
                                                        arraySize.toNat
                                                        (@panMemLoadByteWord8HOL width
                                                          ‹NeZero width› s.memory
                                                          s.memaddrs
                                                          (fun a => Classical.propDecidable
                                                            (s.memaddrs a)) s.be) := rfl
                                                  rw [hreadCfg, hreadArr] at ⊢
                                                  cases hr1 : readBytearrayWordHOL
                                                      (byteWidth := 8) configAddress
                                                      configSize.toNat
                                                      (@panMemLoadByteWord8HOL width
                                                        ‹NeZero width› s.memory s.memaddrs
                                                        (fun a => Classical.propDecidable
                                                          (s.memaddrs a)) s.be) with
                                                  | none =>
                                                      simp only [hr1] at hEval ⊢
                                                      try dsimp only at hEval ⊢
                                                      have hres :=
                                                        (Prod.mk.inj hEval).1
                                                      have ht :=
                                                        (Prod.mk.inj hEval).2
                                                      subst hres
                                                      rw [← ht]
                                                      exact TreeForward_of_ret rfl rfl
                                                  | some confBytes =>
                                                      cases hr2 : readBytearrayWordHOL
                                                          (byteWidth := 8) arrayAddress
                                                          arraySize.toNat
                                                          (@panMemLoadByteWord8HOL width
                                                            ‹NeZero width› s.memory
                                                            s.memaddrs
                                                            (fun a =>
                                                              Classical.propDecidable
                                                                (s.memaddrs a)) s.be) with
                                                      | none =>
                                                          simp only [hr1, hr2] at hEval ⊢
                                                          try dsimp only at hEval ⊢
                                                          have hres :=
                                                            (Prod.mk.inj hEval).1
                                                          have ht :=
                                                            (Prod.mk.inj hEval).2
                                                          subst hres
                                                          rw [← ht]
                                                          exact TreeForward_of_ret rfl rfl
                                                      | some arrayBytes =>
                                                          simp only [hr1, hr2] at hEval ⊢
                                                          try dsimp only at hEval ⊢
                                                          by_cases hExpl :
                                                              functionName.explode = []
                                                          · have hfn : functionName =
                                                                MlString.implode
                                                                  [] :=
                                                              (MlString.implode_explode
                                                                functionName).symm.trans
                                                                (congrArg
                                                                  MlString.implode
                                                                  hExpl)
                                                            have hcall : callFFIHOL s.ffi
                                                                extName confBytes
                                                                arrayBytes =
                                                                .ret s.ffi arrayBytes := by
                                                              unfold callFFIHOL
                                                              have hname : extName =
                                                                  HolFfiName.extCall
                                                                    (MlString.implode
                                                                      []) := by
                                                                dsimp [extName]
                                                                rw [hfn]
                                                              rw [ite_eq_left hname]
                                                            rw [hcall] at hEval
                                                            dsimp only at hEval
                                                            have hres :=
                                                              (Prod.mk.inj hEval).1
                                                            have ht :=
                                                              (Prod.mk.inj hEval).2
                                                            have hresN : res = none :=
                                                              hres.symm
                                                            have htEq : t = { s with
                                                                memory :=
                                                                  @panWriteBytearrayWord8HOL
                                                                    width ‹NeZero width›
                                                                    arrayAddress arrayBytes
                                                                    s.memory s.memaddrs
                                                                    (fun a =>
                                                                      Classical.propDecidable
                                                                        (s.memaddrs a))
                                                                    s.be
                                                                ffi := s.ffi } := by
                                                              rw [← ht]
                                                              exact
                                                                finite_eq_of_ofExact_eq _ _ _ _ rfl
                                                                  (by rfl)
                                                            have hcond :
                                                                (functionName.explode ≠ []) =
                                                                  False := by
                                                              simp [hExpl]
                                                            simp only [hcond, ite_false]
                                                            rw [hresN, htEq]
                                                            refine TreeForward_of_ret ?_ rfl
                                                            rfl
                                                          · have hneFunc : functionName ≠
                                                                MlString.implode
                                                                  [] := by
                                                              intro h
                                                              apply hExpl
                                                              rw [h]
                                                              exact MlString.explode_implode
                                                                []
                                                            have hneName : extName ≠
                                                                HolFfiName.extCall
                                                                  (MlString.implode
                                                                    []) := by
                                                              intro h
                                                              apply hneFunc
                                                              dsimp [extName] at h
                                                              injection h with hfn
                                                            have hcond :
                                                                (functionName.explode ≠ []) =
                                                                  True := by
                                                              simp [hExpl]
                                                            simp only [hcond, ite_true]
                                                            cases hor : s.ffi.oracle extName
                                                                s.ffi.ffiState confBytes
                                                                arrayBytes with
                                                            | ret fs' ws' =>
                                                                by_cases hlen :
                                                                    ws'.length =
                                                                      arrayBytes.length
                                                                · let ev : HolIoEvent :=
                                                                    HolIoEvent.mk extName
                                                                      confBytes
                                                                      (arrayBytes.zip ws')
                                                                  let hnewFfi : HolFfiState σ :=
                                                                    HolFfiState.mk s.ffi.oracle
                                                                      fs'
                                                                      (s.ffi.ioEvents ++ [ev])
                                                                  have hcall : callFFIHOL s.ffi
                                                                      extName confBytes
                                                                      arrayBytes =
                                                                      .ret hnewFfi ws' := by
                                                                    unfold callFFIHOL
                                                                    rw [ite_eq_right hneName]
                                                                    simp only [hor, hlen,
                                                                      ite_true, hnewFfi, ev]
                                                                  rw [hcall] at hEval
                                                                  dsimp only at hEval
                                                                  have hres :=
                                                                    (Prod.mk.inj hEval).1
                                                                  have ht :=
                                                                    (Prod.mk.inj hEval).2
                                                                  have hresN : res = none :=
                                                                    hres.symm
                                                                  have htEq : t = { s with
                                                                      memory :=
                                                                        @panWriteBytearrayWord8HOL
                                                                          width ‹NeZero width›
                                                                          arrayAddress ws'
                                                                          s.memory s.memaddrs
                                                                          (fun a =>
                                                                            Classical.propDecidable
                                                                              (s.memaddrs a))
                                                                          s.be
                                                                      ffi := hnewFfi } := by
                                                                    rw [← ht]
                                                                    exact
                                                                      finite_eq_of_ofExact_eq
                                                                        _ _ _ _ rfl (by rfl)
                                                                  have hbst : bstHOL t =
                                                                      { bstHOL s with
                                                                        memory :=
                                                                          @panWriteBytearrayWord8HOL
                                                                            width ‹NeZero width›
                                                                            arrayAddress ws'
                                                                            (bstHOL s).memory
                                                                            (bstHOL s).memaddrs
                                                                            (bstMemDec s)
                                                                            (bstHOL s).be } := by
                                                                    rw [htEq]
                                                                    rfl
                                                                  have hFst1 : evalFst t =
                                                                      (s.ffi.oracle, fs') := by
                                                                    simp [evalFst, htEq,
                                                                      hnewFfi]
                                                                  have hIo1 : t.ffi.ioEvents =
                                                                      s.ffi.ioEvents ++
                                                                        [HolIoEvent.mk extName
                                                                          confBytes
                                                                          (arrayBytes.zip
                                                                            ws')] := by
                                                                    simp [htEq, hnewFfi, ev]
                                                                  refine TreeForward_vis_ret
                                                                    (name := extName)
                                                                    (conf := confBytes)
                                                                    (ws := arrayBytes)
                                                                    (fs' := fs') (s1 := t) hor
                                                                    hlen.symm hFst1 hIo1 ?_
                                                                  simp only [hlen, ite_true,
                                                                    holMrec_simps_ret]
                                                                  rw [hresN, ← hbst]
                                                                  exact TreeForward_tau
                                                                    (TreeForward_of_ret rfl rfl)
                                                                · have hcall : callFFIHOL s.ffi
                                                                      extName confBytes
                                                                      arrayBytes =
                                                                      .final
                                                                        (HolFinalEvent.mk extName
                                                                          confBytes arrayBytes
                                                                          .failed) := by
                                                                    unfold callFFIHOL
                                                                    rw [ite_eq_right hneName]
                                                                    simp only [hor, hlen,
                                                                      ite_false]
                                                                  rw [hcall] at hEval
                                                                  dsimp only at hEval
                                                                  have hres :=
                                                                    (Prod.mk.inj hEval).1
                                                                  have ht :=
                                                                    (Prod.mk.inj hEval).2
                                                                  have hresD : res =
                                                                      some (.finalFfi
                                                                        (HolFinalEvent.mk extName
                                                                          confBytes arrayBytes
                                                                          HolFfiOutcome.failed)) :=
                                                                    hres.symm
                                                                  have htEq : t =
                                                                      emptyLocalsHOLFinite s := by
                                                                    rw [← ht]
                                                                  have hlen' : arrayBytes.length ≠
                                                                      ws'.length := by
                                                                    intro h
                                                                    exact hlen h.symm
                                                                  refine TreeForward_vis_fail
                                                                    (name := extName)
                                                                    (conf := confBytes)
                                                                    (ws := arrayBytes)
                                                                    (fs' := fs') hor hlen' ?_
                                                                  rw [hresD, htEq]
                                                                  simp only [holMrec_simps_ret]
                                                                  have hbstE : bstHOL
                                                                      (emptyLocalsHOLFinite s) =
                                                                      emptyLocalsBState
                                                                        (bstHOL s) :=
                                                                    bstHOL_emptyLocals s
                                                                  rw [← hbstE]
                                                                  exact TreeForward_tau
                                                                    (TreeForward_of_ret rfl rfl)
                                                            | final outcome =>
                                                                let evt : HolFinalEvent :=
                                                                  HolFinalEvent.mk extName
                                                                    confBytes arrayBytes outcome
                                                                have hcall : callFFIHOL s.ffi
                                                                    extName confBytes
                                                                    arrayBytes =
                                                                    .final evt := by
                                                                  unfold callFFIHOL
                                                                  rw [ite_eq_right hneName]
                                                                  simp only [hor, evt]
                                                                rw [hcall] at hEval
                                                                dsimp only at hEval
                                                                have hres :=
                                                                  (Prod.mk.inj hEval).1
                                                                have ht :=
                                                                  (Prod.mk.inj hEval).2
                                                                have hresD : res =
                                                                    some (.finalFfi evt) :=
                                                                  hres.symm
                                                                have htEq : t =
                                                                    emptyLocalsHOLFinite s := by
                                                                  rw [← ht]
                                                                refine TreeForward_vis_final
                                                                  (name := extName)
                                                                  (conf := confBytes)
                                                                  (ws := arrayBytes)
                                                                  (outcome := outcome) hor ?_
                                                                rw [hresD, htEq]
                                                                simp only [holMrec_simps_ret]
                                                                have hbstE : bstHOL
                                                                    (emptyLocalsHOLFinite s) =
                                                                    emptyLocalsBState (bstHOL s) :=
                                                                  bstHOL_emptyLocals s
                                                                rw [← hbstE]
                                                                exact TreeForward_tau
                                                                  (TreeForward_of_ret rfl rfl)

                                          | rStruct fields =>
                                              simp only [h1, h2, h3, h4] at hEval ⊢
                                              have hres := (Prod.mk.inj hEval).1
                                              have ht := (Prod.mk.inj hEval).2
                                              subst hres
                                              rw [← ht]
                                              exact TreeForward_of_ret rfl rfl
                                          | nStruct name fields =>
                                              simp only [h1, h2, h3, h4] at hEval ⊢
                                              have hres := (Prod.mk.inj hEval).1
                                              have ht := (Prod.mk.inj hEval).2
                                              subst hres
                                              rw [← ht]
                                              exact TreeForward_of_ret rfl rfl
                              | rStruct fields =>
                                  simp only [h1, h2, h3] at hEval ⊢
                                  have hres := (Prod.mk.inj hEval).1
                                  have ht := (Prod.mk.inj hEval).2
                                  subst hres
                                  rw [← ht]
                                  exact TreeForward_of_ret rfl rfl
                              | nStruct name fields =>
                                  simp only [h1, h2, h3] at hEval ⊢
                                  have hres := (Prod.mk.inj hEval).1
                                  have ht := (Prod.mk.inj hEval).2
                                  subst hres
                                  rw [← ht]
                                  exact TreeForward_of_ret rfl rfl
                  | rStruct fields =>
                      simp only [h1, h2] at hEval ⊢
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      exact TreeForward_of_ret rfl rfl
                  | nStruct name fields =>
                      simp only [h1, h2] at hEval ⊢
                      have hres := (Prod.mk.inj hEval).1
                      have ht := (Prod.mk.inj hEval).2
                      subst hres
                      rw [← ht]
                      exact TreeForward_of_ret rfl rfl
      | rStruct fields =>
          simp only [h1] at hEval ⊢
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          exact TreeForward_of_ret rfl rfl
      | nStruct name fields =>
          simp only [h1] at hEval ⊢
          have hres := (Prod.mk.inj hEval).1
          have ht := (Prod.mk.inj hEval).2
          subst hres
          rw [← ht]
          exact TreeForward_of_ret rfl rfl

end Flapjack
