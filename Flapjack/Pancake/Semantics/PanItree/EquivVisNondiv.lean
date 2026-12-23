module

public import Flapjack.Pancake.Semantics.PanItree.EquivVis
public import Flapjack.Pancake.Semantics.PanItree.EquivNondivEval
public import Flapjack.Pancake.Semantics.PanItree.EquivTimeoutAddClock

@[expose] public section

/-!
# `pan_itreeEquivProof`: a visible FFI step with fixed evaluation trace does not diverge

HOL `pan_itreeEquivProofScript.sml:1872` `mrec_Vis_nondiv_lemma`.
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString
open PanSemStateFiniteExact

private def IsFinalFfiRet {width : Nat} [NeZero width] (r : PanItreePayload width) : Prop :=
  ∃ (e : HolFinalEvent) (t : PanBStateFiniteExact width),
    r = .inr (some (.finalFfi e), t)

private theorem holLtree_ret_final {width : Nat} {σ : Type} [NeZero width]
    {fs : HolFst σ} {r : PanItreePayload width} (hfin : IsFinalFfiRet r) :
    ∃ (m : Nat) (r' : PanItreePayload width),
      holLtree (γ := PanItreePayload width) fs (ret r) = (tau^[m]) (ret r') ∧
        IsFinalFfiRet r' :=
  ⟨0, r, by rw [Function.iterate_zero_apply, holLtreeRet], hfin⟩

private theorem holLtree_tau_final {width : Nat} {σ : Type} [NeZero width]
    {fs : HolFst σ} {t : HolPtree width}
    (h : ∃ (m : Nat) (r : PanItreePayload width),
      holLtree (γ := PanItreePayload width) fs t = (tau^[m]) (ret r) ∧
        IsFinalFfiRet r) :
    ∃ (m : Nat) (r : PanItreePayload width),
      holLtree (γ := PanItreePayload width) fs (tau t) = (tau^[m]) (ret r) ∧
        IsFinalFfiRet r := by
  obtain ⟨m, r, hm, hfin⟩ := h
  refine ⟨m + 1, r, ?_, hfin⟩
  rw [holLtreeTau, hm, Function.iterate_succ_apply']

private theorem holLtree_bind_final {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {body : HolPtree width}
    {K : PanItreePayload width → HolPtree width}
    {r : PanItreePayload width} {m : Nat}
    (hBody : holLtree (γ := PanItreePayload width) fs body = (tau^[m]) (ret r))
    (hK : ∃ (m2 : Nat) (r2 : PanItreePayload width),
      holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs body).2) (K r) =
        (tau^[m2]) (ret r2) ∧ IsFinalFfiRet r2) :
    ∃ (m2 : Nat) (r2 : PanItreePayload width),
      holLtree (γ := PanItreePayload width) fs (holBind body K) =
        (tau^[m2]) (ret r2) ∧ IsFinalFfiRet r2 := by
  obtain ⟨m2, r2, hK2, hfin⟩ := hK
  refine ⟨m + m2, r2, ?_, hfin⟩
  rw [holLtree_bind (γ := PanItreePayload width) fs body K]
  rw [hBody, holBind_funpow, holBind_ret, hK2]
  rw [Function.iterate_add_apply]

private theorem holCompFfi_tauRet {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    {fs : HolFst σ} {r : PanItreePayload width} (m : Nat) :
    holCompFfi fs ((tau^[m]) (ret r)) = (ret r, fs.2) := by
  rw [holCompFfi_funpow]
  exact (holCompFfiSimps fs).1 r

private noncomputable def shMemLoadCont {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (kind : VarKind) (name : MlS)
    (wordAddress : RiscV.Word width) (sizeBytes eventBytes : List (BitVec 8)) :
    PanItreePayload width → HolPtree width := fun answer =>
  tau (holMrec hProgStep (ret (.inr (match answer with
    | .inl (.inl outcome) =>
        (some (.finalFfi (HolFinalEvent.mk
          (HolFfiName.sharedMem HolShmemOp.mappedRead) sizeBytes eventBytes outcome)),
          emptyLocalsBState state)
    | .inl (.inr newBytes) =>
        if newBytes.length = (HolByte.wordToBytes wordAddress false).length then
          (none, setKvarBState kind name
            (.val (.word (HolByte.wordOfBytes false 0 newBytes))) state)
        else
          (some (.finalFfi (HolFinalEvent.mk
            (HolFfiName.sharedMem HolShmemOp.mappedRead) sizeBytes eventBytes
            HolFfiOutcome.failed)), emptyLocalsBState state)
    | .inr _ => (some .error, state)))))

private theorem shMemLoadCont_final {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (kind : VarKind) (name : MlS)
    (wordAddress : RiscV.Word width) (sizeBytes eventBytes : List (BitVec 8)) :
    ∀ o : HolFfiOutcome, ∃ (e' : HolFinalEvent) (t : PanBStateFiniteExact width),
      shMemLoadCont state kind name wordAddress sizeBytes eventBytes (.inl (.inl o)) =
        tau (ret (.inr (some (.finalFfi e'), t) : PanItreePayload width)) := by
  intro o
  dsimp only [shMemLoadCont]
  simp only [holMrec_simps_ret]
  exact ⟨_, _, rfl⟩

private noncomputable def shMemStoreCont {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width)
    (sizeBytes eventBytes : List (BitVec 8)) :
    PanItreePayload width → HolPtree width := fun answer =>
  tau (holMrec hProgStep (ret (.inr (match answer with
    | .inl (.inl outcome) =>
        (some (.finalFfi (HolFinalEvent.mk
          (HolFfiName.sharedMem HolShmemOp.mappedWrite) sizeBytes eventBytes outcome)),
          state)
    | .inl (.inr newBytes) =>
        if newBytes.length = eventBytes.length then (none, state)
        else
          (some (.finalFfi (HolFinalEvent.mk
            (HolFfiName.sharedMem HolShmemOp.mappedWrite) sizeBytes eventBytes
            HolFfiOutcome.failed)), state)
    | .inr _ => (some .error, state)))))

private theorem shMemStoreCont_final {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width)
    (sizeBytes eventBytes : List (BitVec 8)) :
    ∀ o : HolFfiOutcome, ∃ (e' : HolFinalEvent) (t : PanBStateFiniteExact width),
      shMemStoreCont state sizeBytes eventBytes (.inl (.inl o)) =
        tau (ret (.inr (some (.finalFfi e'), t) : PanItreePayload width)) := by
  intro o
  dsimp only [shMemStoreCont]
  simp only [holMrec_simps_ret]
  exact ⟨_, _, rfl⟩

private noncomputable def extCallCont {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (functionName : MlS)
    (arrayAddress : RiscV.Word width)
    (configurationBytes arrayBytes : List (BitVec 8)) :
    PanItreePayload width → HolPtree width := fun answer =>
  tau (holMrec hProgStep (ret (.inr (match answer with
    | .inl (.inl outcome) =>
        (some (.finalFfi (HolFinalEvent.mk
          (HolFfiName.extCall functionName) configurationBytes arrayBytes outcome)),
          emptyLocalsBState state)
    | .inl (.inr newBytes) =>
        if newBytes.length = arrayBytes.length then
          (none, { state with memory :=
            (@panWriteBytearrayWord8HOL width ‹NeZero width› arrayAddress newBytes
              state.memory state.memaddrs
              (fun a => Classical.propDecidable (state.memaddrs a)) state.be) })
        else
          (some (.finalFfi (HolFinalEvent.mk
            (HolFfiName.extCall functionName) configurationBytes arrayBytes
            HolFfiOutcome.failed)), emptyLocalsBState state)
    | .inr _ => (some .error, state)))))

private theorem extCallCont_final {width : Nat} [NeZero width]
    (state : PanBStateFiniteExact width) (functionName : MlS)
    (arrayAddress : RiscV.Word width)
    (configurationBytes arrayBytes : List (BitVec 8)) :
    ∀ o : HolFfiOutcome, ∃ (e' : HolFinalEvent) (t : PanBStateFiniteExact width),
      extCallCont state functionName arrayAddress configurationBytes arrayBytes
          (.inl (.inl o)) =
        tau (ret (.inr (some (.finalFfi e'), t) : PanItreePayload width)) := by
  intro o
  dsimp only [extCallCont]
  simp only [holMrec_simps_ret]
  exact ⟨_, _, rfl⟩

private theorem holLtree_vis_final_of_cont {width : Nat} {σ : Type} [NeZero width]
    {fs : HolFst σ} {e : HolEv}
    {G : PanItreePayload width → HolPtree width} {X : HolOracleResult σ}
    (horacle : fs.1 e.1 fs.2 e.2.1 e.2.2 = X)
    (hXshape : (∃ (f : σ) (l : List (BitVec 8)),
        X = .ret f l ∧ e.2.2.length ≠ l.length) ∨
      ∃ f : HolFfiOutcome, X = .final f)
    (hCont : ∀ o : HolFfiOutcome, ∃ (e' : HolFinalEvent)
      (t : PanBStateFiniteExact width),
      G (.inl (.inl o)) =
        tau (ret (.inr (some (.finalFfi e'), t) : PanItreePayload width))) :
    ∃ (m : Nat) (r : PanItreePayload width),
      holLtree (γ := PanItreePayload width) fs (vis e G) = (tau^[m]) (ret r) ∧
        IsFinalFfiRet r := by
  rcases hXshape with ⟨f, l, hX, hlen⟩ | ⟨outcome, hX⟩
  · have hvis := holLtreeVis fs e.1 e.2.1 e.2.2 G
    rw [horacle, hX] at hvis
    simp only at hvis
    rw [ite_eq_right hlen] at hvis
    obtain ⟨e', t, hG⟩ := hCont .failed
    rw [hvis, hG, holLtreeTau, holLtreeRet]
    refine ⟨2, .inr (some (.finalFfi e'), t), ?_, ⟨e', t, rfl⟩⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  · have hvis := holLtreeVis fs e.1 e.2.1 e.2.2 G
    rw [horacle, hX] at hvis
    simp only at hvis
    obtain ⟨e', t, hG⟩ := hCont outcome
    rw [hvis, hG, holLtreeTau, holLtreeRet]
    refine ⟨2, .inr (some (.finalFfi e'), t), ?_, ⟨e', t, rfl⟩⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

private theorem finishTreeVis {width : Nat} {σ : Type} [NeZero width]
    {s : PanSemStateFiniteExact width σ} {a : HolEv}
    {g : PanItreePayload width → HolPtree width} {n : Nat}
    {X : HolOracleResult σ} {event : HolEv}
    {G : PanItreePayload width → HolPtree width} {tree : HolPtree width}
    (hTreeOrig : tree = (tau^[n]) (vis a g))
    (hM : vis event G = (tau^[n]) (vis a g))
    (hX : s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2 = X)
    (hXshape : (∃ (f : σ) (l : List (BitVec 8)),
        X = .ret f l ∧ a.2.2.length ≠ l.length) ∨
      ∃ f : HolFfiOutcome, X = .final f)
    (hGcont : ∀ o : HolFfiOutcome, ∃ (e' : HolFinalEvent)
      (t : PanBStateFiniteExact width),
      G (.inl (.inl o)) =
        tau (ret (.inr (some (.finalFfi e'), t) : PanItreePayload width))) :
    ∃ (m : Nat) (r : PanItreePayload width),
      holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState) tree =
        (tau^[m]) (ret r) ∧ IsFinalFfiRet r := by
  have hn : n = 0 := visTreeTauEq hM
  subst hn
  rw [Function.iterate_zero_apply] at hM hTreeOrig
  have he : event = a := (holVisInjEq.mp hM).1
  have hTreeVis : tree = vis event G := by
    rw [hTreeOrig, ← hM]
  have hXe : s.ffi.oracle event.1 s.ffi.ffiState event.2.1 event.2.2 = X := by
    rw [he]
    exact hX
  have hXshapeE := hXshape
  rw [← he] at hXshapeE
  rw [hTreeVis]
  exact holLtree_vis_final_of_cont
    (fs := (s.ffi.oracle, s.ffi.ffiState)) hXe hXshapeE hGcont

private theorem mrecVisNondivAux {width : Nat} {σ : Type} [NeZero width] [Nonempty σ]
    (n : Nat) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (a : HolEv) (g : PanItreePayload width → HolPtree width)
    (X : HolOracleResult σ)
    (hM : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s) =
      (tau^[n]) (vis a g))
    (hConst : ConstFfi p s)
    (hClock : s.clock = 0)
    (hX : s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2 = X)
    (hXshape : (∃ (f : σ) (l : List (BitVec 8)),
        X = .ret f l ∧ a.2.2.length ≠ l.length) ∨
      ∃ f : HolFfiOutcome, X = .final f) :
    ∃ (m : Nat) (r : PanItreePayload width),
      holLtree (γ := PanItreePayload width) (s.ffi.oracle, s.ffi.ffiState)
        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
        (tau^[m]) (ret r) ∧ IsFinalFfiRet r := by
  classical
  induction n using Nat.strongRecOn generalizing p s a g X with
  | ind n ih =>
    cases p with
    | skip =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).1] at hM
        exact (retNeTauIterVis hM).elim
    | annot tag text =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) tag text).2.2.2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «break» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «continue» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.2.2] at hM
        exact (retNeTauIterVis hM).elim
    | tick =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8))
          (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8))
          (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          (bstHOL s) (MlString.implode []) (MlString.implode [])).2.2.1] at hM
        exact (retNeTauIterVis hM).elim
    | «return» expression =>
        rw [holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8))
          expression (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | raise exceptionId expression =>
        rw [holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8))
          exceptionId expression (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | assign kind name value =>
        rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8))
          kind name value (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | primitive name operation arguments =>
        rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8))
          name operation arguments (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | store destination source =>
        rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | store32 destination source =>
        rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | storeByte destination source =>
        rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8))
          destination source (bstHOL s)] at hM
        repeat (split at hM)
        all_goals exact (retNeTauIterVis hM).elim
    | dec name shape initializer body =>
        rw [@holMrecDec width ‹NeZero width› name shape initializer body (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hInit : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) initializer with
        | none =>
            simp only [hInit] at hM
            exact (retNeTauIterVis hM).elim
        | some value =>
            simp only [hInit] at hM
            cases hs : shapeEqHOL (shapeOfHOLExact value) shape with
            | false =>
                simp only [hs, Bool.false_eq_true, ite_false] at hM
                exact (retNeTauIterVis hM).elim
            | true =>
                simp only [hs, ite_true] at hM
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    let sB : PanSemStateFiniteExact width σ :=
                      setVarHOLFinite name value s
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      ret (.inr (match x with
                        | .inl _ => (some .error, bstHOL s)
                        | .inr (result, state') =>
                            (result, { state' with
                              locals := PanSemStateFiniteExact.resVarHOLFinite
                                state'.locals (name, (bstHOL s).locals.lookup name) })))
                    have hbind' : holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (setVarBState name value (bstHOL s))) K =
                        (tau^[m]) (vis a g) := by
                      exact hbind
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (setVarBState name value (bstHOL s)))
                        K m a g hbind' with
                      ⟨gBody, hBodyVis, _⟩ | ⟨x, m', hBodyRet, hKvis, _⟩
                    · have hMbody : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          body (bstHOL sB) =
                          (tau^[m]) (vis a gBody) := by
                        have hb : bstHOL sB = setVarBState name value (bstHOL s) :=
                          bstHOL_setVar name value s
                        rw [hb]
                        exact hBodyVis
                      have hConstBody := constFfi_dec_body name shape initializer
                        body s value hInit hs hConst
                      have hClockBody : sB.clock = 0 := by
                        simp only [sB, setVarHOLFinite, hClock]
                      have hXBody : sB.ffi.oracle a.1 sB.ffi.ffiState a.2.1 a.2.2 = X := by
                        simpa only [sB, setVarHOLFinite] using hX
                      obtain ⟨mb, rb, hLb, hfinB⟩ :=
                        ih m (by omega) body sB a gBody X hMbody hConstBody hClockBody
                          hXBody hXshape
                      have hLb' : holLtree (γ := PanItreePayload width)
                          (s.ffi.oracle, s.ffi.ffiState)
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            body (bstHOL sB)) =
                          (tau^[mb]) (ret rb) ∧ IsFinalFfiRet rb := by
                        simpa only [sB, setVarHOLFinite] using And.intro hLb hfinB
                      obtain ⟨hLbTree, hfinB⟩ := hLb'
                      rcases hfinB with ⟨eF, tb, hrb⟩
                      let bodyT := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                        body (setVarBState name value (bstHOL s))
                      have hbstSB : bstHOL sB = setVarBState name value (bstHOL s) :=
                        bstHOL_setVar name value s
                      have hLbT : holLtree (γ := PanItreePayload width)
                          (s.ffi.oracle, s.ffi.ffiState) bodyT =
                          (tau^[mb]) (ret rb) := by
                        change holLtree (γ := PanItreePayload width)
                          (s.ffi.oracle, s.ffi.ffiState)
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            body (setVarBState name value (bstHOL s))) = _
                        rw [← hbstSB]
                        exact hLbTree
                      rw [hrb] at hLbT
                      let newLocals := PanSemStateFiniteExact.resVarHOLFinite
                        tb.locals (name, (bstHOL s).locals.lookup name)
                      let tK : PanBStateFiniteExact width := { tb with locals := newLocals }
                      have hKfinal : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                          holLtree (γ := PanItreePayload width)
                            ((s.ffi.oracle, s.ffi.ffiState).1,
                              (holCompFfi (s.ffi.oracle, s.ffi.ffiState) bodyT).2)
                            (K (.inr (some (.finalFfi eF), tb))) =
                            (tau^[m2]) (ret r2) ∧ IsFinalFfiRet r2 := by
                        refine ⟨0, .inr (some (.finalFfi eF), tK), ?_, ⟨eF, tK, rfl⟩⟩
                        rw [Function.iterate_zero_apply]
                        dsimp only [K]
                        rw [holLtreeRet]
                      have hParent : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (.dec name shape initializer body) (bstHOL s) =
                          tau (holBind bodyT K) := by
                        rw [@holMrecDec width ‹NeZero width› name shape initializer body
                          (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                        simp only [hInit, hs, ite_true]
                        rfl
                      rw [hParent]
                      exact holLtree_tau_final (holLtree_bind_final hLbT hKfinal)
                    · dsimp only [K] at hKvis
                      exact (retNeTauIterVis hKvis).elim
    | seq first second =>
        rw [holMrecSeq first second (bstHOL s)] at hM
        let K : PanItreePayload width → HolPtree width := fun x =>
          match x with
          | .inl _ => ret (.inr (some .error, bstHOL s))
          | .inr (result, state') =>
              match result with
              | none =>
                  tau (holBind (hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                    (fun a' => ret (.inr (match a' with
                      | .inl _ => (some .error, bstHOL s)
                      | .inr answer => answer))))
              | some result => ret (.inr (some result, state'))
        change tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            first (bstHOL s)) K) = (tau^[n]) (vis a g) at hM
        have hParent : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
            (.seq first second) (bstHOL s) =
            tau (holBind (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
              first (bstHOL s)) K) := by
          rw [holMrecSeq]
          dsimp only [K]
          rfl
        cases n with
        | zero =>
            rw [Function.iterate_zero_apply] at hM
            exact absurd hM (holTauNeVis _ a g)
        | succ m =>
            rw [Function.iterate_succ_apply'] at hM
            have hbind := tau_inj_eq hM
            rcases holBindFunpowVis
                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  first (bstHOL s)) K m a g hbind with
              ⟨gFirst, hFirstVis, _⟩ | ⟨x, m', hFirstRet, hKvis, _⟩
            · have hConstFirst := constFfi_seq_first first second s hConst
              obtain ⟨m1, r1, hL1, hfin1⟩ :=
                ih m (by omega) first s a gFirst X hFirstVis hConstFirst
                  hClock hX hXshape
              rcases hfin1 with ⟨eF, tb, hrb⟩
              rw [hrb] at hL1
              let r1' : PanItreePayload width := .inr (some (.finalFfi eF), tb)
              have hKtree : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                  holLtree (γ := PanItreePayload width)
                    ((s.ffi.oracle, s.ffi.ffiState).1,
                      (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          first (bstHOL s))).2)
                    (K r1') = (tau^[m2]) (ret r2) ∧ IsFinalFfiRet r2 := by
                refine ⟨0, .inr (some (.finalFfi eF), tb), ?_, ⟨eF, tb, rfl⟩⟩
                rw [Function.iterate_zero_apply]
                dsimp only [K, r1']
                rw [holLtreeRet]
              have hBind := holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                (body := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                  first (bstHOL s)) (K := K) (r := r1') hL1 hKtree
              rw [hParent]
              exact holLtree_tau_final hBind
            · obtain ⟨y, hy⟩ := holMrecFunpowRetINR first (bstHOL s) m' x hFirstRet
              rw [hy] at hKvis
              rcases y with ⟨resFirst, state'⟩
              cases resFirst with
              | some res =>
                  dsimp only [K] at hKvis
                  exact (retNeTauIterVis hKvis).elim
              | none =>
                  dsimp only [K] at hKvis
                  cases hsub : m - m' with
                  | zero =>
                      rw [hsub, Function.iterate_zero_apply] at hKvis
                      exact absurd hKvis (holTauNeVis _ a g)
                  | succ j =>
                      rw [hsub, Function.iterate_succ_apply'] at hKvis
                      have hbind2 := tau_inj_eq hKvis
                      let K2 : PanItreePayload width → HolPtree width := fun a' =>
                        ret (.inr (match a' with
                          | .inl _ => (some .error, bstHOL s)
                          | .inr answer => answer))
                      have hbind2' : holBind
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state') K2 =
                          (tau^[j]) (vis a g) := by
                        exact hbind2
                      rcases holBindFunpowVis
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second state') K2 j a g hbind2' with
                        ⟨gSecond, hSecondVis, _⟩ |
                        ⟨z, j', hSecondRet, hK2vis, _⟩
                      · let s2 : PanSemStateFiniteExact width σ := extHOL state' 0 s.ffi
                        have hMSecond : hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            second (bstHOL s2) = (tau^[j]) (vis a gSecond) := by
                          simpa [s2, bstHOL_extHOL] using hSecondVis
                        have hFirstRet' : hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            first (bstHOL s) =
                            (tau^[m']) (ret (.inr (none, state'))) := by
                          simpa [hy] using hFirstRet
                        have hConstSecond := constFfi_seq_second_of_ret
                          first second s m' state' hClock hConst hFirstRet'
                        have hClockSecond : s2.clock = 0 := rfl
                        have hXSecond : s2.ffi.oracle a.1 s2.ffi.ffiState
                            a.2.1 a.2.2 = X := by
                          simpa [s2, extHOL] using hX
                        obtain ⟨m2, r2, hL2, hfin2⟩ :=
                          ih j (by omega) second s2 a gSecond X hMSecond
                            hConstSecond hClockSecond hXSecond hXshape
                        rcases hfin2 with ⟨e2, t2, hr2⟩
                        rw [hr2] at hL2
                        let r2' : PanItreePayload width :=
                          .inr (some (.finalFfi e2), t2)
                        have hK2tree : ∃ (m3 : Nat) (r3 : PanItreePayload width),
                            holLtree (γ := PanItreePayload width)
                              ((s.ffi.oracle, s.ffi.ffiState).1,
                                (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                    second state')).2)
                              (K2 r2') = (tau^[m3]) (ret r3) ∧
                                IsFinalFfiRet r3 := by
                          refine ⟨0, .inr (some (.finalFfi e2), t2), ?_,
                            ⟨e2, t2, rfl⟩⟩
                          rw [Function.iterate_zero_apply]
                          dsimp only [K2, r2']
                          rw [holLtreeRet]
                        have hbs2 : bstHOL s2 = state' :=
                          bstHOL_extHOL state' 0 s.ffi
                        have hffi2 : s2.ffi = s.ffi := rfl
                        have hL2' : holLtree (γ := PanItreePayload width)
                            (s.ffi.oracle, s.ffi.ffiState)
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              second state') =
                            (tau^[m2]) (ret r2') := by
                          simpa only [r2', hbs2, hffi2] using hL2
                        have hBindSecond :=
                          holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                            (body := hProgMrec
                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                              second state') (K := K2) (r := r2') hL2' hK2tree
                        have hLFirst : holLtree (γ := PanItreePayload width)
                            (s.ffi.oracle, s.ffi.ffiState)
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              first (bstHOL s)) =
                            (tau^[m']) (ret (.inr ((none :
                              Option (PanSemResultExact width)), state'))) := by
                          have ht : hProgMrec
                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                              first (bstHOL s) =
                              (tau^[m']) (ret (.inr (none, state'))) := by
                            simpa [hy] using hFirstRet
                          rw [ht, holLtreeFunpowTau, holLtreeRet]
                        have hKxTree : K (.inr ((none :
                            Option (PanSemResultExact width)), state')) =
                            tau (holBind (hProgMrec
                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                              second state') K2) := by
                          dsimp only [K, K2]
                          rfl
                        have hKxFinal : ∃ (m3 : Nat) (r3 : PanItreePayload width),
                            holLtree (γ := PanItreePayload width)
                              ((s.ffi.oracle, s.ffi.ffiState).1,
                                (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                  (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                    first (bstHOL s))).2)
                              (K (.inr ((none :
                                Option (PanSemResultExact width)), state'))) =
                              (tau^[m3]) (ret r3) ∧ IsFinalFfiRet r3 := by
                          have hcomp : ((s.ffi.oracle, s.ffi.ffiState).1,
                              (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                  first (bstHOL s))).2) =
                              (s.ffi.oracle, s.ffi.ffiState) := by
                            have htree : hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                first (bstHOL s) =
                                (tau^[m']) (ret (.inr (none, state'))) := by
                              simpa [hy] using hFirstRet
                            rw [htree, holCompFfi_tauRet]
                          rw [hcomp, hKxTree]
                          exact holLtree_tau_final hBindSecond
                        have hBindFirst :=
                          holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                            (body := hProgMrec
                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                              first (bstHOL s)) (K := K)
                            (r := .inr ((none : Option (PanSemResultExact width)),
                              state')) hLFirst hKxFinal
                        rw [hParent]
                        exact holLtree_tau_final hBindFirst
                      · dsimp only [K2] at hK2vis
                        exact (retNeTauIterVis hK2vis).elim
    | ite guard thenBranch elseBranch =>
        rw [@holMrecIf width ‹NeZero width› guard thenBranch elseBranch (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
        | none =>
            simp only [hg] at hM
            exact (retNeTauIterVis hM).elim
        | some v =>
            simp only [hg] at hM
            cases v with
            | val wv =>
                cases wv with
                | word w =>
                    dsimp only at hM
                    let branch : ProgHOL width :=
                      if w ≠ 0 then thenBranch else elseBranch
                    let K : PanItreePayload width → HolPtree width := fun x =>
                      ret (.inr (match x with
                        | .inl _ => (some .error, bstHOL s)
                        | .inr answer => answer))
                    have hParent : hProgMrec
                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                        (.ite guard thenBranch elseBranch) (bstHOL s) =
                        tau (holBind (hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          branch (bstHOL s)) K) := by
                      rw [@holMrecIf width ‹NeZero width› guard thenBranch elseBranch
                        (bstHOL s)
                        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                      simp only [hg]
                      dsimp only [branch, K]
                      rfl
                    cases n with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hM
                        exact absurd hM (holTauNeVis _ a g)
                    | succ m =>
                        rw [Function.iterate_succ_apply'] at hM
                        have hbind := tau_inj_eq hM
                        rcases holBindFunpowVis
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (if w ≠ 0 then thenBranch else elseBranch) (bstHOL s))
                            (fun a => ret (.inr (match a with
                              | .inl _ => (some .error, bstHOL s)
                              | .inr answer => answer))) m a g hbind with
                          ⟨gBranch, hBranchVis, _⟩ |
                          ⟨x, m', hBranchRet, hKvis, _⟩
                        · have hConstBranch := constFfi_ite_branch guard
                            thenBranch elseBranch s w hg hConst
                          obtain ⟨m1, r1, hL1, hfin1⟩ :=
                            ih m (by omega) branch s a gBranch X
                              (by simpa only [branch] using hBranchVis)
                              hConstBranch hClock hX hXshape
                          rcases hfin1 with ⟨eF, tb, hrb⟩
                          rw [hrb] at hL1
                          let r1' : PanItreePayload width :=
                            .inr (some (.finalFfi eF), tb)
                          have hKtree : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                              holLtree (γ := PanItreePayload width)
                                ((s.ffi.oracle, s.ffi.ffiState).1,
                                  (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                    (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      branch (bstHOL s))).2)
                                (K r1') = (tau^[m2]) (ret r2) ∧
                                  IsFinalFfiRet r2 := by
                            refine ⟨0, .inr (some (.finalFfi eF), tb), ?_,
                              ⟨eF, tb, rfl⟩⟩
                            rw [Function.iterate_zero_apply]
                            dsimp only [K, r1']
                            rw [holLtreeRet]
                          have hBind :=
                            holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                              (body := hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                branch (bstHOL s)) (K := K) (r := r1') hL1 hKtree
                          rw [hParent]
                          exact holLtree_tau_final hBind
                        · exact (retNeTauIterVis hKvis).elim
            | rStruct _ =>
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                exact (retNeTauIterVis hM).elim
    | «while» guard body =>
        rw [@holMrecWhile width ‹NeZero width› guard body (bstHOL s)
          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))] at hM
        cases hg : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) guard with
        | none =>
            simp only [hg] at hM
            exact (retNeTauIterVis hM).elim
        | some v =>
            simp only [hg] at hM
            cases v with
            | val wv =>
                cases wv with
                | word w =>
                    dsimp only at hM
                    by_cases hw : w = 0
                    · simp only [hw, ite_true] at hM
                      exact (retNeTauIterVis hM).elim
                    · simp only [hw, ite_false] at hM
                      let K : PanItreePayload width → HolPtree width := fun x =>
                        match x with
                        | .inl _ => ret (.inr (some .error, bstHOL s))
                        | .inr (result, state') =>
                            match result with
                            | none => tau (hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                (.while guard body) state')
                            | some .break => ret (.inr (none, state'))
                            | some .continue => tau (hProgMrec
                                (β := HolFfiOutcome ⊕ List (BitVec 8))
                                (.while guard body) state')
                            | _ => ret (.inr (result, state'))
                      have hParent : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          (.while guard body) (bstHOL s) =
                          tau (holBind (hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            body (bstHOL s)) K) := by
                        rw [@holMrecWhile width ‹NeZero width› guard body (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))]
                        simp only [hg]
                        simp only [hw, ite_false]
                        dsimp only [K]
                        rfl
                      cases n with
                      | zero =>
                          rw [Function.iterate_zero_apply] at hM
                          exact absurd hM (holTauNeVis _ a g)
                      | succ m =>
                          rw [Function.iterate_succ_apply'] at hM
                          have hbind := tau_inj_eq hM
                          rcases holBindFunpowVis
                              (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                body (bstHOL s)) K m a g hbind with
                            ⟨gBody, hBodyVis, _⟩ |
                            ⟨x, m', hBodyRet, hKvis, _⟩
                          · have hConstBody := constFfi_while_body guard body
                              s w hg hw hConst
                            obtain ⟨m1, r1, hL1, hfin1⟩ :=
                              ih m (by omega) body s a gBody X
                                hBodyVis hConstBody hClock hX hXshape
                            rcases hfin1 with ⟨eF, tb, hrb⟩
                            rw [hrb] at hL1
                            let r1' : PanItreePayload width :=
                              .inr (some (.finalFfi eF), tb)
                            have hKtree : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                                holLtree (γ := PanItreePayload width)
                                  ((s.ffi.oracle, s.ffi.ffiState).1,
                                    (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        body (bstHOL s))).2)
                                  (K r1') = (tau^[m2]) (ret r2) ∧
                                    IsFinalFfiRet r2 := by
                              refine ⟨0, .inr (some (.finalFfi eF), tb), ?_,
                                ⟨eF, tb, rfl⟩⟩
                              rw [Function.iterate_zero_apply]
                              dsimp only [K, r1']
                              rw [holLtreeRet]
                            have hBind :=
                              holLtree_bind_final
                                (fs := (s.ffi.oracle, s.ffi.ffiState))
                                (body := hProgMrec
                                  (β := HolFfiOutcome ⊕ List (BitVec 8))
                                  body (bstHOL s)) (K := K) (r := r1')
                                hL1 hKtree
                            rw [hParent]
                            exact holLtree_tau_final hBind
                          · obtain ⟨y, hy⟩ :=
                              holMrecFunpowRetINR body (bstHOL s) m' x hBodyRet
                            rw [hy] at hKvis
                            rcases y with ⟨resBody, state'⟩
                            cases resBody with
                            | none =>
                                dsimp only [K] at hKvis
                                cases hsub : m - m' with
                                | zero =>
                                    rw [hsub, Function.iterate_zero_apply] at hKvis
                                    exact absurd hKvis (holTauNeVis _ a g)
                                | succ j =>
                                    rw [hsub, Function.iterate_succ_apply'] at hKvis
                                    have hbindWhile := tau_inj_eq hKvis
                                    let s2 : PanSemStateFiniteExact width σ :=
                                      extHOL state' 0 s.ffi
                                    have hWhileVis : hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.while guard body) (bstHOL s2) =
                                        (tau^[j]) (vis a g) := by
                                      simpa [s2, bstHOL_extHOL] using hbindWhile
                                    have hBodyRet' : hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        body (bstHOL s) =
                                        (tau^[m'])
                                          (ret (.inr (none, state'))) := by
                                      simpa [hy] using hBodyRet
                                    have hConstWhile := constFfi_while_recurse
                                      guard body s w state' m' none (Or.inl rfl)
                                      hClock hg hw hConst hBodyRet'
                                    have hClock2 : s2.clock = 0 := rfl
                                    have hX2 : s2.ffi.oracle a.1 s2.ffi.ffiState
                                        a.2.1 a.2.2 = X := by
                                      simpa [s2, extHOL] using hX
                                    obtain ⟨mw, rwL, hLw, hfinW⟩ :=
                                      ih j (by omega) (.while guard body) s2
                                        a g X hWhileVis hConstWhile hClock2 hX2 hXshape
                                    let bodyT := hProgMrec
                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      body (bstHOL s)
                                    have htBody : bodyT =
                                        (tau^[m']) (ret (.inr (none, state'))) := by
                                      simpa [hy] using hBodyRet
                                    have hLbody : holLtree
                                        (γ := PanItreePayload width)
                                        (s.ffi.oracle, s.ffi.ffiState) bodyT =
                                        (tau^[m'])
                                          (ret (.inr (none, state'))) := by
                                      rw [htBody, holLtreeFunpowTau, holLtreeRet]
                                    have hcomp : ((s.ffi.oracle, s.ffi.ffiState).1,
                                        (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                          bodyT).2) =
                                        (s.ffi.oracle, s.ffi.ffiState) := by
                                      rw [htBody, holCompFfi_tauRet]
                                    have hLw' : holLtree
                                        (γ := PanItreePayload width)
                                        (s.ffi.oracle, s.ffi.ffiState)
                                        (hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          (.while guard body) state') =
                                        (tau^[mw]) (ret rwL) := by
                                      have hbs : bstHOL s2 = state' :=
                                        bstHOL_extHOL state' 0 s.ffi
                                      have hffi : s2.ffi = s.ffi := rfl
                                      simpa only [hbs, hffi] using hLw
                                    have hKxTree : K (.inr ((none :
                                        Option (PanSemResultExact width)), state')) =
                                        tau (hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          (.while guard body) state') := by
                                      dsimp only [K]
                                    have hKxFinal : ∃ (m3 : Nat)
                                        (r3 : PanItreePayload width),
                                        holLtree (γ := PanItreePayload width)
                                          ((s.ffi.oracle, s.ffi.ffiState).1,
                                            (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                              bodyT).2)
                                          (K (.inr ((none :
                                            Option (PanSemResultExact width)), state'))) =
                                          (tau^[m3]) (ret r3) ∧
                                            IsFinalFfiRet r3 := by
                                      rw [hcomp, hKxTree]
                                      exact holLtree_tau_final
                                        ⟨mw, rwL, hLw', hfinW⟩
                                    have hBind :=
                                      holLtree_bind_final
                                        (fs := (s.ffi.oracle, s.ffi.ffiState))
                                        (body := bodyT) (K := K)
                                        (r := .inr ((none :
                                          Option (PanSemResultExact width)), state'))
                                        hLbody hKxFinal
                                    rw [hParent]
                                    exact holLtree_tau_final hBind
                            | some r =>
                                cases r with
                                | «continue» =>
                                    dsimp only [K] at hKvis
                                    cases hsub : m - m' with
                                    | zero =>
                                        rw [hsub, Function.iterate_zero_apply] at hKvis
                                        exact absurd hKvis (holTauNeVis _ a g)
                                    | succ j =>
                                        rw [hsub, Function.iterate_succ_apply'] at hKvis
                                        have hbindWhile := tau_inj_eq hKvis
                                        let s2 : PanSemStateFiniteExact width σ :=
                                          extHOL state' 0 s.ffi
                                        have hWhileVis : hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            (.while guard body) (bstHOL s2) =
                                            (tau^[j]) (vis a g) := by
                                          simpa [s2, bstHOL_extHOL] using hbindWhile
                                        have hBodyRet' : hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            body (bstHOL s) =
                                            (tau^[m'])
                                              (ret (.inr (some .continue, state'))) := by
                                          simpa [hy] using hBodyRet
                                        have hConstWhile := constFfi_while_recurse
                                          guard body s w state' m'
                                          (some .continue) (Or.inr rfl)
                                          hClock hg hw hConst hBodyRet'
                                        have hClock2 : s2.clock = 0 := rfl
                                        have hX2 : s2.ffi.oracle a.1 s2.ffi.ffiState
                                            a.2.1 a.2.2 = X := by
                                          simpa [s2, extHOL] using hX
                                        obtain ⟨mw, rwL, hLw, hfinW⟩ :=
                                          ih j (by omega) (.while guard body) s2
                                            a g X hWhileVis hConstWhile hClock2 hX2 hXshape
                                        let bodyT := hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          body (bstHOL s)
                                        have htBody : bodyT =
                                            (tau^[m'])
                                              (ret (.inr (some .continue, state'))) := by
                                          simpa [hy] using hBodyRet
                                        have hLbody : holLtree
                                            (γ := PanItreePayload width)
                                            (s.ffi.oracle, s.ffi.ffiState) bodyT =
                                            (tau^[m'])
                                              (ret (.inr (some .continue, state'))) := by
                                          rw [htBody, holLtreeFunpowTau, holLtreeRet]
                                        have hcomp : ((s.ffi.oracle, s.ffi.ffiState).1,
                                            (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                              bodyT).2) =
                                            (s.ffi.oracle, s.ffi.ffiState) := by
                                          rw [htBody, holCompFfi_tauRet]
                                        have hLw' : holLtree
                                            (γ := PanItreePayload width)
                                            (s.ffi.oracle, s.ffi.ffiState)
                                            (hProgMrec
                                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                                              (.while guard body) state') =
                                            (tau^[mw]) (ret rwL) := by
                                          have hbs : bstHOL s2 = state' :=
                                            bstHOL_extHOL state' 0 s.ffi
                                          have hffi : s2.ffi = s.ffi := rfl
                                          simpa only [hbs, hffi] using hLw
                                        have hKxTree : K (.inr (some (.continue),
                                            state')) =
                                            tau (hProgMrec
                                              (β := HolFfiOutcome ⊕ List (BitVec 8))
                                              (.while guard body) state') := by
                                          dsimp only [K]
                                        have hKxFinal : ∃ (m3 : Nat)
                                            (r3 : PanItreePayload width),
                                            holLtree (γ := PanItreePayload width)
                                              ((s.ffi.oracle, s.ffi.ffiState).1,
                                                (holCompFfi
                                                  (s.ffi.oracle, s.ffi.ffiState)
                                                  bodyT).2)
                                              (K (.inr (some (.continue),
                                                state'))) =
                                              (tau^[m3]) (ret r3) ∧
                                                IsFinalFfiRet r3 := by
                                          rw [hcomp, hKxTree]
                                          exact holLtree_tau_final
                                            ⟨mw, rwL, hLw', hfinW⟩
                                        have hBind :=
                                          holLtree_bind_final
                                            (fs := (s.ffi.oracle, s.ffi.ffiState))
                                            (body := bodyT) (K := K)
                                            (r := .inr ((some (.continue), state')))
                                            hLbody hKxFinal
                                        rw [hParent]
                                        exact holLtree_tau_final hBind
                                | «break» =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | error =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | timeOut =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | returned value =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | exception exceptionId exceptionValue =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
                                | finalFfi event =>
                                    dsimp only [K] at hKvis
                                    exact (retNeTauIterVis hKvis).elim
            | rStruct _ =>
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                exact (retNeTauIterVis hM).elim
    | call callType functionName arguments =>
        rw [holMrecCall callType functionName arguments (bstHOL s)] at hM
        cases hm : arguments.mapM (evalBStateHOLFinite (bstHOL s)) with
        | none =>
            simp only [hm] at hM
            exact (retNeTauIterVis hM).elim
        | some args =>
            simp only [hm] at hM
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                (bstHOL s).code functionName args with
            | none =>
                simp only [hl] at hM
                exact (retNeTauIterVis hM).elim
            | some entry =>
                obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                simp only [hl] at hM
                let calleeState : PanBStateFiniteExact width :=
                  { bstHOL s with locals := newLocals }
                let K : PanItreePayload width → HolPtree width := fun x =>
                  holMrec hProgStep
                    (hHandleCallRet callType returnShape (bstHOL s) x)
                have hParent : hProgMrec
                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (.call callType functionName arguments) (bstHOL s) =
                    tau (holBind (hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                      calleeProgram calleeState) K) := by
                  rw [holMrecCall callType functionName arguments (bstHOL s)]
                  simp only [hm, hl]
                  dsimp only [K, calleeState]
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    have hmClass : arguments.mapM (fun e =>
                        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          e) = some args := by
                      simpa only [holMapMEvalClassical] using hm
                    have hArgs : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args := by
                      rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact,
                        evalList_bstate_classical]
                      exact hmClass
                    have hLook : PanSemStateFiniteExact.lookupCodeHOLFinite
                        s.code.lookup functionName args =
                        some (calleeProgram, newLocals, returnShape) := by
                      simpa only [lookupCodeCanonicalHOL, bstHOL] using hl
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram calleeState)
                        K m a g hbind with
                      ⟨gCallee, hCalleeVis, _⟩ |
                      ⟨x, m', hCalleeRet, hKvis, _⟩
                    · have hConstCallee := constFfi_call_callee callType functionName
                        arguments s args calleeProgram newLocals returnShape
                        hClock hArgs hLook hConst
                      let sCallee : PanSemStateFiniteExact width σ :=
                        extHOL calleeState 0 s.ffi
                      have hMcallee : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL sCallee) =
                          (tau^[m]) (vis a gCallee) := by
                        simpa only [sCallee, calleeState, bstHOL_extHOL] using hCalleeVis
                      have hClockCallee : sCallee.clock = 0 := rfl
                      have hXCallee : sCallee.ffi.oracle a.1 sCallee.ffi.ffiState
                          a.2.1 a.2.2 = X := by
                        simpa only [sCallee, extHOL] using hX
                      obtain ⟨m1, r1, hL1, hfin1⟩ :=
                        ih m (by omega) calleeProgram sCallee a gCallee X
                          hMcallee hConstCallee hClockCallee hXCallee hXshape
                      rcases hfin1 with ⟨eF, tb, hrb⟩
                      rw [hrb] at hL1
                      let r1' : PanItreePayload width :=
                        .inr (some (.finalFfi eF), tb)
                      have hL1' : holLtree (γ := PanItreePayload width)
                          (s.ffi.oracle, s.ffi.ffiState)
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram calleeState) =
                          (tau^[m1]) (ret r1') := by
                        have hbs : bstHOL sCallee = calleeState :=
                          bstHOL_extHOL calleeState 0 s.ffi
                        have hffi : sCallee.ffi = s.ffi := rfl
                        simpa only [r1', hbs, hffi] using hL1
                      have hKtree : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                          holLtree (γ := PanItreePayload width)
                            ((s.ffi.oracle, s.ffi.ffiState).1,
                              (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                  calleeProgram calleeState)).2)
                            (K r1') = (tau^[m2]) (ret r2) ∧
                              IsFinalFfiRet r2 := by
                        refine ⟨0, .inr (some (.finalFfi eF),
                          emptyLocalsBState tb), ?_, ⟨eF, _, rfl⟩⟩
                        rw [Function.iterate_zero_apply]
                        dsimp only [K, r1']
                        rw [holMrecHandleCallRetLemma]
                        dsimp only
                        rw [holLtreeRet]
                      have hBind :=
                        holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                          (body := hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram calleeState) (K := K) (r := r1')
                          hL1' hKtree
                      rw [hParent]
                      exact holLtree_tau_final hBind
                    · obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
                        calleeState m' x hCalleeRet
                      rw [hy] at hKvis hCalleeRet
                      rcases y with ⟨result, state'⟩
                      dsimp only [K] at hKvis
                      rw [holMrecHandleCallRetLemma callType returnShape (bstHOL s)
                        (.inr (result, state'))] at hKvis
                      cases result with
                      | none =>
                          exact (retNeTauIterVis hKvis).elim
                      | some res =>
                          cases res with
                          | returned returnValue =>
                              dsimp only at hKvis
                              cases hs : shapeEqHOL (shapeOfHOLExact returnValue)
                                  returnShape with
                              | false =>
                                  simp only [hs] at hKvis
                                  exact (retNeTauIterVis hKvis).elim
                              | true =>
                                  simp only [hs] at hKvis
                                  cases callType with
                                  | none =>
                                      exact (retNeTauIterVis hKvis).elim
                                  | some inner =>
                                      rcases inner with ⟨kindOpt, handlerOpt⟩
                                      cases kindOpt with
                                      | none =>
                                          exact (retNeTauIterVis hKvis).elim
                                      | some binding =>
                                          rcases binding with ⟨kind, name⟩
                                          cases hv : isValidValueBState (bstHOL s)
                                              kind name returnValue with
                                          | true =>
                                              simp only [hv, ite_true] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                                          | false =>
                                              simp only [hv, Bool.false_eq_true,
                                                ite_false] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                          | exception eid exn =>
                              dsimp only at hKvis
                              cases callType with
                              | none =>
                                  exact (retNeTauIterVis hKvis).elim
                              | some inner =>
                                  rcases inner with ⟨returnsOpt, handlerOpt⟩
                                  cases handlerOpt with
                                  | none =>
                                      exact (retNeTauIterVis hKvis).elim
                                  | some handlerInfo =>
                                      rcases handlerInfo with
                                        ⟨handlerId, handlerVar, handlerProgram⟩
                                      dsimp only at hKvis
                                      by_cases he : eid = handlerId
                                      · rw [ite_eq_left he] at hKvis
                                        cases hsl : (bstHOL s).eshapes.lookup eid with
                                        | none =>
                                            simp only [hsl] at hKvis
                                            exact (retNeTauIterVis hKvis).elim
                                        | some sh =>
                                            rw [hsl] at hKvis
                                            dsimp only at hKvis
                                            by_cases hcond :
                                              (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                                isValidValueBState (bstHOL s) .local
                                                  handlerVar exn = true)
                                            · have hc1 := hcond.1
                                              have hc2 := hcond.2
                                              simp only [hc1, hc2, and_self,
                                                ite_true] at hKvis
                                              cases hrem : m - m' with
                                              | zero =>
                                                  rw [hrem, Function.iterate_zero_apply]
                                                    at hKvis
                                                  exact absurd hKvis
                                                    (holTauNeVis _ a g)
                                              | succ j =>
                                                  rw [hrem, Function.iterate_succ_apply']
                                                    at hKvis
                                                  have hbindH := tau_inj_eq hKvis
                                                  let handlerState : PanBStateFiniteExact width :=
                                                    setVarBState handlerVar exn
                                                      { state' with locals := s.locals }
                                                  let K' : PanItreePayload width →
                                                      HolPtree width := fun x =>
                                                    holMrec hProgStep
                                                      (ret (.inr (match x with
                                                        | .inl _ => (some .error, state')
                                                        | .inr answer' => answer')))
                                                  have hbindH' : holBind
                                                      (hProgMrec
                                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                        handlerProgram handlerState) K' =
                                                      (tau^[j]) (vis a g) := by
                                                    exact hbindH
                                                  have hShapeLook :
                                                      s.eshapes.lookup eid = some sh := by
                                                    simpa only [bstHOL] using hsl
                                                  have hShapeEq : shapeOfHOLExact exn = sh :=
                                                    (shapeEqHOL_eq_true _ _).mp hc1
                                                  have hValid : isValidValueHOLExact
                                                      s.toExact .local handlerVar exn =
                                                        true := by
                                                    rw [← isValidValueHOLFinite_eq]
                                                    rw [isValidValueBst]
                                                    exact hc2
                                                  have hConstHandler :=
                                                    constFfi_call_handler_of_exception
                                                      (callType := some (returnsOpt,
                                                        some (handlerId, handlerVar,
                                                          handlerProgram)))
                                                      (fname := functionName)
                                                      (argexps := arguments) (s := s)
                                                      (args := args)
                                                      (calleeProgram := calleeProgram)
                                                      (newLocals := newLocals)
                                                      (returnShape := returnShape)
                                                      (state' := state') (m := m')
                                                      (eid := eid) (exn := exn)
                                                      (returnsOpt := returnsOpt)
                                                      (handlerId := handlerId)
                                                      (handlerVar := handlerVar)
                                                      (handlerProgram := handlerProgram)
                                                      (sh := sh)
                                                      hClock hArgs hLook rfl hCalleeRet
                                                      he hShapeLook hShapeEq hValid hConst
                                                  rcases holBindFunpowVis
                                                      (hProgMrec
                                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                        handlerProgram handlerState) K' j a g
                                                        hbindH' with
                                                    ⟨gHandler, hHandlerVis, _⟩ |
                                                    ⟨z, j', hHandlerRet, hK'vis, _⟩
                                                  · let sHandler :
                                                        PanSemStateFiniteExact width σ :=
                                                      extHOL handlerState 0 s.ffi
                                                    have hbstHandler : bstHOL sHandler =
                                                        handlerState :=
                                                      bstHOL_extHOL handlerState 0 s.ffi
                                                    have hMHandler : hProgMrec
                                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                        handlerProgram (bstHOL sHandler) =
                                                        (tau^[j]) (vis a gHandler) := by
                                                      rw [hbstHandler]
                                                      exact hHandlerVis
                                                    have hClockHandler : sHandler.clock = 0 :=
                                                      rfl
                                                    have hXHandler : sHandler.ffi.oracle a.1
                                                        sHandler.ffi.ffiState a.2.1 a.2.2 =
                                                        X := by
                                                      simpa only [sHandler, extHOL] using hX
                                                    obtain ⟨mh, rh, hLh, hfinH⟩ :=
                                                      ih j (by omega) handlerProgram
                                                        sHandler a gHandler X hMHandler
                                                        hConstHandler hClockHandler hXHandler
                                                        hXshape
                                                    rcases hfinH with ⟨eh, th, hrh⟩
                                                    rw [hrh] at hLh
                                                    let rh' : PanItreePayload width :=
                                                      .inr (some (.finalFfi eh), th)
                                                    have hLh' : holLtree
                                                        (γ := PanItreePayload width)
                                                        (s.ffi.oracle, s.ffi.ffiState)
                                                        (hProgMrec
                                                          (β := HolFfiOutcome ⊕ List
                                                            (BitVec 8))
                                                          handlerProgram handlerState) =
                                                        (tau^[mh]) (ret rh') := by
                                                      have hffi : sHandler.ffi = s.ffi :=
                                                        rfl
                                                      simpa only [rh', hbstHandler, hffi]
                                                        using hLh
                                                    have hK'tree : ∃ (m2 : Nat)
                                                        (r2 : PanItreePayload width),
                                                        holLtree
                                                          (γ := PanItreePayload width)
                                                          ((s.ffi.oracle,
                                                            s.ffi.ffiState).1,
                                                            (holCompFfi
                                                              (s.ffi.oracle,
                                                                s.ffi.ffiState)
                                                              (hProgMrec
                                                                (β := HolFfiOutcome ⊕ List
                                                                  (BitVec 8))
                                                                handlerProgram
                                                                handlerState)).2)
                                                          (K' rh') =
                                                          (tau^[m2]) (ret r2) ∧
                                                            IsFinalFfiRet r2 := by
                                                      refine ⟨0, rh', ?_, ⟨eh, th, rfl⟩⟩
                                                      rw [Function.iterate_zero_apply]
                                                      dsimp only [K', rh']
                                                      rw [holMrec_simps_ret, holLtreeRet]
                                                    have hBindHandler :=
                                                      holLtree_bind_final
                                                        (fs := (s.ffi.oracle,
                                                          s.ffi.ffiState))
                                                        (body := hProgMrec
                                                          (β := HolFfiOutcome ⊕ List
                                                            (BitVec 8))
                                                          handlerProgram handlerState)
                                                        (K := K') (r := rh') hLh' hK'tree
                                                    have htCallee : hProgMrec
                                                        (β := HolFfiOutcome ⊕ List
                                                          (BitVec 8))
                                                        calleeProgram calleeState =
                                                        (tau^[m'])
                                                          (ret (.inr (some
                                                            (.exception eid exn),
                                                            state'))) := hCalleeRet
                                                    have hLcalleeRet : holLtree
                                                        (γ := PanItreePayload width)
                                                        (s.ffi.oracle, s.ffi.ffiState)
                                                        (hProgMrec
                                                          (β := HolFfiOutcome ⊕ List
                                                            (BitVec 8))
                                                          calleeProgram calleeState) =
                                                        (tau^[m'])
                                                          (ret (.inr (some
                                                            (.exception eid exn),
                                                            state'))) := by
                                                      rw [htCallee, holLtreeFunpowTau,
                                                        holLtreeRet]
                                                    have hcompCallee :
                                                        ((s.ffi.oracle,
                                                          s.ffi.ffiState).1,
                                                          (holCompFfi
                                                            (s.ffi.oracle,
                                                              s.ffi.ffiState)
                                                            (hProgMrec
                                                              (β := HolFfiOutcome ⊕ List
                                                                (BitVec 8))
                                                              calleeProgram
                                                              calleeState)).2) =
                                                          (s.ffi.oracle,
                                                            s.ffi.ffiState) := by
                                                      rw [htCallee, holCompFfi_tauRet]
                                                    have hKxTree : K (.inr (some
                                                        (.exception eid exn), state')) =
                                                        tau (holBind (hProgMrec
                                                          (β := HolFfiOutcome ⊕ List
                                                            (BitVec 8))
                                                          handlerProgram handlerState) K') := by
                                                      dsimp only [K, K', handlerState]
                                                      rw [holMrecHandleCallRetLemma]
                                                      dsimp only
                                                      rw [ite_eq_left he]
                                                      rw [hsl]
                                                      dsimp only
                                                      simp only [hc1, hc2, and_self,
                                                        ite_true]
                                                      rfl
                                                    have hKxFinal : ∃ (m2 : Nat)
                                                        (r2 : PanItreePayload width),
                                                        holLtree
                                                          (γ := PanItreePayload width)
                                                          ((s.ffi.oracle,
                                                            s.ffi.ffiState).1,
                                                            (holCompFfi
                                                              (s.ffi.oracle,
                                                                s.ffi.ffiState)
                                                              (hProgMrec
                                                                (β := HolFfiOutcome ⊕ List
                                                                  (BitVec 8))
                                                                calleeProgram
                                                                calleeState)).2)
                                                          (K (.inr (some
                                                            (.exception eid exn),
                                                            state'))) =
                                                          (tau^[m2]) (ret r2) ∧
                                                            IsFinalFfiRet r2 := by
                                                      rw [hcompCallee, hKxTree]
                                                      exact holLtree_tau_final hBindHandler
                                                    have hBindCallee :=
                                                      holLtree_bind_final
                                                        (fs := (s.ffi.oracle,
                                                          s.ffi.ffiState))
                                                        (body := hProgMrec
                                                          (β := HolFfiOutcome ⊕ List
                                                            (BitVec 8))
                                                          calleeProgram calleeState) (K := K)
                                                        (r := .inr (some
                                                          (.exception eid exn),
                                                          state'))
                                                        hLcalleeRet hKxFinal
                                                    rw [hParent]
                                                    exact holLtree_tau_final hBindCallee
                                                  · dsimp only [K'] at hK'vis
                                                    rw [holMrec_simps_ret] at hK'vis
                                                    exact (retNeTauIterVis hK'vis).elim
                                            · have hneg :
                                                  ¬ (shapeEqHOL (shapeOfHOLExact exn) sh =
                                                    true ∧
                                                    isValidValueBState (bstHOL s) .local
                                                      handlerVar exn = true) := hcond
                                              simp only [hneg, ite_false] at hKvis
                                              exact (retNeTauIterVis hKvis).elim
                                      · rw [ite_eq_right he] at hKvis
                                        exact (retNeTauIterVis hKvis).elim
                          | error =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | timeOut =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «break» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «continue» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | finalFfi event =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
    | decCall resultVariable shape functionName arguments continuation =>
        rw [holMrecDecCall resultVariable shape functionName arguments continuation
          (bstHOL s)] at hM
        cases hm : arguments.mapM (evalBStateHOLFinite (bstHOL s)) with
        | none =>
            simp only [hm] at hM
            exact (retNeTauIterVis hM).elim
        | some args =>
            simp only [hm] at hM
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL
                (bstHOL s).code functionName args with
            | none =>
                simp only [hl] at hM
                exact (retNeTauIterVis hM).elim
            | some entry =>
                obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                simp only [hl] at hM
                let calleeState : PanBStateFiniteExact width :=
                  { bstHOL s with locals := newLocals }
                let K : PanItreePayload width → HolPtree width := fun x =>
                  holMrec hProgStep
                    (hHandleDecCallRet resultVariable shape continuation
                      resultShape (bstHOL s) x)
                have hParent : hProgMrec
                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                    (.decCall resultVariable shape functionName arguments continuation)
                    (bstHOL s) =
                    tau (holBind (hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                      calleeProgram calleeState) K) := by
                  rw [holMrecDecCall resultVariable shape functionName arguments
                    continuation (bstHOL s)]
                  simp only [hm, hl]
                  dsimp only [K, calleeState]
                cases n with
                | zero =>
                    rw [Function.iterate_zero_apply] at hM
                    exact absurd hM (holTauNeVis _ a g)
                | succ m =>
                    rw [Function.iterate_succ_apply'] at hM
                    have hbind := tau_inj_eq hM
                    have hmClass : arguments.mapM (fun e =>
                        @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                          (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                          e) = some args := by
                      simpa only [holMapMEvalClassical] using hm
                    have hArgs : s.evalListHOLFinite
                        (h := fun a => Classical.propDecidable (s.memaddrs a))
                        arguments = some args := by
                      rw [PanSemStateFiniteExact.evalListHOLFinite_eq_toExact,
                        evalList_bstate_classical]
                      exact hmClass
                    have hLook : PanSemStateFiniteExact.lookupCodeHOLFinite
                        s.code.lookup functionName args =
                        some (calleeProgram, newLocals, resultShape) := by
                      simpa only [lookupCodeCanonicalHOL, bstHOL] using hl
                    rcases holBindFunpowVis
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram calleeState)
                        K m a g hbind with
                      ⟨gCallee, hCalleeVis, _⟩ |
                      ⟨x, m', hCalleeRet, hKvis, _⟩
                    · have hConstCallee := constFfi_decCall_callee
                        (resultVariable := resultVariable) (shape := shape)
                        (fname := functionName) (argexps := arguments)
                        (continuation := continuation) (s := s) (args := args)
                        (calleeProgram := calleeProgram) (newLocals := newLocals)
                        (returnShape := resultShape) hClock hArgs hLook hConst
                      let sCallee : PanSemStateFiniteExact width σ :=
                        extHOL calleeState 0 s.ffi
                      have hMcallee : hProgMrec
                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram (bstHOL sCallee) =
                          (tau^[m]) (vis a gCallee) := by
                        simpa only [sCallee, calleeState, bstHOL_extHOL] using hCalleeVis
                      have hClockCallee : sCallee.clock = 0 := rfl
                      have hXCallee : sCallee.ffi.oracle a.1 sCallee.ffi.ffiState
                          a.2.1 a.2.2 = X := by
                        simpa only [sCallee, extHOL] using hX
                      obtain ⟨m1, r1, hL1, hfin1⟩ :=
                        ih m (by omega) calleeProgram sCallee a
                          gCallee X hMcallee hConstCallee hClockCallee hXCallee
                          hXshape
                      rcases hfin1 with ⟨eF, tb, hrb⟩
                      rw [hrb] at hL1
                      let r1' : PanItreePayload width :=
                        .inr (some (.finalFfi eF), tb)
                      have hL1' : holLtree (γ := PanItreePayload width)
                          (s.ffi.oracle, s.ffi.ffiState)
                          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram calleeState) =
                          (tau^[m1]) (ret r1') := by
                        have hbs : bstHOL sCallee = calleeState :=
                          bstHOL_extHOL calleeState 0 s.ffi
                        have hffi : sCallee.ffi = s.ffi := rfl
                        simpa only [r1', hbs, hffi] using hL1
                      have hKtree : ∃ (m2 : Nat) (r2 : PanItreePayload width),
                          holLtree (γ := PanItreePayload width)
                            ((s.ffi.oracle, s.ffi.ffiState).1,
                              (holCompFfi (s.ffi.oracle, s.ffi.ffiState)
                                (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                  calleeProgram calleeState)).2)
                            (K r1') = (tau^[m2]) (ret r2) ∧
                              IsFinalFfiRet r2 := by
                        refine ⟨0, .inr (some (.finalFfi eF),
                          emptyLocalsBState tb), ?_, ⟨eF, _, rfl⟩⟩
                        rw [Function.iterate_zero_apply]
                        dsimp only [K, r1']
                        rw [holMrecHandleDecCallRetLemma]
                        dsimp only
                        rw [holLtreeRet]
                      have hBind :=
                        holLtree_bind_final (fs := (s.ffi.oracle, s.ffi.ffiState))
                          (body := hProgMrec
                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                            calleeProgram calleeState) (K := K) (r := r1')
                          hL1' hKtree
                      rw [hParent]
                      exact holLtree_tau_final hBind
                    · obtain ⟨y, hy⟩ := holMrecFunpowRetINR calleeProgram
                        calleeState m' x hCalleeRet
                      rw [hy] at hKvis hCalleeRet
                      rcases y with ⟨result, state'⟩
                      dsimp only [K] at hKvis
                      rw [holMrecHandleDecCallRetLemma resultVariable shape
                        continuation resultShape (bstHOL s)
                        (.inr (result, state'))] at hKvis
                      cases result with
                      | none =>
                          exact (retNeTauIterVis hKvis).elim
                      | some res =>
                          cases res with
                          | returned returnValue =>
                              dsimp only at hKvis
                              by_cases hc :
                                  (shapeEqHOL (shapeOfHOLExact returnValue) shape =
                                    true ∧
                                    shapeEqHOL (shapeOfHOLExact returnValue)
                                      resultShape = true)
                              · rw [ite_eq_left hc] at hKvis
                                cases hrem : m - m' with
                                | zero =>
                                    rw [hrem, Function.iterate_zero_apply]
                                      at hKvis
                                    exact absurd hKvis (holTauNeVis _ a g)
                                | succ j =>
                                    rw [hrem, Function.iterate_succ_apply']
                                      at hKvis
                                    have hbindH := tau_inj_eq hKvis
                                    let contState : PanBStateFiniteExact width :=
                                      setVarBState resultVariable returnValue
                                        { state' with locals := s.locals }
                                    let K' : PanItreePayload width →
                                        HolPtree width := fun x =>
                                      holMrec hProgStep
                                        (ret (.inr (match x with
                                          | .inl _ => (some .error, state')
                                          | .inr (result, state'') =>
                                              (result, { state'' with
                                                locals :=
                                                  PanSemStateFiniteExact.resVarHOLFinite
                                                    state''.locals
                                                    (resultVariable,
                                                      (bstHOL s).locals.lookup
                                                        resultVariable) }))))
                                    have hbindH' : holBind
                                        (hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          continuation contState) K' =
                                        (tau^[j]) (vis a g) := by
                                      exact hbindH
                                    rcases holBindFunpowVis
                                        (hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          continuation contState) K' j a g
                                        hbindH' with
                                      ⟨gCont, hContVis, _⟩ |
                                      ⟨z, j', hContRet, hK'vis, _⟩
                                    · have hConstCont :=
                                        constFfi_decCall_continuation_of_returned
                                          (resultVariable := resultVariable)
                                          (shape := shape) (fname := functionName)
                                          (argexps := arguments)
                                          (continuation := continuation) (s := s)
                                          (args := args)
                                          (calleeProgram := calleeProgram)
                                          (newLocals := newLocals)
                                          (returnShape := resultShape)
                                          (state' := state') (m := m')
                                          (value := returnValue)
                                          hClock hArgs hLook hCalleeRet hc.1 hc.2
                                          hConst
                                      let sCont : PanSemStateFiniteExact width σ :=
                                        extHOL contState 0 s.ffi
                                      have hMCont : hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          continuation (bstHOL sCont) =
                                          (tau^[j]) (vis a gCont) := by
                                        have hbs : bstHOL sCont = contState :=
                                          bstHOL_extHOL contState 0 s.ffi
                                        rw [hbs]
                                        exact hContVis
                                      have hClockCont : sCont.clock = 0 := rfl
                                      have hXCont : sCont.ffi.oracle a.1
                                          sCont.ffi.ffiState a.2.1 a.2.2 = X := by
                                        simpa only [sCont, extHOL] using hX
                                      obtain ⟨mc, rc, hLc, hfinC⟩ :=
                                        ih j (by omega) continuation sCont a gCont X
                                          hMCont hConstCont hClockCont hXCont hXshape
                                      rcases hfinC with ⟨ec, tc, hrc⟩
                                      rw [hrc] at hLc
                                      let rc' : PanItreePayload width :=
                                        .inr (some (.finalFfi ec), tc)
                                      have hLc' : holLtree
                                          (γ := PanItreePayload width)
                                          (s.ffi.oracle, s.ffi.ffiState)
                                          (hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            continuation contState) =
                                          (tau^[mc]) (ret rc') := by
                                        have hbs : bstHOL sCont = contState :=
                                          bstHOL_extHOL contState 0 s.ffi
                                        have hffi : sCont.ffi = s.ffi := rfl
                                        simpa only [rc', hbs, hffi] using hLc
                                      have hK'tree : ∃ (m2 : Nat)
                                          (r2 : PanItreePayload width),
                                          holLtree
                                            (γ := PanItreePayload width)
                                            ((s.ffi.oracle,
                                              s.ffi.ffiState).1,
                                              (holCompFfi
                                                (s.ffi.oracle,
                                                  s.ffi.ffiState)
                                                (hProgMrec
                                                  (β := HolFfiOutcome ⊕ List
                                                    (BitVec 8))
                                                  continuation contState)).2)
                                            (K' rc') =
                                            (tau^[m2]) (ret r2) ∧
                                              IsFinalFfiRet r2 := by
                                        let newLocals :=
                                          PanSemStateFiniteExact.resVarHOLFinite tc.locals
                                            (resultVariable,
                                              (bstHOL s).locals.lookup resultVariable)
                                        let tc' : PanBStateFiniteExact width :=
                                          { tc with locals := newLocals }
                                        refine ⟨0, .inr (some (.finalFfi ec), tc'), ?_,
                                          ⟨ec, tc', rfl⟩⟩
                                        rw [Function.iterate_zero_apply]
                                        dsimp only [K', rc', tc', newLocals]
                                        rw [holMrec_simps_ret, holLtreeRet]
                                      have hBindCont :=
                                        holLtree_bind_final
                                          (fs := (s.ffi.oracle, s.ffi.ffiState))
                                          (body := hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            continuation contState)
                                          (K := K') (r := rc') hLc' hK'tree
                                      have hKxTree : K (.inr (some
                                          (.returned returnValue), state')) =
                                          tau (holBind (hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            continuation contState) K') := by
                                        dsimp only [K, K', contState]
                                        rw [holMrecHandleDecCallRetLemma]
                                        dsimp only
                                        simp only [hc.1, hc.2, and_self, ite_true]
                                        rfl
                                      have htCallee : hProgMrec
                                          (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          calleeProgram calleeState =
                                          (tau^[m']) (ret (.inr (some
                                            (.returned returnValue),
                                            state'))) := hCalleeRet
                                      have hLcalleeRet : holLtree
                                          (γ := PanItreePayload width)
                                          (s.ffi.oracle, s.ffi.ffiState)
                                          (hProgMrec
                                            (β := HolFfiOutcome ⊕ List (BitVec 8))
                                            calleeProgram calleeState) =
                                          (tau^[m']) (ret (.inr (some
                                            (.returned returnValue),
                                            state'))) := by
                                        rw [htCallee, holLtreeFunpowTau,
                                          holLtreeRet]
                                      have hcompCallee :
                                          ((s.ffi.oracle, s.ffi.ffiState).1,
                                            (holCompFfi
                                              (s.ffi.oracle, s.ffi.ffiState)
                                              (hProgMrec
                                                (β := HolFfiOutcome ⊕ List
                                                  (BitVec 8))
                                                calleeProgram calleeState)).2) =
                                            (s.ffi.oracle, s.ffi.ffiState) := by
                                        rw [htCallee, holCompFfi_tauRet]
                                      have hKxFinal : ∃ (m2 : Nat)
                                          (r2 : PanItreePayload width),
                                          holLtree
                                            (γ := PanItreePayload width)
                                            ((s.ffi.oracle,
                                              s.ffi.ffiState).1,
                                              (holCompFfi
                                                (s.ffi.oracle,
                                                  s.ffi.ffiState)
                                                (hProgMrec
                                                  (β := HolFfiOutcome ⊕ List
                                                    (BitVec 8))
                                                  calleeProgram calleeState)).2)
                                            (K (.inr (some
                                              (.returned returnValue),
                                              state'))) =
                                            (tau^[m2]) (ret r2) ∧
                                              IsFinalFfiRet r2 := by
                                        rw [hcompCallee, hKxTree]
                                        exact holLtree_tau_final hBindCont
                                      have hBindCallee :=
                                        holLtree_bind_final
                                          (fs := (s.ffi.oracle, s.ffi.ffiState))
                                          (body := hProgMrec
                                            (β := HolFfiOutcome ⊕ List
                                              (BitVec 8))
                                            calleeProgram calleeState) (K := K)
                                          (r := .inr (some
                                            (.returned returnValue),
                                            state')) hLcalleeRet hKxFinal
                                      rw [hParent]
                                      exact holLtree_tau_final hBindCallee
                                    · dsimp only [K'] at hK'vis
                                      rw [holMrec_simps_ret] at hK'vis
                                      exact (retNeTauIterVis hK'vis).elim
                              · rw [ite_eq_right hc] at hKvis
                                exact (retNeTauIterVis hKvis).elim
                          | error =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | timeOut =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «break» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | «continue» =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | exception exceptionId exceptionValue =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
                          | finalFfi event =>
                              dsimp only at hKvis
                              exact (retNeTauIterVis hKvis).elim
    | shMemLoad operation kind name address =>
        have hTreeOrig : hProgMrec
            (β := HolFfiOutcome ⊕ List (BitVec 8))
            (.shMemLoad operation kind name address) (bstHOL s) =
            (tau^[n]) (vis a g) := hM
        rw [holMrecShMemLoad operation kind name address (bstHOL s)] at hM
        cases ha : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
        | none =>
            simp only [ha] at hM
            exact (retNeTauIterVis hM).elim
        | some addressValue =>
            simp only [ha] at hM
            cases addressValue with
            | val wordValue =>
                cases wordValue with
                | word wordAddress =>
                    cases hk : lookupKvarBState kind name (bstHOL s) with
                    | none =>
                        simp only [hk] at hM
                        exact (retNeTauIterVis hM).elim
                    | some kvarValue =>
                        simp only [hk] at hM
                        cases kvarValue with
                        | val wordValue =>
                            cases wordValue with
                            | word kvarWord =>
                                dsimp only at hM
                                by_cases hb : nbOpHOL operation = 0
                                · rw [ite_eq_left hb] at hM
                                  by_cases hdom : (bstHOL s).shMemaddrs wordAddress
                                  · rw [ite_eq_left hdom] at hM
                                    let event : HolEv :=
                                      (HolFfiName.sharedMem HolShmemOp.mappedRead,
                                        [(0 : BitVec 8)],
                                        HolByte.wordToBytes wordAddress false)
                                    let G := shMemLoadCont (bstHOL s) kind name
                                      wordAddress [(0 : BitVec 8)]
                                      (HolByte.wordToBytes wordAddress false)
                                    have hMvis : vis event G = (tau^[n]) (vis a g) := by
                                      dsimp only [event, G, shMemLoadCont, HolEv,
                                        PanItreePayload, HolPtree]
                                      exact hM
                                    exact finishTreeVis (s := s) (a := a) (g := g)
                                      (n := n) (X := X) (event := event) (G := G)
                                      (tree := hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.shMemLoad operation kind name address) (bstHOL s))
                                      hTreeOrig hMvis hX hXshape
                                      (shMemLoadCont_final (bstHOL s) kind name wordAddress
                                        [(0 : BitVec 8)]
                                        (HolByte.wordToBytes wordAddress false))
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                                · rw [ite_eq_right hb] at hM
                                  by_cases hdom :
                                      (bstHOL s).shMemaddrs (panByteAlignHOL wordAddress)
                                  · rw [ite_eq_left hdom] at hM
                                    let event : HolEv :=
                                      (HolFfiName.sharedMem HolShmemOp.mappedRead,
                                        [BitVec.ofNat 8 (nbOpHOL operation)],
                                        HolByte.wordToBytes wordAddress false)
                                    let G := shMemLoadCont (bstHOL s) kind name
                                      wordAddress [BitVec.ofNat 8 (nbOpHOL operation)]
                                      (HolByte.wordToBytes wordAddress false)
                                    have hMvis : vis event G = (tau^[n]) (vis a g) := by
                                      dsimp only [event, G, shMemLoadCont, HolEv,
                                        PanItreePayload, HolPtree]
                                      exact hM
                                    exact finishTreeVis (s := s) (a := a) (g := g)
                                      (n := n) (X := X) (event := event) (G := G)
                                      (tree := hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.shMemLoad operation kind name address) (bstHOL s))
                                      hTreeOrig hMvis hX hXshape
                                      (shMemLoadCont_final (bstHOL s) kind name wordAddress
                                        [BitVec.ofNat 8 (nbOpHOL operation)]
                                        (HolByte.wordToBytes wordAddress false))
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
    | shMemStore operation address value =>
        have hTreeOrig : hProgMrec
            (β := HolFfiOutcome ⊕ List (BitVec 8))
            (.shMemStore operation address value) (bstHOL s) =
            (tau^[n]) (vis a g) := hM
        rw [holMrecShMemStore operation address value (bstHOL s)] at hM
        cases ha : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) address with
        | none =>
            simp only [ha] at hM
            exact (retNeTauIterVis hM).elim
        | some addressValue =>
            simp only [ha] at hM
            cases addressValue with
            | val wordValue =>
                cases wordValue with
                | word wordAddress =>
                    cases hv : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) value with
                    | none =>
                        simp only [hv] at hM
                        exact (retNeTauIterVis hM).elim
                    | some valueValue =>
                        simp only [hv] at hM
                        cases valueValue with
                        | val wordValue =>
                            cases wordValue with
                            | word wordValue =>
                                dsimp only at hM
                                by_cases hb : nbOpHOL operation = 0
                                · rw [ite_eq_left hb] at hM
                                  by_cases hdom : (bstHOL s).shMemaddrs wordAddress
                                  · rw [ite_eq_left hdom] at hM
                                    let eventBytes :=
                                      HolByte.wordToBytes wordValue false ++
                                        HolByte.wordToBytes wordAddress false
                                    let event : HolEv :=
                                      (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                                        [(0 : BitVec 8)], eventBytes)
                                    let G := shMemStoreCont (bstHOL s)
                                      [(0 : BitVec 8)] eventBytes
                                    have hMvis : vis event G = (tau^[n]) (vis a g) := by
                                      dsimp only [event, G, eventBytes, shMemStoreCont,
                                        HolEv, PanItreePayload, HolPtree]
                                      exact hM
                                    exact finishTreeVis (s := s) (a := a) (g := g)
                                      (n := n) (X := X) (event := event) (G := G)
                                      (tree := hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.shMemStore operation address value) (bstHOL s))
                                      hTreeOrig hMvis hX hXshape
                                      (shMemStoreCont_final (bstHOL s)
                                        [(0 : BitVec 8)] eventBytes)
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                                · rw [ite_eq_right hb] at hM
                                  by_cases hdom :
                                      (bstHOL s).shMemaddrs (panByteAlignHOL wordAddress)
                                  · rw [ite_eq_left hdom] at hM
                                    let eventBytes :=
                                      (HolByte.wordToBytes wordValue false).take
                                          (nbOpHOL operation) ++
                                        HolByte.wordToBytes wordAddress false
                                    let event : HolEv :=
                                      (HolFfiName.sharedMem HolShmemOp.mappedWrite,
                                        [BitVec.ofNat 8 (nbOpHOL operation)], eventBytes)
                                    let G := shMemStoreCont (bstHOL s)
                                      [BitVec.ofNat 8 (nbOpHOL operation)] eventBytes
                                    have hMvis : vis event G = (tau^[n]) (vis a g) := by
                                      dsimp only [event, G, eventBytes, shMemStoreCont,
                                        HolEv, PanItreePayload, HolPtree]
                                      exact hM
                                    exact finishTreeVis (s := s) (a := a) (g := g)
                                      (n := n) (X := X) (event := event) (G := G)
                                      (tree := hProgMrec
                                        (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (.shMemStore operation address value) (bstHOL s))
                                      hTreeOrig hMvis hX hXshape
                                      (shMemStoreCont_final (bstHOL s)
                                        [BitVec.ofNat 8 (nbOpHOL operation)] eventBytes)
                                  · rw [ite_eq_right hdom] at hM
                                    exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
    | extCall functionName configuration configurationLength array arrayLength =>
        have hTreeOrig : hProgMrec
            (β := HolFfiOutcome ⊕ List (BitVec 8))
            (.extCall functionName configuration configurationLength array arrayLength)
            (bstHOL s) = (tau^[n]) (vis a g) := hM
        rw [holMrecExtCall functionName configuration configurationLength array
          arrayLength (bstHOL s)] at hM
        cases h1 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
            (fun a => Classical.propDecidable ((bstHOL s).memaddrs a)) configuration with
        | none =>
            simp only [h1] at hM
            exact (retNeTauIterVis hM).elim
        | some v1 =>
            simp only [h1] at hM
            cases v1 with
            | val w1 =>
                cases w1 with
                | word configurationAddress =>
                    cases h2 : @evalBStateHOLFinite width ‹NeZero width› (bstHOL s)
                        (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                        configurationLength with
                    | none =>
                        simp only [h2] at hM
                        exact (retNeTauIterVis hM).elim
                    | some v2 =>
                        simp only [h2] at hM
                        cases v2 with
                        | val w2 =>
                            cases w2 with
                            | word configurationSize =>
                                cases h3 : @evalBStateHOLFinite width ‹NeZero width›
                                    (bstHOL s)
                                    (fun a => Classical.propDecidable ((bstHOL s).memaddrs a))
                                    array with
                                | none =>
                                    simp only [h3] at hM
                                    exact (retNeTauIterVis hM).elim
                                | some v3 =>
                                    simp only [h3] at hM
                                    cases v3 with
                                    | val w3 =>
                                        cases w3 with
                                        | word arrayAddress =>
                                            cases h4 : @evalBStateHOLFinite width ‹NeZero width›
                                                (bstHOL s)
                                                (fun a =>
                                                  Classical.propDecidable ((bstHOL s).memaddrs a))
                                                arrayLength with
                                            | none =>
                                                simp only [h4] at hM
                                                exact (retNeTauIterVis hM).elim
                                            | some v4 =>
                                                simp only [h4] at hM
                                                cases v4 with
                                                | val w4 =>
                                                    cases w4 with
                                                    | word arraySize =>
                                                        dsimp only at hM
                                                        cases hr1 : readBytearrayWordHOL
                                                            (byteWidth := 8)
                                                            configurationAddress
                                                            configurationSize.toNat
                                                            (@panMemLoadByteWord8HOL width
                                                              ‹NeZero width›
                                                              (bstHOL s).memory
                                                              (bstHOL s).memaddrs
                                                              (fun a => Classical.propDecidable
                                                                ((bstHOL s).memaddrs a))
                                                              (bstHOL s).be) with
                                                        | none =>
                                                            simp only [hr1] at hM
                                                            exact (retNeTauIterVis hM).elim
                                                        | some configurationBytes =>
                                                            simp only [hr1] at hM
                                                            cases hr2 : readBytearrayWordHOL
                                                                (byteWidth := 8) arrayAddress
                                                                arraySize.toNat
                                                                (@panMemLoadByteWord8HOL width
                                                                  ‹NeZero width›
                                                                  (bstHOL s).memory
                                                                  (bstHOL s).memaddrs
                                                                  (fun a =>
                                                                    Classical.propDecidable
                                                                      ((bstHOL s).memaddrs a))
                                                                  (bstHOL s).be) with
                                                            | none =>
                                                                simp only [hr2] at hM
                                                                exact (retNeTauIterVis hM).elim
                                                            | some arrayBytes =>
                                                                simp only [hr2] at hM
                                                                by_cases hExpl :
                                                                    functionName.explode ≠ []
                                                                · rw [ite_eq_left hExpl] at hM
                                                                  let event : HolEv :=
                                                                    (HolFfiName.extCall
                                                                        functionName,
                                                                      configurationBytes,
                                                                      arrayBytes)
                                                                  let G := extCallCont (bstHOL s)
                                                                    functionName arrayAddress
                                                                    configurationBytes arrayBytes
                                                                  have hMvis : vis event G =
                                                                      (tau^[n]) (vis a g) := by
                                                                    dsimp only [event, G,
                                                                      extCallCont, HolEv,
                                                                      PanItreePayload, HolPtree]
                                                                    exact hM
                                                                  exact finishTreeVis (s := s)
                                                                    (a := a) (g := g) (n := n)
                                                                    (X := X) (event := event)
                                                                    (G := G)
                                                                    (tree := hProgMrec
                                                                      (β := HolFfiOutcome ⊕ List
                                                                        (BitVec 8))
                                                                      (.extCall functionName
                                                                        configuration
                                                                        configurationLength
                                                                        array arrayLength)
                                                                      (bstHOL s))
                                                                    hTreeOrig hMvis hX hXshape
                                                                    (extCallCont_final (bstHOL s)
                                                                      functionName arrayAddress
                                                                      configurationBytes
                                                                      arrayBytes)
                                                                · rw [ite_eq_right hExpl] at hM
                                                                  exact (retNeTauIterVis hM).elim
                                                | rStruct _ =>
                                                    dsimp only at hM
                                                    exact (retNeTauIterVis hM).elim
                                                | nStruct _ _ =>
                                                    dsimp only at hM
                                                    exact (retNeTauIterVis hM).elim
                                    | rStruct _ =>
                                        dsimp only at hM
                                        exact (retNeTauIterVis hM).elim
                                    | nStruct _ _ =>
                                        dsimp only at hM
                                        exact (retNeTauIterVis hM).elim
                        | rStruct _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
                        | nStruct _ _ =>
                            dsimp only at hM
                            exact (retNeTauIterVis hM).elim
            | rStruct _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim
            | nStruct _ _ =>
                dsimp only at hM
                exact (retNeTauIterVis hM).elim

/-- HOL `mrec_Vis_nondiv_lemma`
    (`cakeml/pancake/proofs/pan_itreeEquivProofScript.sml:1872`): if the
    `mrec` tree reaches a `Vis` after finitely many `Tau` steps while every
    evaluation keeps the FFI event log constant and the state clock is zero,
    then the `ltree` observation is not divergent.  The proof is about 3.8x
    HOL's 420 lines: an auxiliary strong induction over all `ProgHOL`
    constructors carries a final-FFI `Ret` payload invariant through every
    bind, procedure call and handler continuation; no premise or case is
    omitted. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "mrec_Vis_nondiv_lemma" 1872 (words_as_type_indexed_bitvec)]
theorem holMrecVisNondivLemma {width : Nat} {σ : Type} [NeZero width]
    (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (n : Nat) (a : HolEv) (g : PanItreePayload width → HolPtree width)
    (fs : HolFst σ)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s) =
        (tau^[n]) (vis a g) ∧
      (∀ k : Nat, s.ffi.ioEvents =
        (PanSemStateFiniteExact.evaluateHOLFiniteState
          { s with clock := k + s.clock } p).2.ffi.ioEvents) ∧
      fs.1 = s.ffi.oracle ∧
      fs.2 = s.ffi.ffiState ∧
      s.clock = 0) :
    ¬ holDiv fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      p (bstHOL s)) := by
  rcases h with ⟨hM, hEvents, hfs1, hfs2, hClock⟩
  have : Nonempty σ := ⟨s.ffi.ffiState⟩
  let X : HolOracleResult σ :=
    s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2
  have hConst : ConstFfi p s := by
    intro k
    let state0 : PanSemStateFiniteExact width σ :=
      { s with clock := k + s.clock }
    cases hEval : PanSemStateFiniteExact.evaluateHOLFiniteState state0 p with
    | mk res t =>
        have hIo0 := hEvents k
        change s.ffi.ioEvents =
          (PanSemStateFiniteExact.evaluateHOLFiniteState state0 p).2.ffi.ioEvents
          at hIo0
        rw [hEval] at hIo0
        have hIo : state0.ffi.ioEvents = t.ffi.ioEvents := by
          simpa [state0] using hIo0
        have hffi := evalFfiEqOfIoEvents p state0 res t hEval hIo
        simpa [state0] using hffi.symm
  have hXeq : fs.1 a.1 fs.2 a.2.1 a.2.2 = X := by
    simp only [X, hfs1, hfs2]
  have hXshape : (∃ (f : σ) (l : List (BitVec 8)),
        X = .ret f l ∧ a.2.2.length ≠ l.length) ∨
      ∃ f : HolFfiOutcome, X = .final f :=
    holMrecVisNoTraceLemma p s n a g fs X
      ⟨hM, hEvents, hfs1, hfs2, hClock, hXeq⟩
  have hXaux : s.ffi.oracle a.1 s.ffi.ffiState a.2.1 a.2.2 = X := rfl
  obtain ⟨m, r, hLtree, _⟩ :=
    mrecVisNondivAux n p s a g X hM hConst hClock hXaux hXshape
  have hfs : fs = (s.ffi.oracle, s.ffi.ffiState) := Prod.ext hfs1 hfs2
  intro hdiv
  rw [hfs] at hdiv
  exact hdiv m r hLtree

/-- HOL `div_no_trace_LNIL`
    (`cakeml/pancake/proofs/pan_itreeEquivProofScript.sml:2294`): a diverging
    `mrec` tree whose every evaluation keeps the event log constant has the
    empty trace prefix.  When the tree strips to a `Vis` after some `Tau`
    steps, `mrec_Vis_nondiv_lemma` contradicts divergence; otherwise its
    `strip_tau` normal form is `spin`, whose trace is empty. -/
@[hol "cakeml/pancake/proofs/pan_itreeEquivProofScript.sml"
  "div_no_trace_LNIL" 2294 (words_as_type_indexed_bitvec)]
theorem holDivNoTraceLNIL {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanSemStateFiniteExact width σ)
    (h : holDiv fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
          p (bstHOL s)) ∧
      (∀ k : Nat, s.ffi.ioEvents =
        (PanSemStateFiniteExact.evaluateHOLFiniteState
          { s with clock := k + s.clock } p).2.ffi.ioEvents) ∧
      fs.1 = s.ffi.oracle ∧
      fs.2 = s.ffi.ffiState ∧
      s.clock = 0) :
    holTracePrefix fs (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
      p (bstHOL s)) = HolLList.lnil := by
  rcases h with ⟨hdiv, hEvents, hfs1, hfs2, hClock⟩
  by_cases hstrip : ∃ t, HolStripTau
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) t
  · obtain ⟨t, ht⟩ := hstrip
    obtain ⟨k, hk⟩ := holStripTau_funpow _ _ ht
    rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
    · have hLtree : holLtree (γ := PanItreePayload width)
          (fs.1, fs.2)
          (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p (bstHOL s)) =
          (tau^[k]) (ret r) := by
        rw [hk, holLtreeFunpowTau, holLtreeRet]
      exact (hdiv k r hLtree).elim
    · exact (holStripTau_not_tau _ u ht).elim
    · exact (holMrecVisNondivLemma p s k a g fs
        ⟨hk, hEvents, hfs1, hfs2, hClock⟩ hdiv).elim
  · have hspin : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
        p (bstHOL s) = holSpin :=
      holStripTau_spin _ (fun t' ht' => hstrip ⟨t', ht'⟩)
    rw [hspin]
    exact holTracePrefixSpin fs

end Flapjack
