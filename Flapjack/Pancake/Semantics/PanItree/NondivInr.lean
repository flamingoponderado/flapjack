module

public import Flapjack.Pancake.Semantics.PanItree.CompFfi

@[expose] public section

/-!
# `pan_itreeProps`: non-diverging `ltree` results always carry a program answer

HOL `pan_itreePropsScript.sml:226` `nondiv_INR`: if the `ltree` observation of
`mrec h_prog (h_prog (p, s))` reaches `Ret r` after finitely many `Tau` steps,
then `r` is of the form `INR x` (a program answer, not an intermediate FFI
answer).
-/

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL)
open Flapjack.Basis.Pure.MlString

private theorem tau_inj_eq {α ε ρ : Type} {a b : HolItree α ε ρ}
    (h : (tau a : HolItree α ε ρ) = tau b) : a = b :=
  (itree_11.2.1 a b).mp h

private theorem retTreeInr {width : Nat} [NeZero width]
    {n : Nat} {r : PanItreePayload width}
    (p : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (h : (ret (.inr p) : HolPtree width) = (tau^[n]) (ret r)) :
    ∃ x, r = .inr x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact ⟨p, (holRetInjEq.mp h).symm⟩
  | succ m =>
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (holRetNeTau _ _)

private theorem ltreeRetTreeInr {width : Nat} [NeZero width] {σ : Type}
    {fs : HolFst σ} {n : Nat} {r : PanItreePayload width}
    (p : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (h : holLtree (γ := PanItreePayload width) fs
      (ret (.inr p) : HolPtree width) = (tau^[n]) (ret r)) :
    ∃ x, r = .inr x := by
  rw [holLtreeRet] at h
  exact retTreeInr p h

private theorem tauIterRetEq {α ε ρ : Type} {x y : ρ} {a b : Nat}
    (h : (tau^[a]) (ret x : HolItree α ε ρ) = (tau^[b]) (ret y)) : x = y := by
  induction a generalizing b with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      cases b with
      | zero =>
          rw [Function.iterate_zero_apply] at h
          exact (itree_11.1 x y).mp h
      | succ b =>
          rw [Function.iterate_succ_apply'] at h
          exact absurd h (itree_distinct.1 x _)
  | succ a ih =>
      cases b with
      | zero =>
          rw [Function.iterate_zero_apply, Function.iterate_succ_apply'] at h
          exact absurd h.symm (itree_distinct.1 y _)
      | succ b =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          exact ih ((itree_11.2.1 _ _).mp h)

private theorem tauTauRetInr {width : Nat} [NeZero width]
    {n : Nat} {r : PanItreePayload width}
    (p : Option (PanSemResultExact width) × PanBStateFiniteExact width)
    (h : (tau (tau (ret (.inr p) : HolPtree width)) : HolPtree width) =
      (tau^[n]) (ret r)) :
    ∃ x, r = .inr x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact absurd h.symm (holRetNeTau r _)
  | succ m =>
      rw [Function.iterate_succ_apply'] at h
      have h1 := tau_inj_eq h
      cases m with
      | zero =>
          rw [Function.iterate_zero_apply] at h1
          exact absurd h1.symm (holRetNeTau r _)
      | succ k =>
          rw [Function.iterate_succ_apply'] at h1
          have h2 := tau_inj_eq h1
          cases k with
          | zero =>
              rw [Function.iterate_zero_apply] at h2
              exact ⟨p, (holRetInjEq.mp h2).symm⟩
          | succ j =>
              rw [Function.iterate_succ_apply'] at h2
              exact absurd h2 (holRetNeTau _ _)

private theorem ltreeBindSplit {width : Nat} [NeZero width] {σ : Type} [Nonempty σ]
    {fs : HolFst σ} {T : HolPtree width}
    {K : PanItreePayload width → HolPtree width} {n : Nat}
    {r : PanItreePayload width}
    (h : holLtree (γ := PanItreePayload width) fs (holBind T K) = (tau^[n]) (ret r)) :
    ∃ (n' : Nat) (r' : PanItreePayload width) (n'' : Nat),
      holLtree (γ := PanItreePayload width) fs T = (tau^[n']) (ret r') ∧
      holLtree (γ := PanItreePayload width) (fs.1, (holCompFfi fs T).2) (K r') =
        (tau^[n'']) (ret r) ∧ n' + n'' = n := by
  rw [holLtree_bind fs T K] at h
  obtain ⟨n', r', hT, n'', hK, hsum⟩ :=
    holNondivLtreeBindAlt fs T (fs.1, (holCompFfi fs T).2) K n r ⟨h, rfl⟩
  exact ⟨n', r', n'', hT, hK, hsum⟩

/-- HOL `nondiv_INR` (`pan_itreePropsScript.sml:226-365`): an `ltree` observation
    of `mrec h_prog (h_prog (p, s))` that reaches a `Ret` carries a program
    answer (`INR x`), never an intermediate FFI answer (`INL`).

    Proof-length note: HOL's proof is about 145 lines; the Lean proof is longer
    because it writes out every constructor case and the nested bind/continuation
    splits explicitly (Lean has no `fs`/`gvs` automation). The proof uses the
    reviewed `holLtree_bind` and `holNondivLtreeBindAlt` to split every bound
    observation, and strong induction on the `Tau` count as in HOL. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "nondiv_INR" 226
  (words_as_type_indexed_bitvec)]
theorem holNondivINR {width : Nat} {σ : Type} [NeZero width]
    (fs : HolFst σ) (p : ProgHOL width) (s : PanBStateFiniteExact width)
    (n : Nat) (r : (HolFfiOutcome ⊕ List (BitVec 8)) ⊕
      (Option (PanSemResultExact width) × PanBStateFiniteExact width))
    (h : holLtree (γ := PanItreePayload width) fs
      (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p s) =
      (tau^[n]) (ret r)) :
    ∃ x : Option (PanSemResultExact width) × PanBStateFiniteExact width, r = .inr x := by
  classical
  have : Nonempty σ := ⟨fs.2⟩
  induction n using Nat.strongRecOn generalizing p s fs r with
  | ind n ih =>
    cases p with
    | skip =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).1, holLtreeRet] at h
        exact retTreeInr _ h
    | annot tag text =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s tag text).2.2.2.1, holLtreeRet] at h
        exact retTreeInr _ h
    | «break» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.1, holLtreeRet] at h
        exact retTreeInr _ h
    | «continue» =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.2.2.2, holLtreeRet] at h
        exact retTreeInr _ h
    | tick =>
        rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
          (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
          (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
          s (MlString.implode []) (MlString.implode [])).2.2.1, holLtreeRet] at h
        exact retTreeInr _ h
    | «return» value =>
        rw [holMrecReturn (β := HolFfiOutcome ⊕ List (BitVec 8)) value s,
          holLtreeRet] at h
        exact retTreeInr _ h
    | raise exceptionId value =>
        rw [holMrecRaise (β := HolFfiOutcome ⊕ List (BitVec 8)) exceptionId value s,
          holLtreeRet] at h
        exact retTreeInr _ h
    | assign kind name value =>
        rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8)) kind name value s] at h
        cases hv : evalBStateHOLFinite s value with
        | none =>
            simp only [hv] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some value' =>
            simp only [hv] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
    | primitive name operation arguments =>
        rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8)) name operation
          arguments s, holLtreeRet] at h
        exact retTreeInr _ h
    | store destination source =>
        rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s,
          holLtreeRet] at h
        exact retTreeInr _ h
    | store32 destination source =>
        rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s,
          holLtreeRet] at h
        exact retTreeInr _ h
    | storeByte destination source =>
        rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source s,
          holLtreeRet] at h
        exact retTreeInr _ h
    | dec name shape initializer body =>
        rw [holMrecDec name shape initializer body s] at h
        cases hi : evalBStateHOLFinite s initializer with
        | none =>
            simp only [hi] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some value =>
            simp only [hi] at h
            by_cases hs : shapeEqHOL (shapeOfHOLExact value) shape = true
            · rw [if_pos hs] at h
              cases n with
              | zero =>
                  rw [holLtreeTau] at h
                  exact absurd h.symm (holRetNeTau r _)
              | succ m =>
                  rw [holLtreeTau, Function.iterate_succ_apply'] at h
                  have hbind := tau_inj_eq h
                  obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                    ltreeBindSplit (fs := fs) (T := hProgMrec
                      (β := HolFfiOutcome ⊕ List (BitVec 8)) body
                      (setVarBState name value s))
                      (K := fun a => ret (.inr (match a with
                        | .inl _ => (some .error, s)
                        | .inr (result, state') =>
                            (result, { state' with
                              locals := PanSemStateFiniteExact.resVarHOLFinite state'.locals
                                (name, s.locals.lookup name) })))) hbind
                  have hlt : n' < Nat.succ m := by omega
                  obtain ⟨y, hy⟩ := ih n' hlt fs body (setVarBState name value s) r' hT
                  rw [hy] at hK
                  dsimp only at hK
                  exact ltreeRetTreeInr _ hK
            · simp only [hs, Bool.false_eq_true, ite_false] at h
              rw [holLtreeRet] at h
              exact retTreeInr _ h
    | seq first second =>
        rw [holMrecSeq first second s] at h
        cases n with
        | zero =>
            rw [holLtreeTau] at h
            exact absurd h.symm (holRetNeTau r _)
        | succ m =>
            rw [holLtreeTau, Function.iterate_succ_apply'] at h
            have hbind := tau_inj_eq h
            let K : PanItreePayload width → HolPtree width := fun a =>
              match a with
              | .inl _ => ret (.inr (some .error, s))
              | .inr (result, state') =>
                  match result with
                  | none =>
                      tau (holBind
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) second state')
                        (fun a' => ret (.inr (match a' with
                          | .inl _ => (some .error, s)
                          | .inr answer => answer))))
                  | some result => ret (.inr (some result, state'))
            obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
              ltreeBindSplit (fs := fs)
                (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)
                (K := K) hbind
            have hlt : n' < Nat.succ m := by omega
            obtain ⟨y, hy⟩ := ih n' hlt fs first s r' hT
            rw [hy] at hK
            rcases y with ⟨result, state'⟩
            cases result with
            | none =>
                cases n'' with
                | zero =>
                    rw [holLtreeTau] at hK
                    exact absurd hK.symm (holRetNeTau r _)
                | succ j =>
                    rw [holLtreeTau, Function.iterate_succ_apply'] at hK
                    have hbind2 := tau_inj_eq hK
                    obtain ⟨n2, r2, n3, hT2, hK2, hsum2⟩ :=
                      ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                        (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) first s)).2))
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          second state')
                        (K := fun a' => ret (.inr (match a' with
                          | .inl _ => (some .error, s)
                          | .inr answer => answer))) hbind2
                    dsimp only at hK2
                    exact ltreeRetTreeInr _ hK2
            | some result =>
                exact ltreeRetTreeInr _ hK
    | ite guard thenBranch elseBranch =>
        rw [holMrecIf guard thenBranch elseBranch s] at h
        cases hg : evalBStateHOLFinite s guard with
        | none =>
            simp only [hg] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some v =>
            simp only [hg] at h
            cases v with
            | val wv =>
                cases wv with
                | word bits =>
                    dsimp only at h
                    cases n with
                    | zero =>
                        rw [holLtreeTau] at h
                        exact absurd h.symm (holRetNeTau r _)
                    | succ m =>
                        rw [holLtreeTau, Function.iterate_succ_apply'] at h
                        have hbind := tau_inj_eq h
                        obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                          ltreeBindSplit (fs := fs)
                            (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                              (if bits ≠ 0 then thenBranch else elseBranch) s)
                            (K := fun a => ret (.inr (match a with
                              | .inl _ => (some .error, s)
                              | .inr answer => answer))) hbind
                        have hlt : n' < Nat.succ m := by omega
                        obtain ⟨y, hy⟩ := ih n' hlt fs
                          (if bits ≠ 0 then thenBranch else elseBranch) s r' hT
                        rw [hy] at hK
                        rcases y with ⟨result, state'⟩
                        dsimp only at hK
                        exact ltreeRetTreeInr _ hK
            | rStruct fields =>
                rw [holLtreeRet] at h
                exact retTreeInr _ h
            | nStruct name fields =>
                rw [holLtreeRet] at h
                exact retTreeInr _ h
    | «while» guard body =>
        rw [holMrecWhile guard body s] at h
        cases hg : evalBStateHOLFinite s guard with
        | none =>
            simp only [hg] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some v =>
            simp only [hg] at h
            cases v with
            | val wv =>
                cases wv with
                | word bits =>
                    dsimp only at h
                    by_cases hz : bits = 0
                    · simp only [if_pos hz] at h
                      rw [holLtreeRet] at h
                      exact retTreeInr _ h
                    · simp only [if_neg hz] at h
                      cases n with
                      | zero =>
                          rw [holLtreeTau] at h
                          exact absurd h.symm (holRetNeTau r _)
                      | succ m =>
                          rw [holLtreeTau, Function.iterate_succ_apply'] at h
                          have hbind := tau_inj_eq h
                          obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                            ltreeBindSplit (fs := fs)
                              (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                body s)
                              (K := fun a => match a with
                                | .inl _ => ret (.inr (some .error, s))
                                | .inr (result, state') =>
                                    match result with
                                    | none => tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                        (ProgHOL.while guard body) state')
                                    | some .break => ret (.inr (none, state'))
                                    | some .continue =>
                                        tau (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                                          (ProgHOL.while guard body) state')
                                    | _ => ret (.inr (result, state'))) hbind
                          have hlt : n' < Nat.succ m := by omega
                          obtain ⟨y, hy⟩ := ih n' hlt fs body s r' hT
                          rw [hy] at hK
                          rcases y with ⟨result, state'⟩
                          let fsBody : HolFst σ := (fs.1, (holCompFfi fs
                            (hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) body s)).2)
                          cases result with
                          | none =>
                              dsimp only at hK
                              cases h2 : n'' with
                              | zero =>
                                  rw [h2, Function.iterate_zero_apply, holLtreeTau] at hK
                                  exact absurd hK.symm (holRetNeTau r _)
                              | succ j =>
                                  rw [h2, Function.iterate_succ_apply', holLtreeTau] at hK
                                  have hjn := tau_inj_eq hK
                                  exact ih j (by omega) fsBody (ProgHOL.while guard body)
                                    state' r hjn
                          | some res =>
                              cases res with
                              | «break» =>
                                  dsimp only at hK
                                  exact ltreeRetTreeInr _ hK
                              | «continue» =>
                                  dsimp only at hK
                                  cases h2 : n'' with
                                  | zero =>
                                      rw [h2, Function.iterate_zero_apply, holLtreeTau] at hK
                                      exact absurd hK.symm (holRetNeTau r _)
                                  | succ j =>
                                      rw [h2, Function.iterate_succ_apply', holLtreeTau] at hK
                                      have hjn := tau_inj_eq hK
                                      exact ih j (by omega) fsBody (ProgHOL.while guard body)
                                        state' r hjn
                              | _ =>
                                  dsimp only at hK
                                  exact ltreeRetTreeInr _ hK
            | rStruct fields =>
                rw [holLtreeRet] at h
                exact retTreeInr _ h
            | nStruct name fields =>
                rw [holLtreeRet] at h
                exact retTreeInr _ h
    | call callType functionName arguments =>
        rw [holMrecCall callType functionName arguments s] at h
        cases hm : arguments.mapM (evalBStateHOLFinite s) with
        | none =>
            simp only [hm] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some args =>
            simp only [hm] at h
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL s.code functionName args with
            | none =>
                simp only [hl] at h
                rw [holLtreeRet] at h
                exact retTreeInr _ h
            | some entry =>
                obtain ⟨calleeProgram, newLocals, returnShape⟩ := entry
                simp only [hl] at h
                cases n with
                | zero =>
                    rw [holLtreeTau] at h
                    exact absurd h.symm (holRetNeTau r _)
                | succ m =>
                    rw [holLtreeTau, Function.iterate_succ_apply'] at h
                    have hbind := tau_inj_eq h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleCallRet callType returnShape s a)) hbind
                    have hlt : n' < Nat.succ m := by omega
                    obtain ⟨y, hy⟩ := ih n' hlt fs calleeProgram
                      { s with locals := newLocals } r' hT
                    rw [hy] at hK
                    rcases y with ⟨result, state'⟩
                    rw [holMrecHandleCallRetLemma callType returnShape s
                      (.inr (result, state'))] at hK
                    cases result with
                    | none =>
                        exact ltreeRetTreeInr _ hK
                    | some res =>
                        cases res with
                        | returned returnValue =>
                            dsimp only at hK
                            cases hs : shapeEqHOL (shapeOfHOLExact returnValue) returnShape with
                            | false =>
                                simp only [hs, ite_true] at hK
                                exact ltreeRetTreeInr _ hK
                            | true =>
                                simp only [hs, Bool.true_eq_false, ite_false] at hK
                                cases callType with
                                | none =>
                                    dsimp only at hK
                                    exact ltreeRetTreeInr _ hK
                                | some inner =>
                                    rcases inner with ⟨kindOpt, handlerOpt⟩
                                    cases kindOpt with
                                    | none =>
                                        dsimp only at hK
                                        exact ltreeRetTreeInr _ hK
                                    | some binding =>
                                        rcases binding with ⟨kind, name⟩
                                        cases hv : isValidValueBState s kind name returnValue with
                                        | true =>
                                            dsimp only at hK
                                            simp only [hv, ite_true] at hK
                                            exact ltreeRetTreeInr _ hK
                                        | false =>
                                            dsimp only at hK
                                            simp only [hv, Bool.false_eq_true, ite_false] at hK
                                            exact ltreeRetTreeInr _ hK
                        | exception eid exn =>
                            dsimp only at hK
                            cases callType with
                            | none =>
                                dsimp only at hK
                                exact ltreeRetTreeInr _ hK
                            | some inner =>
                                rcases inner with ⟨kindOpt, handlerOpt⟩
                                cases handlerOpt with
                                | none =>
                                    dsimp only at hK
                                    exact ltreeRetTreeInr _ hK
                                | some handlerInfo =>
                                    rcases handlerInfo with
                                      ⟨handlerId, handlerVar, handlerProgram⟩
                                    dsimp only at hK
                                    by_cases he : eid = handlerId
                                    · rw [if_pos he] at hK
                                      cases hsl : s.eshapes.lookup eid with
                                      | none =>
                                          simp only [hsl] at hK
                                          exact ltreeRetTreeInr _ hK
                                      | some sh =>
                                          rw [hsl] at hK
                                          by_cases hcond :
                                            (shapeEqHOL (shapeOfHOLExact exn) sh = true ∧
                                              isValidValueBState s .local handlerVar exn = true)
                                          · have hc1 := hcond.1
                                            have hc2 := hcond.2
                                            simp only [hc1, hc2, and_true, ite_true] at hK
                                            cases h2 : n'' with
                                            | zero =>
                                                rw [h2, Function.iterate_zero_apply,
                                                  holLtreeTau] at hK
                                                exact absurd hK.symm (holRetNeTau r _)
                                            | succ j =>
                                                rw [h2, Function.iterate_succ_apply',
                                                  holLtreeTau] at hK
                                                have hbindH := tau_inj_eq hK
                                                obtain ⟨nH, rH, nK, hTH, hKH, hsumH⟩ :=
                                                  ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                                                    (hProgMrec (β :=
                                                      HolFfiOutcome ⊕ List (BitVec 8))
                                                      calleeProgram
                                                      { s with locals := newLocals })).2))
                                                    (T := hProgMrec (β :=
                                                      HolFfiOutcome ⊕ List (BitVec 8))
                                                      handlerProgram
                                                      (setVarBState handlerVar exn
                                                        { state' with locals := s.locals }))
                                                    (K := fun a => holMrec hProgStep
                                                      (ret (.inr (match a with
                                                        | .inl _ => (some .error, state')
                                                        | .inr answer' => answer'))))
                                                    hbindH
                                                have hltH : nH < Nat.succ m := by omega
                                                obtain ⟨yH, hyH⟩ := ih nH hltH
                                                  (fs.1, (holCompFfi fs (hProgMrec
                                                    (β := HolFfiOutcome ⊕ List (BitVec 8))
                                                    calleeProgram
                                                    { s with locals := newLocals })).2)
                                                  handlerProgram
                                                  (setVarBState handlerVar exn
                                                    { state' with locals := s.locals })
                                                  rH hTH
                                                rw [hyH] at hKH
                                                dsimp only at hKH
                                                rw [holMrec_simps_ret] at hKH
                                                exact ltreeRetTreeInr _ hKH
                                          · simp only [hcond, ite_false] at hK
                                            exact ltreeRetTreeInr _ hK
                                    · rw [if_neg he] at hK
                                      exact ltreeRetTreeInr _ hK
                        | _ =>
                            exact ltreeRetTreeInr _ hK
    | decCall resultVariable shape functionName arguments continuation =>
        rw [holMrecDecCall resultVariable shape functionName arguments continuation s] at h
        cases hm : arguments.mapM (evalBStateHOLFinite s) with
        | none =>
            simp only [hm] at h
            rw [holLtreeRet] at h
            exact retTreeInr _ h
        | some args =>
            simp only [hm] at h
            cases hl : PanSemStateFiniteExact.lookupCodeCanonicalHOL s.code functionName args with
            | none =>
                simp only [hl] at h
                rw [holLtreeRet] at h
                exact retTreeInr _ h
            | some entry =>
                obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                simp only [hl] at h
                cases n with
                | zero =>
                    rw [holLtreeTau] at h
                    exact absurd h.symm (holRetNeTau r _)
                | succ m =>
                    rw [holLtreeTau, Function.iterate_succ_apply'] at h
                    have hbind := tau_inj_eq h
                    obtain ⟨n', r', n'', hT, hK, hsum⟩ :=
                      ltreeBindSplit (fs := fs)
                        (T := hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8))
                          calleeProgram { s with locals := newLocals })
                        (K := fun a => holMrec hProgStep
                          (hHandleDecCallRet resultVariable shape continuation resultShape
                            s a)) hbind
                    have hlt : n' < Nat.succ m := by omega
                    obtain ⟨y, hy⟩ := ih n' hlt fs calleeProgram
                      { s with locals := newLocals } r' hT
                    rw [hy] at hK
                    rcases y with ⟨result, state'⟩
                    rw [holMrecHandleDecCallRetLemma resultVariable shape continuation
                      resultShape s (.inr (result, state'))] at hK
                    cases result with
                    | none =>
                        dsimp only at hK
                        exact ltreeRetTreeInr _ hK
                    | some res =>
                        cases res with
                        | returned returnValue =>
                            dsimp only at hK
                            by_cases hc :
                                ((shapeEqHOL (shapeOfHOLExact returnValue) shape = true) ∧
                                  (shapeEqHOL (shapeOfHOLExact returnValue) resultShape =
                                    true))
                            · have hc1 := hc.1
                              have hc2 := hc.2
                              simp only [hc1, hc2, and_true, ite_true] at hK
                              cases h2 : n'' with
                              | zero =>
                                  rw [h2, Function.iterate_zero_apply,
                                    holLtreeTau] at hK
                                  exact absurd hK.symm (holRetNeTau r _)
                              | succ j =>
                                  rw [h2, Function.iterate_succ_apply',
                                    holLtreeTau] at hK
                                  have hbindH := tau_inj_eq hK
                                  obtain ⟨nH, rH, nK, hTH, hKH, hsumH⟩ :=
                                    ltreeBindSplit (fs := (fs.1, (holCompFfi fs
                                      (hProgMrec (β :=
                                        HolFfiOutcome ⊕ List (BitVec 8))
                                        calleeProgram
                                        { s with locals := newLocals })).2))
                                      (T := hProgMrec (β :=
                                        HolFfiOutcome ⊕ List (BitVec 8))
                                        continuation
                                        (setVarBState resultVariable returnValue
                                          { state' with locals := s.locals }))
                                      (K := fun a => holMrec hProgStep
                                        (ret (.inr (match a with
                                          | .inl _ => (some .error, state')
                                          | .inr (result, state'') =>
                                              (result, { state'' with
                                                locals := PanSemStateFiniteExact.resVarHOLFinite
                                                  state''.locals
                                                  (resultVariable,
                                                    s.locals.lookup resultVariable) })))))
                                      hbindH
                                  have hltH : nH < Nat.succ m := by omega
                                  obtain ⟨yH, hyH⟩ := ih nH hltH
                                    (fs.1, (holCompFfi fs (hProgMrec
                                      (β := HolFfiOutcome ⊕ List (BitVec 8))
                                      calleeProgram
                                      { s with locals := newLocals })).2)
                                    continuation
                                    (setVarBState resultVariable returnValue
                                      { state' with locals := s.locals })
                                    rH hTH
                                  rw [hyH] at hKH
                                  dsimp only at hKH
                                  rw [holMrec_simps_ret] at hKH
                                  exact ltreeRetTreeInr _ hKH
                            · simp only [hc, ite_false,
                                holMrec_simps_ret] at hK
                              exact ltreeRetTreeInr _ hK
                        | _ =>
                            dsimp only at hK
                            exact ltreeRetTreeInr _ hK
    | extCall functionName configuration configurationLength array arrayLength =>
        rw [holMrecExtCall functionName configuration configurationLength array
          arrayLength s] at h
        repeat (split at h)
        all_goals
          first
          | (rw [holLtreeRet] at h
             exact retTreeInr _ h)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               exact tauTauRetInr _ h)
    | shMemLoad operation kind name address =>
        rw [holMrecShMemLoad operation kind name address s] at h
        repeat (split at h)
        all_goals try split_ifs at h
        all_goals
          first
          | (rw [holLtreeRet] at h
             exact retTreeInr _ h)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               exact tauTauRetInr _ h)
    | shMemStore operation address value =>
        rw [holMrecShMemStore operation address value s] at h
        repeat (split at h)
        all_goals try split_ifs at h
        all_goals
          first
          | (rw [holLtreeRet] at h
             exact retTreeInr _ h)
          | (rw [holLtreeVis] at h
             repeat (split at h)
             all_goals try split_ifs at h
             all_goals
               try dsimp only at h
               try simp only [holMrec_simps_ret, holLtreeTau, holLtreeRet] at h
               exact tauTauRetInr _ h)

end Flapjack
