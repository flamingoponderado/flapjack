import Flapjack.Pancake.Semantics.PanItree.Theorems

namespace Flapjack

open Flapjack.Pancake.PanLang (MlS ShapeHOL ExpHOL ProgHOL sizeOfShapeWithContextHOL)
open Flapjack.Basis.Pure.MlString
open PanSemStateFiniteExact



/-- `Ret` injection on the reviewed carrier. -/
private theorem retInj {α ε ρ : Type} {a b : ρ} (h : (ret a : HolItree α ε ρ) = ret b) :
    a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).1 a b |>.mp h

/-- `Tau` injection on the reviewed carrier. -/
private theorem tauInj {α ε ρ : Type} {a b : HolItree α ε ρ} (h : tau a = tau b) : a = b :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).2.1 a b |>.mp h

/-- A `Tau` is never a `Ret`. -/
private theorem tauNeRet {α ε ρ : Type} (a : HolItree α ε ρ) (b : ρ) :
    (tau a : HolItree α ε ρ) ≠ ret b := (itree_distinct.1 b a).symm

/-- A `Ret` is never a `Tau` iterate of a `Ret`. -/
private theorem retNeTauIter {α ε ρ : Type} (a : ρ) (n : Nat) (b : ρ) :
    (ret a : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) := by
  exact itree_distinct.1 a _

/-- A `Vis` is never a `Tau` iterate of a `Ret`. -/
private theorem visNeTauIter {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (n : Nat)
    (b : ρ) : (vis e g : HolItree α ε ρ) ≠ tau ((tau^[n]) (ret b)) := by
  exact (itree_distinct.2.2 _ e g).symm

/-- A `Vis` is never a `Ret`. -/
private theorem visNeRet {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) (b : ρ) :
    (vis e g : HolItree α ε ρ) ≠ ret b := (itree_distinct.2.1 b e g).symm

/-- A `Ret` equal to a `Tau` iterate of a `Ret` has the same value. -/
private theorem retEqTauIter {α ε ρ : Type} (r : ρ) (n : Nat) (x : ρ)
    (h : (ret r : HolItree α ε ρ) = (tau^[n]) (ret x)) : r = x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact retInj h
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact absurd h (retNeTauIter r j x)

/-- A `Tau` equal to a `Tau` iterate of a `Ret` peels one step. -/
private theorem tauEqTauIter {α ε ρ : Type} (X : HolItree α ε ρ) (n : Nat) (x : ρ)
    (h : (tau X : HolItree α ε ρ) = (tau^[n]) (ret x)) :
    ∃ j, n = j + 1 ∧ X = (tau^[j]) (ret x) := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply] at h
      exact absurd h (tauNeRet _ _)
  | succ j =>
      rw [Function.iterate_succ_apply'] at h
      exact ⟨j, rfl, tauInj h⟩

/-- A `mrec` of a `Ret` can only be a `Ret` at the same value. -/
private theorem mrecRetRet {α β γ δ : Type} (rh : δ → HolItree α (δ ⊕ β) α) (r : γ)
    (n : Nat) (x : γ) (h : holMrec rh (ret r : HolItree α (δ ⊕ β) γ) = (tau^[n]) (ret x)) :
    r = x := by
  cases n with
  | zero =>
      rw [Function.iterate_zero_apply, holMrec_simps_ret] at h
      exact retInj h
  | succ j =>
      rw [Function.iterate_succ_apply', holMrec_simps_ret] at h
      exact absurd h (retNeTauIter r j x)

theorem holMrecFunpowRetINR {width : Nat} [NeZero width]
    (p : ProgHOL width) (state : PanBStateFiniteExact width) (n : Nat)
    (x : PanItreePayload width)
    (h : hProgMrec (β := HolFfiOutcome ⊕ List (BitVec 8)) p state = (tau^[n]) (ret x)) :
    ∃ y : Option (PanSemResultExact width) × PanBStateFiniteExact width, x = .inr y := by
  classical
  induction n using Nat.strongRecOn generalizing p state x with
  | ind n ih =>
    cases n with
    | zero =>
        rw [Function.iterate_zero_apply] at h
        exact holMrecRetINR p state x h
    | succ m =>
        cases p with
        | skip =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).1,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | annot tag text =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state tag text).2.2.2.1, Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | «break» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.1,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | «continue» =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.2.2.2,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | tick =>
            rw [(holMrecProgTriv (β := HolFfiOutcome ⊕ List (BitVec 8))
              (γ := HolFfiOutcome ⊕ List (BitVec 8)) (δ := HolFfiOutcome ⊕ List (BitVec 8))
              (ε := HolFfiOutcome ⊕ List (BitVec 8)) (ζ := HolFfiOutcome ⊕ List (BitVec 8))
              state (MlString.implode []) (MlString.implode [])).2.2.1,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | «return» value =>
            rw [holMrecReturn value, Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | raise exceptionId value =>
            rw [holMrecRaise exceptionId value, Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | assign kind name value =>
            rw [holMrecAssign (β := HolFfiOutcome ⊕ List (BitVec 8)) kind name value,
              Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state value with
            | none =>
                simp only [hE] at h
                exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
            | some value' =>
                simp only [hE] at h
                exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | primitive name operation arguments =>
            rw [holMrecPrimitive (β := HolFfiOutcome ⊕ List (BitVec 8)) name operation arguments,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | store destination source =>
            rw [holMrecStore (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | store32 destination source =>
            rw [holMrecStore32 (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | storeByte destination source =>
            rw [holMrecStoreByte (β := HolFfiOutcome ⊕ List (BitVec 8)) destination source,
              Function.iterate_succ_apply'] at h
            exact absurd h ((itree_distinct (α := PanItreePayload width) (ε := HolFfiName × List (BitVec 8) × List (BitVec 8))).1 _ _)
        | dec name shape initializer body =>
            rw [holMrecDec name shape initializer body, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state initializer with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some value =>
                simp only [hE] at h
                cases hs : shapeEqHOL (shapeOfHOLExact value) shape with
                | false =>
                    simp only [hs] at h
                    exact absurd h (retNeTauIter _ _ _)
                | true =>
                    simp only [hs] at h
                    have h2 := tauInj h
                    obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                    obtain ⟨y, hr⟩ := ih n' (by omega) body (setVarBState name value state) r hA
                    rw [hr] at hk
                    obtain ⟨result, state'⟩ := y
                    dsimp only at hk
                    cases m2 with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hk
                        exact ⟨_, (retInj hk).symm⟩
                    | succ j =>
                        rw [Function.iterate_succ_apply'] at hk
                        exact absurd hk (retNeTauIter _ _ _)
        | seq first second =>
            rw [holMrecSeq first second, Function.iterate_succ_apply'] at h
            have h2 := tauInj h
            obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
            obtain ⟨y, hr⟩ := ih n' (by omega) first state r hA
            rw [hr] at hk
            obtain ⟨result, state'⟩ := y
            dsimp only at hk
            cases result with
            | none =>
                cases m2 with
                | zero =>
                    rw [Function.iterate_zero_apply] at hk
                    exact absurd hk (tauNeRet _ x)
                | succ j =>
                    rw [Function.iterate_succ_apply'] at hk
                    have h3 := tauInj hk
                    obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ := holBindFunpowRet _ _ j x h3
                    obtain ⟨y2, hr2⟩ := ih n2 (by omega) second state' r2 hB
                    rw [hr2] at hk2
                    obtain ⟨res2, st2⟩ := y2
                    dsimp only at hk2
                    cases m3 with
                    | zero =>
                        rw [Function.iterate_zero_apply] at hk2
                        exact ⟨_, (retInj hk2).symm⟩
                    | succ l =>
                        rw [Function.iterate_succ_apply'] at hk2
                        exact absurd hk2 (retNeTauIter _ _ _)
            | some result =>
                cases m2 with
                | zero =>
                    rw [Function.iterate_zero_apply] at hk
                    exact ⟨_, (retInj hk).symm⟩
                | succ j =>
                    rw [Function.iterate_succ_apply'] at hk
                    exact absurd hk (retNeTauIter _ _ _)
        | ite guard thenBranch elseBranch =>
            rw [holMrecIf guard thenBranch elseBranch, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state guard with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some v =>
                simp only [hE] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        have h2 := tauInj h
                        obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                        obtain ⟨y, hr⟩ := ih n' (by omega)
                          (if bits ≠ 0 then thenBranch else elseBranch) state r hA
                        rw [hr] at hk
                        dsimp only at hk
                        cases m2 with
                        | zero =>
                            rw [Function.iterate_zero_apply] at hk
                            exact ⟨y, (retInj hk).symm⟩
                        | succ j =>
                            rw [Function.iterate_succ_apply'] at hk
                            exact absurd hk (retNeTauIter _ _ _)
                | rStruct fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
                | nStruct nm fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
        | «while» guard body =>
            rw [holMrecWhile guard body, Function.iterate_succ_apply'] at h
            cases hE : evalBStateHOLFinite state guard with
            | none =>
                simp only [hE] at h
                exact absurd h (retNeTauIter _ _ _)
            | some v =>
                simp only [hE] at h
                cases v with
                | val wv =>
                    cases wv with
                    | word bits =>
                        dsimp only at h
                        by_cases hz : bits = 0
                        · simp only [if_pos hz] at h
                          exact absurd h (retNeTauIter _ _ _)
                        · simp only [if_neg hz] at h
                          have h2 := tauInj h
                          obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                          obtain ⟨y, hr⟩ := ih n' (by omega) body state r hA
                          rw [hr] at hk
                          obtain ⟨result, state'⟩ := y
                          dsimp only at hk
                          cases result with
                          | none =>
                              cases m2 with
                              | zero =>
                                  rw [Function.iterate_zero_apply] at hk
                                  exact absurd hk (tauNeRet _ x)
                              | succ j =>
                                  rw [Function.iterate_succ_apply'] at hk
                                  have h3 := tauInj hk
                                  exact ih j (by omega) (ProgHOL.while guard body) state' x h3
                          | some res =>
                              cases res with
                              | «break» =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact ⟨_, (retInj hk).symm⟩
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      exact absurd hk (retNeTauIter _ _ _)
                              | «continue» =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact absurd hk (tauNeRet _ x)
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      have h3 := tauInj hk
                                      exact ih j (by omega) (ProgHOL.while guard body) state' x h3
                              | _ =>
                                  cases m2 with
                                  | zero =>
                                      rw [Function.iterate_zero_apply] at hk
                                      exact ⟨_, (retInj hk).symm⟩
                                  | succ j =>
                                      rw [Function.iterate_succ_apply'] at hk
                                      exact absurd hk (retNeTauIter _ _ _)
                | rStruct fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
                | nStruct nm fields =>
                    dsimp only at h
                    exact absurd h (retNeTauIter _ _ _)
        | call callType functionName arguments =>
            rcases callType with _ | ⟨kOpt, hOpt⟩
            all_goals try (rcases kOpt with _ | ⟨callKind, callFname⟩)
            all_goals try (rcases hOpt with _ | ⟨handlerId, handlerVar, handlerProg⟩)
            all_goals
              rw [holMrecCall, Function.iterate_succ_apply'] at h
              cases hM : arguments.mapM (evalBStateHOLFinite state) with
              | none =>
                  simp only [hM] at h
                  exact absurd h (retNeTauIter _ _ _)
              | some args =>
                  simp only [hM] at h
                  cases hL : lookupCodeCanonicalHOL state.code functionName args with
                  | none =>
                      simp only [hL] at h
                      exact absurd h (retNeTauIter _ _ _)
                  | some entry =>
                      obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                      simp only [hL] at h
                      have h2 := tauInj h
                      obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                      obtain ⟨y, hr⟩ := ih n' (by omega) calleeProgram
                        { state with locals := newLocals } r hA
                      obtain ⟨result, state'⟩ := y
                      cases result with
                      | none =>
                          rw [hr] at hk
                          simp only [hHandleCallRet, holMrec_simps_ret] at hk
                          exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                      | some res =>
                          cases res with
                          | error =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | timeOut =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | «break» =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | «continue» =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | finalFfi _ =>
                              rw [hr] at hk
                              simp only [hHandleCallRet, holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | returned returnValue =>
                              rw [hr] at hk
                              simp only [hHandleCallRet] at hk
                              all_goals try split_ifs at hk
                              all_goals
                                try dsimp only at hk
                                try simp only [holMrec_simps_ret] at hk
                                exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                          | exception exceptionId exceptionValue =>
                              rw [hr] at hk
                              simp only [hHandleCallRet] at hk
                              all_goals try split_ifs at hk
                              all_goals try (split at hk)
                              all_goals try split_ifs at hk
                              all_goals
                                try (rw [holMrec_simps_vis_inl] at hk
                                     obtain ⟨j, rfl, hX⟩ := tauEqTauIter _ m2 x hk
                                     rw [holMrec_bind] at hX
                                     obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                       holBindFunpowRet _ _ j x hX
                                     obtain ⟨y2, hr2⟩ := ih n2 (by omega) _ _ r2 hB
                                     rw [hr2] at hk2
                                     obtain ⟨res2, st2⟩ := y2
                                     try dsimp only at hk2
                                     simp only [holMrec_simps_ret] at hk2
                                     exact ⟨_, (retEqTauIter _ _ _ hk2).symm⟩)
                              all_goals
                                try dsimp only at hk
                                try simp only [holMrec_simps_ret] at hk
                                exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
        | decCall resultVariable shape functionName arguments continuation =>
            rw [holMrecDecCall resultVariable shape functionName arguments continuation,
              Function.iterate_succ_apply'] at h
            cases hM : arguments.mapM (evalBStateHOLFinite state) with
            | none =>
                simp only [hM] at h
                exact absurd h (retNeTauIter _ _ _)
            | some args =>
                simp only [hM] at h
                cases hL : lookupCodeCanonicalHOL state.code functionName args with
                | none =>
                    simp only [hL] at h
                    exact absurd h (retNeTauIter _ _ _)
                | some entry =>
                    obtain ⟨calleeProgram, newLocals, resultShape⟩ := entry
                    simp only [hL] at h
                    have h2 := tauInj h
                    obtain ⟨r, n', m2, hA, hk, hsum⟩ := holBindFunpowRet _ _ m x h2
                    obtain ⟨y, hr⟩ := ih n' (by omega) calleeProgram
                      { state with locals := newLocals } r hA
                    obtain ⟨result, state'⟩ := y
                    cases result with
                    | none =>
                        rw [hr] at hk
                        simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                        exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                    | some res =>
                        cases res with
                        | error =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | timeOut =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | «break» =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | «continue» =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | finalFfi _ =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | returned returnValue =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet] at hk
                            split_ifs at hk
                            case pos =>
                              rw [holMrec_simps_vis_inl] at hk
                              obtain ⟨j, rfl, hX⟩ := tauEqTauIter _ m2 x hk
                              rw [holMrec_bind] at hX
                              obtain ⟨r2, n2, m3, hB, hk2, hsum2⟩ :=
                                holBindFunpowRet _ _ j x hX
                              obtain ⟨y2, hr2⟩ := ih n2 (by omega) _ _ r2 hB
                              rw [hr2] at hk2
                              obtain ⟨res2, st2⟩ := y2
                              try dsimp only at hk2
                              simp only [holMrec_simps_ret] at hk2
                              exact ⟨_, (retEqTauIter _ _ _ hk2).symm⟩
                            case neg =>
                              try dsimp only at hk
                              simp only [holMrec_simps_ret] at hk
                              exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
                        | exception exceptionId exceptionValue =>
                            rw [hr] at hk
                            simp only [hHandleDecCallRet, holMrec_simps_ret] at hk
                            exact ⟨_, (retEqTauIter _ _ _ hk).symm⟩
        | extCall functionName configurationPtr configurationLength arrayPointer arrayLength =>
            rw [holMrecExtCall functionName configurationPtr configurationLength
              arrayPointer arrayLength, Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)
        | shMemLoad operation kind name address =>
            rw [holMrecShMemLoad operation kind name address,
              Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              try split_ifs at h
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)
        | shMemStore operation address value =>
            rw [holMrecShMemStore operation address value,
              Function.iterate_succ_apply'] at h
            repeat (split at h)
            all_goals
              try split_ifs at h
            all_goals
              first
              | exact absurd h (retNeTauIter _ _ _)
              | exact absurd h (visNeTauIter _ _ _ _)

end Flapjack
