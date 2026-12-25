module

public import Flapjack.SemanticPrimitivesHOL.ApplyNumeric

@[expose] public section

/-! State, abort and FFI laws for source primitive application.

HOL's `semanticPrimitivesPropsTheory` proves that an aborting application keeps
the original state, that such an abort is never a timeout, and how the FFI
component of the state evolves. The untagged lemmas below carry the case
analysis over the assembled numeric and basic dispatchers; the tagged theorems
are the source statements themselves. -/
namespace Flapjack.SemanticPrimitivesHOL
open Flapjack.AstHOL

/-- The numeric dispatcher never aborts: every arm yields the original state
with a value or a raised exception. Untagged Flapjack infrastructure. -/
theorem doAppNumericCore_noAbort {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doAppNumericCore state op values = some (some (x, .err (.abort a)))) : False := by
  unfold doAppNumericCore at h
  repeat' split at h
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp only [Bind.bind, Option.bind_eq_some_iff] at h))
  all_goals (try (obtain ⟨w, _, h⟩ := h))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp at h))

/-- An aborting basic application returns the original state, and the abort is
the final-event case of the FFI call. Untagged Flapjack infrastructure. -/
theorem doAppBasic_abort {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : (doAppBasic state op values).getD none = some (x, .err (.abort a))) :
    x = state ∧ ∃ e, a = .ffiError e := by
  unfold doAppBasic at h
  repeat' first
    | split at h
    | simp only [Option.some.injEq] at h
    | simp [Option.bind_eq_some_iff] at h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h
  all_goals (try (simp at h))
  all_goals (try (refine ⟨?_, ?_⟩))
  all_goals (try (obtain ⟨hx, ha⟩ := h))
  all_goals (try (exact hx.symm))
  all_goals (try (exact ⟨_, ha.symm⟩))

/-- Every aborting source application returns the original state and reports an
FFI error. Untagged Flapjack infrastructure for the two HOL laws below. -/
theorem doApp_abort_state {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) :
    x = state ∧ ∃ e, a = .ffiError e := by
  cases op
  all_goals (try (simp only [doApp] at h))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp only [Bind.bind, Option.bind_eq_some_iff] at h))
  all_goals (try (simp only [Option.map_eq_some_iff] at h))
  all_goals (try (rcases h with ⟨w, _, h⟩))
  all_goals (try (cases w))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (exact doAppBasic_abort _ _ _ _ _ (by assumption)))
  all_goals (try (exfalso))
  all_goals (try (exact doAppNumericCore_noAbort _ _ _ _ _ (by assumption)))
  all_goals (try (simp at h))

/-- HOL's `do_app_type_error`: an aborting application leaves the state
unchanged. The proof reuses the untagged case analysis `doApp_abort_state`
against HOL's five-line `Cases_on`/`dsimp` script. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_type_error"]
theorem doApp_type_error {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) : x = state :=
  (doApp_abort_state state op values x a h).1

/-- HOL's `do_app_not_timeout`: an aborting application never reports a
timeout, because the only abort the dispatcher produces is an FFI final event. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_not_timeout"]
theorem doApp_not_timeout {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (a : Abort)
    (h : doApp state op values = some (x, .err (.abort a))) : a ≠ .timeoutError := by
  obtain ⟨e, rfl⟩ := (doApp_abort_state state op values x a h).2
  intro hc
  exact Abort.noConfusion hc

/-- A successful numeric application returns the original state. Untagged
Flapjack infrastructure for the FFI laws below. -/
theorem doAppNumericCore_state {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (res : Result Value Value)
    (h : doAppNumericCore state op values = some (some (x, res))) : x = state := by
  unfold doAppNumericCore at h
  repeat' split at h
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (simp only [Bind.bind, Option.bind_eq_some_iff] at h))
  all_goals (try (obtain ⟨w, _, h⟩ := h))
  all_goals (try (repeat' split at h))
  all_goals (try (simp only [Option.some.injEq] at h))
  all_goals (try (rw [Prod.mk.injEq] at h))
  all_goals (try (obtain ⟨hst, _⟩ := h))
  all_goals (try (exact hst.symm))
  all_goals (try rfl)

/-- A successful numeric application preserves the FFI component. Untagged
Flapjack infrastructure. -/
theorem doAppNumericCore_ffi {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (res : Result Value Value)
    (h : doAppNumericCore state op values = some (some (x, res))) : x.2 = state.2 := by
  rw [doAppNumericCore_state state op values x res h]

/-- A successful basic application for a non-FFI operation preserves the FFI
component; only the FFI case can change it. Untagged Flapjack infrastructure. -/
theorem doAppBasic_ffi {σ : Type} (state : Store Value × HolFfiState σ) (op : Op)
    (values : List Value) (x : Store Value × HolFfiState σ) (res : Result Value Value)
    (hne : ∀ s : Flapjack.Basis.Pure.MlString.MlString, op ≠ .ffi s)
    (h : (doAppBasic state op values).getD none = some (x, res)) : x.2 = state.2 := by
  cases op
  all_goals (try (exact absurd rfl (hne ‹Flapjack.Basis.Pure.MlString.MlString›)))
  all_goals (try (simp only [doAppBasic] at h))
  all_goals (repeat' (first
    | split at h
    | dsimp only at h
    | simp only [Option.some.injEq] at h
    | simp only [Bind.bind] at h
    | rw [Option.bind_eq_some_iff] at h
    | rw [Option.map_eq_some_iff] at h
    | obtain ⟨_, h⟩ := h
    | simp only [Option.getD_some] at h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h))
  all_goals (try (simp at h))
  all_goals (try (have hx := congrArg (fun r : BasicAppResult σ => r.1.2) h))
  all_goals (try (exact hx.symm))
  all_goals (try (contradiction))
  all_goals (try rfl)

/-- HOL's `do_app_ffi_unchanged`: an operation other than `FFI` never changes the
FFI component of the state. The proof splits the forty source operations
explicitly (HOL's `Cases_on op` plus `AllCaseEqs`), so the tagged proof is about
3x the six-line HOL script, inside the documented explicit-case-split
relaxation; the untagged helpers above are shared with the remaining laws. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_ffi_unchanged"]
theorem doApp_ffi_unchanged {σ : Type} (st : Store Value) (ffi : HolFfiState σ) (op : Op)
    (vs : List Value) (st' : Store Value) (ffi' : HolFfiState σ) (res : Result Value Value)
    (h : (∀ s : Flapjack.Basis.Pure.MlString.MlString, op ≠ .ffi s) ∧
      doApp (st, ffi) op vs = some ((st', ffi'), res)) : ffi = ffi' := by
  obtain ⟨hne, h⟩ := h
  cases op
  all_goals (try (exact absurd rfl (hne ‹Flapjack.Basis.Pure.MlString.MlString›)))
  all_goals (try (simp only [doApp] at h))
  all_goals (repeat' (first
    | split at h
    | dsimp only at h
    | simp only [Option.some.injEq] at h
    | simp only [Bind.bind] at h
    | rw [Option.bind_eq_some_iff] at h
    | rw [Option.map_eq_some_iff] at h
    | obtain ⟨_, h⟩ := h
    | simp only [Option.getD_some] at h
    | subst h
    | simp [boundsFailure, readIndexed, updateIndexed, thunkOp] at h))
  all_goals (try (simp at h))
  all_goals (try (exact (doAppBasic_ffi _ _ _ _ _ hne (by assumption)).symm))
  all_goals (try (exact (doAppNumericCore_ffi _ _ _ _ _ (by assumption)).symm))
  all_goals (try (have hx := congrArg (fun r : BasicAppResult σ => r.1.2) h))
  all_goals (try (exact hx.symm))
  all_goals (try (contradiction))
  all_goals (try rfl)

/-- A failing bounds check fails for any FFI state. Untagged Flapjack
infrastructure. -/
theorem boundsFailure_none_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (isUnsafe : Bool)
    (h : boundsFailure (refs, ffi) isUnsafe = none) :
    boundsFailure (refs, ffi') isUnsafe = none := by
  unfold boundsFailure at h ⊢
  repeat' split at h
  repeat' split
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try (contradiction))
  all_goals (try rfl)

/-- An out-of-range indexed read fails for any FFI state. Untagged Flapjack
infrastructure. -/
theorem readIndexed_none_ffi {σ τ α : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (isUnsafe : Bool) (items : List α) (index : Int)
    (toValue : α → Value)
    (h : readIndexed (refs, ffi) isUnsafe items index toValue = none) :
    readIndexed (refs, ffi') isUnsafe items index toValue = none := by
  unfold readIndexed at h ⊢
  repeat' split at h
  repeat' split
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try (exact boundsFailure_none_ffi _ _ _ _ (by assumption)))
  all_goals (try assumption)
  all_goals (try (contradiction))
  all_goals (try rfl)

/-- A failing indexed update fails for any FFI state. Untagged Flapjack
infrastructure. -/
theorem updateIndexed_none_ffi {σ τ α : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (isUnsafe : Bool) (address : Nat) (items : List α)
    (index : Int) (value : α) (asStore : List α → StoreValue Value)
    (h : updateIndexed (refs, ffi) isUnsafe address items index value asStore = none) :
    updateIndexed (refs, ffi') isUnsafe address items index value asStore = none := by
  unfold updateIndexed at h ⊢
  repeat' split at h
  repeat' split
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try (exact boundsFailure_none_ffi _ _ _ _ (by assumption)))
  all_goals (try assumption)
  all_goals (try (contradiction))
  all_goals (try rfl)

/-- A failing thunk operation fails for any FFI state. The thunk dispatcher is
polymorphic in its result's error type, so the statement pins it to `Value`.
Untagged Flapjack infrastructure. -/
theorem thunkOp_none_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (ffi' : HolFfiState τ) (op : ThunkOp) (values : List Value)
    (h : (thunkOp (refs, ffi) op values : Option (StoreFfi Value σ × Result Value Value))
      = none) :
    (thunkOp (refs, ffi') op values : Option (StoreFfi Value τ × Result Value Value))
      = none := by
  unfold thunkOp at h ⊢
  repeat' split at h
  repeat' split
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try assumption)
  all_goals (try (contradiction))
  all_goals (try rfl)
  all_goals (try simp_all)

/-- The store type check ignores the byte-array contents. Untagged Flapjack
infrastructure. -/
theorem storeValueSameType_w8array (old : StoreValue Value) (bytes bytes' : List (BitVec 8)) :
    storeValueSameType old (.w8array bytes) = storeValueSameType old (.w8array bytes') := by
  cases old
  all_goals (simp [storeValueSameType])

/-- A byte-array store assignment that fails for one byte list fails for any
other, because `storeAssign` consults only the slot and the value's constructor.
Untagged Flapjack infrastructure. -/
theorem storeAssign_w8array_none (address : Nat) (refs : Store Value)
    (bytes bytes' : List (BitVec 8))
    (h : storeAssign address (.w8array bytes) refs = none) :
    storeAssign address (.w8array bytes') refs = none := by
  unfold storeAssign at h ⊢
  cases hx : refs[address]? with
  | none => simp
  | some old =>
    simp only [hx, Bind.bind, Option.bind_some] at h ⊢
    rw [storeValueSameType_w8array old bytes bytes'] at h
    split at h
    split
    all_goals (try (simp at h))
    all_goals (try (simp at ⊢))
    all_goals (try (contradiction))
    all_goals (try rfl)
    all_goals (try simp_all)

/-- A byte-array store assignment succeeds whenever the slot holds a byte
array: the store type check holds and the address is in range. Untagged
Flapjack infrastructure. -/
theorem storeAssign_w8array_some (address : Nat) (refs : Store Value)
    (items bytes : List (BitVec 8))
    (h : storeLookup address refs = some (.w8array items)) :
    ∃ s', storeAssign address (.w8array bytes) refs = some s' := by
  unfold storeLookup at h
  unfold storeAssign
  rw [h]
  simp only [Bind.bind, Option.bind_some, storeValueSameType]
  exact ⟨_, rfl⟩

/-- The `∀ a, ¬ … = some a` form of a failed byte-array assignment is
refutable from a successful store lookup. Untagged Flapjack infrastructure. -/
theorem storeAssign_w8array_notAllNone (address : Nat) (refs : Store Value)
    (items bytes : List (BitVec 8))
    (h : storeLookup address refs = some (.w8array items)) :
    ¬ ∀ a : Store Value, ¬ storeAssign address (.w8array bytes) refs = some a := by
  intro hnone
  obtain ⟨s', hs'⟩ := storeAssign_w8array_some address refs items bytes h
  exact hnone s' hs'

/-- A failing numeric application fails for any FFI state. Untagged Flapjack
infrastructure. -/
theorem doAppNumericCore_none_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (args : List Value) (ffi' : HolFfiState τ)
    (h : doAppNumericCore (refs, ffi) op args = none) :
    doAppNumericCore (refs, ffi') op args = none := by
  unfold doAppNumericCore at h ⊢
  repeat' split at h
  repeat' split
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try assumption)
  all_goals (try (contradiction))
  all_goals (try rfl)
  all_goals (try simp_all)

/-- A failing basic application fails for any FFI state. Only the FFI case can
consult the FFI state, and there both branches yield a result, so `none` can
only come from the argument or store checks. Untagged Flapjack infrastructure. -/
theorem doAppBasic_none_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ) (op : Op)
    (args : List Value) (ffi' : HolFfiState τ)
    (h : (doAppBasic (refs, ffi) op args).getD none = none) :
    (doAppBasic (refs, ffi') op args).getD none = none := by
  cases op
  all_goals (try (simp only [doAppBasic] at h ⊢))
  all_goals (try (repeat' split at h))
  all_goals (try (repeat' split))
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try (exact readIndexed_none_ffi _ _ _ _ _ _ _ (by assumption)))
  all_goals (try (exact updateIndexed_none_ffi _ _ _ _ _ _ _ _ _ (by assumption)))
  all_goals (try (exact thunkOp_none_ffi _ _ _ _ _ (by assumption)))
  all_goals (try (exact boundsFailure_none_ffi _ _ _ _ (by assumption)))
  all_goals (try assumption)
  all_goals (try exfalso)
  all_goals (try (exact storeAssign_w8array_notAllNone _ _ _ _ (by assumption) (by assumption)))
  all_goals (try (contradiction))
  all_goals (try rfl)
  all_goals (try simp_all)

/-- HOL's `do_app_NONE_ffi`: failure does not depend on the FFI state, even
when the two states have unrelated types. HOL proves it with a five-line
`Cases_on`/`every_case_tac` script; the explicit per-operation split here is
about 2-3x that, inside the documented explicit-case-split relaxation. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_NONE_ffi"]
theorem doApp_none_ffi {σ τ : Type} (refs : Store Value) (ffi : HolFfiState σ) (op : Op)
    (args : List Value) (ffi' : HolFfiState τ)
    (h : doApp (refs, ffi) op args = none) : doApp (refs, ffi') op args = none := by
  cases op
  all_goals (try (simp only [doApp] at h ⊢))
  all_goals (try (repeat' split at h))
  all_goals (try (repeat' split))
  all_goals (try (simp at h))
  all_goals (try (simp at ⊢))
  all_goals (try (exact doAppBasic_none_ffi _ _ _ _ _ (by assumption)))
  all_goals (try (exact doAppNumericCore_none_ffi _ _ _ _ _ (by assumption)))
  all_goals (try assumption)
  all_goals (try (contradiction))
  all_goals (try rfl)
  all_goals (try simp_all)

/-- A successful HOL byte-store assignment writes exactly at its index. Untagged
Flapjack infrastructure for `do_app_ffi_changed`. -/
private theorem storeAssign_some_eq {α : Type} (n : Nat) (value : StoreValue α)
    (store updated : Store α) (h : storeAssign n value store = some updated) :
    updated = store.set n value := by
  unfold storeAssign at h
  cases hx : store[n]? with
  | none => simp [hx] at h
  | some old =>
      simp only [hx, Bind.bind, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq] at h
        exact h.symm
      · simp at h

/-- HOL `do_app_ffi_changed` (`semanticPrimitivesPropsScript.sml:273`): a
successful application that changes the FFI state must be a non-empty external
call on a byte-array literal, and the whole resulting state is described by the
oracle's return. HOL's seven existential witnesses keep their order s, conf,
lnum, ws, ffi_st, ws', b and its conjunction antecedent stays one hypothesis.

Length note: about 6x the twelve-line HOL script. HOL closes all operator and
argument shapes with `simp[do_app_def,thunk_op_def] >> Cases_on op >>
Cases_on vs >> dsimp[AllCaseEqs(),...]`; the Lean proof spells out the
non-FFI case through `doApp_ffi_unchanged`, then walks the FFI arm's argument
shapes, store lookup and `callFFIHOL` result explicitly. No extra mathematics
is added. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "do_app_ffi_changed"]
theorem doApp_ffi_changed {σ : Type} (st : Store Value) (ffi : HolFfiState σ) (op : Op)
    (vs : List Value) (st' : Store Value) (ffi' : HolFfiState σ) (res : Result Value Value)
    (h : doApp (st, ffi) op vs = some ((st', ffi'), res) ∧ ffi ≠ ffi') :
    ∃ (s conf : Flapjack.Basis.Pure.MlString.MlString) (lnum : Nat) (ws : List (BitVec 8))
      (ffi_st : σ) (ws' : List (BitVec 8)) (b : Bool),
      op = .ffi s ∧
      vs = [.litv (.strLit conf), .loc b lnum] ∧
      storeLookup lnum st = some (.w8array ws) ∧
      s ≠ Flapjack.Basis.Pure.MlString.MlString.implode [] ∧
      ffi.oracle (.extCall s) ffi.ffiState conf.explode ws = .ret ffi_st ws' ∧
      ws.length = ws'.length ∧
      st' = st.set lnum (.w8array ws') ∧
      ffi'.oracle = ffi.oracle ∧
      ffi'.ffiState = ffi_st ∧
      ffi'.ioEvents = ffi.ioEvents ++
        [{ name := .extCall s, configuration := conf.explode, bytes := ws.zip ws' }] := by
  obtain ⟨hdo, hne⟩ := h
  by_cases hffi : ∃ s, op = .ffi s
  · obtain ⟨s, rfl⟩ := hffi
    simp only [doApp, doAppNumericCore] at hdo
    simp only [doAppBasic, Option.getD_some] at hdo
    cases vs with
    | nil => simp at hdo
    | cons first rest =>
      cases rest with
      | nil => simp at hdo
      | cons second rest =>
        cases rest with
        | cons _ _ => simp at hdo
        | nil =>
          cases first with
          | litv l =>
            cases l with
            | strLit conf =>
              cases second with
              | loc b lnum =>
                try dsimp only at hdo
                cases hstore : storeLookup lnum st with
                | none =>
                    rw [hstore] at hdo
                    simp at hdo
                | some stored =>
                    cases stored with
                    | refv _ =>
                        rw [hstore] at hdo
                        simp at hdo
                    | varray _ =>
                        rw [hstore] at hdo
                        simp at hdo
                    | thunk _ _ =>
                        rw [hstore] at hdo
                        simp at hdo
                    | w8array ws =>
                        rw [hstore] at hdo
                        try dsimp only at hdo
                        cases hcall : callFFIHOL ffi (.extCall s) conf.explode ws with
                        | final event =>
                            rw [hcall] at hdo
                            simp only [Option.some.injEq, Prod.mk.injEq] at hdo
                            obtain ⟨⟨_, hffiEq⟩, _⟩ := hdo
                            exact absurd hffiEq hne
                        | ret ffiNew wsNew =>
                            rw [hcall] at hdo
                            simp only [Bind.bind, Option.bind_eq_some_iff, Option.some.injEq,
                              Prod.mk.injEq] at hdo
                            obtain ⟨store', hstore', hpair⟩ := hdo
                            obtain ⟨⟨hst, hffi'⟩, _⟩ := hpair
                            subst hst
                            subst hffi'
                            have hset : store' = st.set lnum (.w8array wsNew) :=
                              storeAssign_some_eq lnum (.w8array wsNew) st store' hstore'
                            by_cases hempty : s = Flapjack.Basis.Pure.MlString.MlString.implode []
                            · subst hempty
                              simp [callFFIHOL] at hcall
                              rcases hcall with ⟨hffiNew, _⟩
                              exact absurd hffiNew hne
                            · have hname : (.extCall s : HolFfiName) ≠
                                  .extCall (Flapjack.Basis.Pure.MlString.MlString.implode []) := by
                                intro hc
                                injection hc with hs
                                exact hempty hs
                              unfold callFFIHOL at hcall
                              rw [ite_eq_right hname] at hcall
                              cases hor : ffi.oracle (.extCall s) ffi.ffiState conf.explode ws with
                              | final outcome =>
                                  rw [hor] at hcall
                                  dsimp only at hcall
                                  simp at hcall
                              | ret ffi_st ws' =>
                                  rw [hor] at hcall
                                  dsimp only at hcall
                                  by_cases hl : ws'.length = ws.length
                                  · rw [ite_eq_left hl] at hcall
                                    simp only [HolFfiResult.ret.injEq] at hcall
                                    obtain ⟨hffiNew, hwsNew⟩ := hcall
                                    refine ⟨s, conf, lnum, ws, ffi_st, ws', b, rfl, rfl, hstore,
                                      hempty, hor, hl.symm, ?_, ?_, ?_, ?_⟩
                                    · rw [hset, hwsNew]
                                    · rw [← hffiNew]
                                    · rw [← hffiNew]
                                    · rw [← hffiNew]
                                  · rw [ite_eq_right hl] at hcall
                                    simp at hcall
              | conv _ _ => simp at hdo
              | closure _ _ _ => simp at hdo
              | recclosure _ _ _ => simp at hdo
              | litv _ => simp at hdo
              | vectorv _ => simp at hdo
              | env _ _ => simp at hdo
            | intLit _ => simp at hdo
            | char _ => simp at hdo
            | word8 _ => simp at hdo
            | word64 _ => simp at hdo
            | float64 _ => simp at hdo
          | conv _ _ => simp at hdo
          | closure _ _ _ => simp at hdo
          | recclosure _ _ _ => simp at hdo
          | loc _ _ => simp at hdo
          | vectorv _ => simp at hdo
          | env _ _ => simp at hdo
  · exact absurd (doApp_ffi_unchanged st ffi op vs st' ffi' res
      ⟨fun s h => hffi ⟨s, h⟩, hdo⟩) hne

end Flapjack.SemanticPrimitivesHOL
