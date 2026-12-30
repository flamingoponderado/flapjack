module

public import Flapjack.Compiler.Inference.InferT.Display
public import Flapjack.Compiler.Inference.Infer.HOLState
public import Flapjack.Compiler.Inference.Unify.Walkstar
public import Flapjack.Misc.Location
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Generic inference state-and-exception operations and diagnostics. -/
namespace Flapjack.Compiler.Inference.Infer.Operations
open Flapjack.TypeSystemHOL Flapjack.NamespaceHOL Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString Flapjack.Translator.Monadic.MonadBase
  Flapjack.Compiler.Inference.InferTDisplay Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Unify

@[hol "cakeml/compiler/inference/inferScript.sml" "option_case_rand"]
theorem optionCaseRand {α β γ : Type} (x : Option α) (y : β → γ)
    (f : α → β → γ) (s : β) :
    (match x with | none => y | some a => f a) s =
      match x with | none => y s | some a => f a s := by
  cases x <;> rfl

@[hol "cakeml/compiler/inference/inferScript.sml" "FUN_EQ_THM_state"]
theorem funEqThmState {α β : Type} (f g : α → β) :
    f = g ↔ ∀ s, f s = g s := by
  constructor
  · intro h s; rw [h]
  · exact funext

@[hol "cakeml/compiler/inference/inferScript.sml" "st_ex_bind_failure"]
theorem bindFailure {state value result error : Type}
    (f : M state value error) (g : value → M state result error)
    (s s' : state) (r : error) :
    bind f g s = (.failure r, s') ↔
      f s = (.failure r, s') ∨
        ∃ x st, f s = (.success x, st) ∧ g x st = (.failure r, s') := by
  cases h : f s with
  | mk outcome st =>
    cases outcome <;> simp [Flapjack.Translator.Monadic.MonadBase.bind, h, and_assoc]

@[hol "cakeml/compiler/inference/inferScript.sml" "err_var"]
abbrev ErrVar := TenvAbbrev

@[hol "cakeml/compiler/inference/inferScript.sml" "loc_err_info"]
structure LocErrInfo where
  loc : Option Locs
  err : ErrVar

@[hol "cakeml/compiler/inference/inferScript.sml" "failwith_def"]
def failwith {state value error : Type} (l : LocErrInfo) (msg : error) :
    M state value (Option Locs × error) :=
  fun s => (.failure (l.loc, msg), s)

@[hol "cakeml/compiler/inference/inferScript.sml" "guard_def"]
def guard {state error : Type} (p : Bool) (l : LocErrInfo) (msg : error) :
    M state Unit (Option Locs × error) :=
  if p then ret () else failwith l msg

@[hol "cakeml/compiler/inference/inferScript.sml" "bind_guard"]
theorem bindGuard {state value error : Type} (p : Bool) (l : LocErrInfo) (msg : error)
    (next : Unit → M state value (Option Locs × error)) :
    bind (guard p l msg) next = fun s =>
      if p then next () s else (.failure (l.loc, msg), s) := by
  cases p <;> rfl

@[hol "cakeml/compiler/inference/inferScript.sml" "ignore_bind_guard"]
theorem ignoreBindGuard {state value error : Type} (p : Bool) (l : LocErrInfo) (msg : error)
    (next : M state value (Option Locs × error)) :
    ignoreBind (guard p l msg) next = fun s =>
      if p then next s else (.failure (l.loc, msg), s) := by
  cases p <;> rfl

@[hol "cakeml/compiler/inference/inferScript.sml" "st_ex_bind_pair"]
theorem bindPair {state a b value error : Type} (op : M state (a × b) error)
    (next : a × b → M state value error) :
    bind op next = fun s =>
      match op s with
      | (.success (x, y), s') => next (x, y) s'
      | (.failure e, s') => (.failure e, s') := by
  funext s
  cases h : op s with
  | mk result state => cases result with
    | success pair =>
      rcases pair with ⟨x, y⟩
      simp [Flapjack.Translator.Monadic.MonadBase.bind, h]
    | failure e => simp [Flapjack.Translator.Monadic.MonadBase.bind, h]

@[hol "cakeml/compiler/inference/inferScript.sml" "st_ex_bind_triple"]
theorem bindTriple {state a b c value error : Type} (op : M state (a × b × c) error)
    (next : a × b × c → M state value error) :
    bind op next = fun s =>
      match op s with
      | (.success (x, y, z), s') => next (x, y, z) s'
      | (.failure e, s') => (.failure e, s') := by
  funext s
  cases h : op s with
  | mk result state => cases result with
    | success triple => rcases triple with ⟨x, y, z⟩; simp [Flapjack.Translator.Monadic.MonadBase.bind, h]
    | failure e => simp [Flapjack.Translator.Monadic.MonadBase.bind, h]

@[hol "cakeml/compiler/inference/inferScript.sml" "read_def"]
def read {state error : Type} : M state state error :=
  fun s => (.success s, s)

@[hol "cakeml/compiler/inference/inferScript.sml" "write_def"]
def write {state error : Type} (v : state) : M state Unit error :=
  fun _ => (.success (), v)

/-- Re-exported canonical codec witness for the `InferState.subst` field: the
operations below read the substitution from the state, so this module states the
roundtrip locally (the proof is the one from `Infer.HOLState`). -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- HOL `apply_subst`: read the current substitution and normalize `t` with it.
This is the monadic source operation; the pure `Unify.applySubst` renders HOL
`capply_subst` from `unifyScript.sml` and is a different declaration.
Equal to HOL's for well-formed substitutions only: outside `t_wfs` HOL
leaves `t_walkstar` unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "apply_subst_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def applySubst {error : Type} (t : InferT) : M InferState InferT error :=
  bind read fun st => ret (tWalkstar st.subst t)
/-- HOL `apply_subst_list`: read the current substitution and normalize every
listed type with it. Equal to HOL's for well-formed substitutions only: outside `t_wfs` HOL
leaves `t_walkstar` unspecified and Lean makes a choice. -/
@[hol "cakeml/compiler/inference/inferScript.sml" "apply_subst_list_def"
  (fmap_as_finite_support := [subst]) (equal_on_wfs_substitutions)]
noncomputable def applySubstList {error : Type} (ts : List InferT) :
    M InferState (List InferT) error :=
  bind read fun st => ret (ts.map (tWalkstar st.subst))

@[hol "cakeml/compiler/inference/inferScript.sml" "lookup_st_ex_def"]
def lookupStEx {state value : Type} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString value) :
    M state value (Option Locs × MlString) :=
  fun st => match nsLookup env id with
    | none => (.failure (l.loc, MlString.concat [ofString "Undefined ", kind, ofString ": ", idToString id]), st)
    | some v => (.success v, st)

/-- Original `failwith_success` (`inferPropsScript.sml:486`): `failwith` never
    succeeds. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "failwith_success"]
theorem failwithSuccess {state value error : Type} (l : LocErrInfo) (msg : error)
    (s : state) (v : value) (s' : state) :
    (failwith (value := value) l msg s = (.success v, s')) ↔ False := by
  simp [failwith]

/-- Original `guard_success` (`inferPropsScript.sml:569`): a passing guard
    succeeds with unit and leaves the state unchanged. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "guard_success"]
theorem guardSuccess {state error : Type} (p : Bool) (l : LocErrInfo) (msg : error)
    (s : state) (v : Unit) (s' : state) :
    (guard p l msg s = (.success v, s')) ↔ p ∧ v = () ∧ s = s' := by
  cases p with
  | true =>
    simp [guard, ret]
  | false =>
    simp [guard, failwith]

/-- Original `lookup_st_ex_success` (`inferPropsScript.sml:492`): a successful
    namespace lookup returns the found binding and keeps the state. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "lookup_st_ex_success"]
theorem lookupStExSuccess {state value : Type} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString value)
    (s : state) (v : value) (s' : state) :
    (lookupStEx l kind id env s = (.success v, s')) ↔
      nsLookup env id = some v ∧ s = s' := by
  simp [lookupStEx]
  cases nsLookup env id with
  | none => simp
  | some w => simp

/-- Original `apply_subst_success` (`inferPropsScript.sml:423`): applying the
    current substitution succeeds with the normalised type, keeping the state. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "apply_subst_success"]
theorem applySubstSuccess {error : Type} (t : InferT) (s : InferState) (t2 : InferT)
    (s2 : InferState) :
    (applySubst (error := error) t s = (.success t2, s2)) ↔
      s2 = s ∧ t2 = tWalkstar s.subst t := by
  simp [applySubst, Flapjack.Translator.Monadic.MonadBase.bind, read, ret]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.symm, h1.symm⟩

/-- Original `option_case_eq` (`inferPropsScript.sml:714`): a monadic option
    case succeeds exactly when the chosen branch does, with the same
    discriminant. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "option_case_eq"]
theorem optionCaseSuccessEq {α state value error : Type} (opt : Option α)
    (f : M state value error) (g : α → M state value error)
    (v : value) (s : state) (s' : state) :
    ((match opt with | none => f | some x => g x) s =
        ((.success v : Exc value error), s')) ↔
      (opt = none ∧ f s = ((.success v : Exc value error), s')) ∨
        ∃ x, opt = some x ∧ g x s = ((.success v : Exc value error), s') := by
  cases opt with
  | none => simp
  | some x => simp

end Flapjack.Compiler.Inference.Infer.Operations
