module

public import Flapjack.HolRef

@[expose] public section

namespace Flapjack.Translator.Monadic.MonadBase

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "exc"]
inductive Exc (value exception : Type) where
  | success (result : value)
  | failure (error : exception)
  deriving Repr, DecidableEq

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "M"]
abbrev M (state value exception : Type) := state → Exc value exception × state

/-- Failure retains the state returned by the first computation. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_bind_def"]
def bind {state value result exception : Type}
    (x : M state value exception) (f : value → M state result exception) :
    M state result exception := fun s =>
  match x s with
  | (.success y, next) => f y next
  | (.failure error, next) => (.failure error, next)

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_ignore_bind_def"]
def ignoreBind {state value result exception : Type}
    (x : M state value exception) (f : M state result exception) :
    M state result exception := fun s =>
  match x s with
  | (.success _, next) => f next
  | (.failure error, next) => (.failure error, next)

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_return_def"]
def ret {state value exception : Type} (x : value) : M state value exception :=
  fun s => (.success x, s)

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_alloc_def"]
def arrayAlloc {state value exception : Type}
    (setArr : List value → state → state) (n : Nat) (x : value) :
    M state Unit exception :=
  fun s => (.success (), setArr (List.replicate n x) s)

@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "run_def"]
def run {state value exception : Type} (x : M state value exception) (s : state) :
    Exc value exception := (x s).1

/-- Original `liftM_def`: run `op` on the state projected by `read` and write
    the resulting state back through `write`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "liftM_def"]
def liftM {δ α β γ : Type} (read : δ → α) (write : (α → α) → δ → δ)
    (op : α → Exc β γ × α) : δ → Exc β γ × δ := fun state =>
  let (ret, new) := op (read state)
  (ret, write (fun _ => new) state)

/-- Original `otherwise_def`: `y` runs on the state where `x` failed. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "otherwise_def"]
def otherwise {α β γ : Type} (x y : M α β γ) : M α β γ := fun s =>
  match x s with
  | (.success v, s') => (.success v, s')
  | (.failure _, s') => y s'

/-- Original `can_def`: a guard that turns failure into `false`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "can_def"]
def can {α β γ δ : Type} (f : γ → M α δ β) (x : γ) : M α Bool β :=
  otherwise (ignoreBind (f x) (ret true)) (ret false)

/-- Original `ref_bind_def`: create a reference, map its value and continue with
    the resulting monad. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "ref_bind_def"]
def refBind {α δ ε γ ζ β : Type} (create : α → Exc ε γ × δ) (f : ε → δ → ζ)
    (pop : ζ → Exc β γ × δ) : α → Exc β γ × δ := fun s =>
  match create s with
  | (.success x, s') => pop (f x s')
  | (.failure x', s') => (.failure x', s')

/-- Original `Mget_ref_def`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Mget_ref_def"]
def mGetRef {α β γ : Type} (getVar : α → β) : M α β γ := fun s => (.success (getVar s), s)

/-- Original `Mset_ref_def`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Mset_ref_def"]
def mSetRef {α β γ δ : Type} (setVar : δ → α → γ) (x : δ) : α → Exc Unit β × γ :=
  fun s => (.success (), setVar x s)

/-- Original `st_ex_bind_CONG`: the congruence rule HOL exports for the
    termination prover. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_bind_CONG"]
theorem bindCong {α β γ δ : Type} (x : M α β γ) (s : α) (x' : M α β γ) (s' : α)
    (f f' : β → M α δ γ)
    (h : x = x' ∧ s = s' ∧ (∀ y s'', x' s' = (.success y, s'') → f y s'' = f' y s'')) :
    bind x f s = bind x' f' s' := by
  obtain ⟨rfl, rfl, h⟩ := h
  cases hx : x s with
  | mk r s'' =>
      cases r with
      | success v =>
          simp only [bind, hx]
          exact h v s'' hx
      | failure _ => simp only [bind, hx]

/-- Original `st_ex_ignore_bind_CONG`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_ignore_bind_CONG"]
theorem ignoreBindCong {α β γ δ : Type} (x : M α β γ) (s : α) (x' : M α β γ) (s' : α)
    (f f' : M α δ γ)
    (h : x = x' ∧ s = s' ∧ (∀ y s'', x' s' = (.success y, s'') → f s'' = f' s'')) :
    ignoreBind x f s = ignoreBind x' f' s' := by
  obtain ⟨rfl, rfl, h⟩ := h
  cases hx : x s with
  | mk r s'' =>
      cases r with
      | success v =>
          simp only [ignoreBind, hx]
          exact h v s'' hx
      | failure _ => simp only [ignoreBind, hx]

/-! ## Success and failure shapes of the monad primitives

The original `ml_monadBaseScript.sml:369-560` rules relate the monadic
operations to `M_success`/`M_failure` pairs. HOL's `exc` constructors are
`Exc.success`/`Exc.failure`, `st_ex_return` is `ret` and `st_ex_bind` is
`bind`. -/

/-- Original `st_ex_return_success` (`ml_monadBaseScript.sml:369`): a return
    succeeds with its argument and keeps the state. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_return_success"]
theorem ret_success {state value exception : Type} (v : value) (st : state)
    (r : Exc value exception) (st' : state) :
    (ret v st = (r, st')) ↔ r = .success v ∧ st' = st := by
  simp [ret]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Original `st_ex_bind_success` (`ml_monadBaseScript.sml:378`): a bind
    succeeds exactly through a successful first step. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "st_ex_bind_success"]
theorem bind_success {state value result exception : Type}
    (f : M state value exception) (g : value → M state result exception)
    (st : state) (st' : state) (v : result) :
    (bind f g st = (.success v, st')) ↔
      ∃ v' st'', f st = (.success v', st'') ∧ g v' st'' = (.success v, st') := by
  cases h : f st with
  | mk r s'' =>
    cases r with
    | success v' =>
      simp only [bind, h]
      constructor
      · intro hg
        exact ⟨v', s'', rfl, hg⟩
      · rintro ⟨a, b, ⟨rfl, rfl⟩, hg⟩
        exact hg
    | failure e =>
      simp only [bind, h]
      simp

/-- Original `otherwise_success` (`ml_monadBaseScript.sml:393`): `x otherwise y`
    succeeds when `x` succeeds or when `x` fails and `y` succeeds. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "otherwise_success"]
theorem otherwise_success {α β γ : Type} (x y : M α β γ) (s : α) (v : β) (s' : α) :
    (otherwise x y s = (.success v, s')) ↔
      x s = (.success v, s') ∨
        ∃ e s'', x s = (.failure e, s'') ∧ y s'' = (.success v, s') := by
  cases h : x s with
  | mk r s'' =>
    cases r with
    | success w => simp [otherwise, h]
    | failure e =>
      simp only [otherwise, h]
      constructor
      · intro hg
        exact Or.inr ⟨e, s'', rfl, hg⟩
      · rintro (hx | ⟨a, b, ⟨rfl, rfl⟩, hg⟩)
        · simp at hx
        · exact hg

/-- Original `otherwise_failure` (`ml_monadBaseScript.sml:407`): `x otherwise y`
    fails only when both alternatives fail. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "otherwise_failure"]
theorem otherwise_failure {α β γ : Type} (x y : M α β γ) (s : α) (e : γ) (s' : α) :
    (otherwise x y s = (.failure e, s')) ↔
      ∃ e' s'', x s = (.failure e', s'') ∧ y s'' = (.failure e, s') := by
  cases h : x s with
  | mk r s'' =>
    cases r with
    | success w => simp [otherwise, h]
    | failure e' =>
      simp only [otherwise, h]
      constructor
      · intro hg
        exact ⟨e', s'', rfl, hg⟩
      · rintro ⟨a, b, ⟨rfl, rfl⟩, hg⟩
        exact hg

/-- Original `otherwise_eq` (`ml_monadBaseScript.sml:420`): the full result shape
    of `x otherwise y`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "otherwise_eq"]
theorem otherwise_eq {α β γ : Type} (x y : M α β γ) (s : α) (r : Exc β γ) (s' : α) :
    (otherwise x y s = (r, s')) ↔
      (∃ v, (x s = (.success v, s') ∧ r = .success v) ∨
        ∃ e s'', x s = (.failure e, s'') ∧ y s'' = (.success v, s') ∧ r = .success v) ∨
      ∃ e e' s'', x s = (.failure e', s'') ∧ y s'' = (.failure e, s') ∧ r = .failure e := by
  cases r with
  | success v =>
    rw [otherwise_success]
    constructor
    · rintro (hx | ⟨e, s'', hx, hy⟩)
      · exact Or.inl ⟨v, Or.inl ⟨hx, rfl⟩⟩
      · exact Or.inl ⟨v, Or.inr ⟨e, s'', hx, hy, rfl⟩⟩
    · rintro (⟨v', hx | hx⟩ | ⟨e, e', s'', hf, hg, hr⟩)
      · obtain ⟨hxs, hvv⟩ := hx
        cases hvv
        exact Or.inl hxs
      · obtain ⟨e2, s2, hxs, hys, hvv⟩ := hx
        cases hvv
        exact Or.inr ⟨e2, s2, hxs, hys⟩
      · cases hr
  | failure e =>
    rw [otherwise_failure]
    constructor
    · rintro ⟨e', s'', hf, hg⟩
      exact Or.inr ⟨e, e', s'', hf, hg, rfl⟩
    · rintro (⟨v, hx | hx⟩ | ⟨e1, e', s'', hf, hg, hr⟩)
      · obtain ⟨hxs, hv⟩ := hx
        cases hv
      · obtain ⟨e2, s2, hxs, hys, hv⟩ := hx
        cases hv
      · cases hr
        exact ⟨e', s'', hf, hg⟩

/-- Original `can_success` (`ml_monadBaseScript.sml:438`): `can` never fails. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "can_success"]
theorem can_success {α β γ δ : Type} (f : γ → M α δ β) (x : γ) (s : α) (e : β)
    (s' : α) :
    (can f x s = (.failure e, s')) ↔ False := by
  rw [can]
  cases h : f x s with
  | mk r s'' =>
    cases r with
    | success v => simp [otherwise, ignoreBind, ret, h]
    | failure err => simp [otherwise, ignoreBind, ret, h]

/-- Original `Marray_alloc_success` (`ml_monadBaseScript.sml:546`): allocation
    always succeeds and stores the replicated array. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_alloc_success"]
theorem arrayAlloc_success {state value exception : Type}
    (setArr : List value → state → state) (n : Nat) (x : value) (s : state)
    (r : Exc Unit exception) (s' : state) :
    (arrayAlloc setArr n x s = (r, s')) ↔
      r = .success () ∧ s' = setArr (List.replicate n x) s := by
  simp [arrayAlloc]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Original `st_ex_return_success` (`inferPropsScript.sml:363`): `ret` succeeds
    with exactly the given value and unchanged state. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "st_ex_return_success"]
theorem retSuccess {state value exception : Type} (v : value) (s : state) (v' : value)
    (s' : state) :
    (ret (exception := exception) v s = ((.success v' : Exc value exception), s')) ↔
      v = v' ∧ s = s' := by
  simp [ret]

/-- Original `st_ex_bind_success` (`inferPropsScript.sml:371`): a successful bind
    decomposes into a successful first step and a successful continuation. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "st_ex_bind_success"]
theorem bindSuccess {state value result exception : Type}
    (f : M state value exception) (g : value → M state result exception)
    (s : state) (v : result) (s' : state) :
    (bind f g s = ((.success v : Exc result exception), s')) ↔
      ∃ v' st'', f s = ((.success v' : Exc value exception), st'') ∧
        g v' st'' = ((.success v : Exc result exception), s') := by
  cases h : f s with
  | mk outcome st =>
    cases outcome with
    | success v0 =>
      rw [bind, h]
      constructor
      · intro hg
        exact ⟨v0, st, rfl, hg⟩
      · rintro ⟨v', st'', he, hg⟩
        simp only [Prod.mk.injEq, Exc.success.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hg
    | failure e =>
      rw [bind, h]
      simp

/-- Original `st_ex_ignore_bind_success` (`inferPropsScript.sml:383`): the
    state-threading variant of `bindSuccess`. -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "st_ex_ignore_bind_success"]
theorem ignoreBindSuccess {state value result exception : Type}
    (f : M state value exception) (g : M state result exception)
    (s : state) (v : result) (s' : state) :
    (ignoreBind f g s = ((.success v : Exc result exception), s')) ↔
      ∃ v' st'', f s = ((.success v' : Exc value exception), st'') ∧
        g st'' = ((.success v : Exc result exception), s') := by
  cases h : f s with
  | mk outcome st =>
    cases outcome with
    | success v0 =>
      rw [ignoreBind, h]
      constructor
      · intro hg
        exact ⟨v0, st, rfl, hg⟩
      · rintro ⟨v', st'', he, hg⟩
        simp only [Prod.mk.injEq, Exc.success.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hg
    | failure e =>
      rw [ignoreBind, h]
      simp

end Flapjack.Translator.Monadic.MonadBase
