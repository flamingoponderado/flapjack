module

public import Flapjack.HolRef
public import Flapjack.Translator.Monadic.MonadBase
public import Flapjack.Translator.Monadic.MonadBase.ListPrimitives
public import Flapjack.Translator.Monadic.MonadBase.ArrayLength
public import Flapjack.Misc.ListEl

@[expose] public section

/-!
# ml_monadBase fixed-array primitives

Ports of the fixed-array operations of
`cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml:123-214` that are
not in the canonical `ListPrimitives`/`ArrayLength` modules (`Msub`/`Mupdate`,
their failure equations and `Marray_length` live there). HOL
represents a fixed array in the monad state as a list, so the Lean carrier is
`List`; an out-of-range index fails with the supplied exception and leaves
the state unchanged, exactly as in HOL. The success theorem uses `holEl n l`;
under `n < LENGTH l` it agrees with the bounded `l[n]`.
-/

namespace Flapjack.Translator.Monadic.MonadBase

/-- Exact HOL `Msub_eq` (`ml_monadBaseScript.sml:131-138`):
`!l n e. n < LENGTH l ==> Msub e n l = M_success (EL n l)`, HOL `EL` as the
exact `holEl` (HOL types are inhabited, hence `[Nonempty value]`). -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Msub_eq"
  (total_function_inhabitants := [value])]
theorem msubEq {value exception : Type} [Nonempty value] :
    ∀ (l : List value) (n : Nat) (e : exception),
      n < l.length → mSub e n l = .success (holEl n l) := by
  intro l
  induction l with
  | nil => intro n e h; simp at h
  | cons x l ih =>
      intro n e h
      cases n with
      | zero => simp [mSub, holEl, holHd]
      | succ n =>
          simp only [mSub, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, holEl, List.tail_cons]
          exact ih n e (by simp at h; omega)

/-- Exact HOL `Mupdate_eq` (`ml_monadBaseScript.sml:163-170`); HOL `LUPDATE x n l`
is `l.set n x`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Mupdate_eq"]
theorem mupdateEq {value exception : Type} :
    ∀ (l : List value) (n : Nat) (x : value) (e : exception),
      n < l.length → mUpdate e x n l = .success (l.set n x) := by
  intro l
  induction l with
  | nil => intro n x e h; simp at h
  | cons y l ih =>
      intro n x e h
      cases n with
      | zero => simp [mUpdate]
      | succ n =>
          simp only [mUpdate, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [ih n x e (by simp at h; omega)]
          rfl

/-- HOL `Marray_sub` (`ml_monadBaseScript.sml:204-207`). -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_sub_def"]
def arraySub {state value exception : Type} (getArr : state → List value)
    (e : exception) (n : Nat) : M state value exception :=
  fun s => (mSub e n (getArr s), s)

/-- HOL `Marray_update` (`ml_monadBaseScript.sml:209-214`): on failure the
state is unchanged. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_update_def"]
def arrayUpdate {state value exception : Type} (getArr : state → List value)
    (setArr : List value → state → state) (e : exception) (n : Nat) (x : value) :
    M state Unit exception :=
  fun s =>
    match mUpdate e x n (getArr s) with
    | .success a => (.success (), setArr a s)
    | .failure e => (.failure e, s)

/-! ## Success and failure shapes of the array primitives

The original `ml_monadBaseScript.sml:457-530` rules (`Marray_sub_success`,
`Marray_sub_failure`, `Marray_sub_eq`, `Marray_update_success`,
`Marray_update_failure`, `Marray_update_eq`) relate the array operations to
`M_success`/`M_failure` pairs. HOL's `LUPDATE x n l` is Lean's `l.set n x` and
`EL n l` is the reviewed `holEl n l`. -/

/-- A failed subscript is exactly an out-of-range index; the proof is structural
    so it needs no inhabitant for the element type. -/
theorem msubFailureIff {value exception : Type} (l : List value) (n : Nat)
    (e e' : exception) :
    (mSub e n l = .failure e') ↔ (l.length ≤ n ∧ e' = e) := by
  induction l generalizing n with
  | nil => simp [mSub, eq_comm]
  | cons x xs ih =>
    cases n with
    | zero => simp [mSub]
    | succ n =>
      simp only [List.length_cons, Nat.succ_le_succ_iff]
      simp only [mSub, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [ih n]

/-- A failed update is exactly an out-of-range index. -/
theorem mupdateFailureIff {value exception : Type} (l : List value) (n : Nat)
    (x : value) (e e' : exception) :
    (mUpdate e x n l = .failure e') ↔ (l.length ≤ n ∧ e' = e) := by
  by_cases h : n < l.length
  · rw [mupdateEq l n x e h]
    constructor
    · intro he
      simp at he
    · rintro ⟨hle, -⟩
      omega
  · have hle : l.length ≤ n := by omega
    rw [mUpdateExnEq l n x e hle]
    simp only [Exc.failure.injEq]
    constructor
    · intro he
      exact ⟨hle, he.symm⟩
    · rintro ⟨-, he⟩
      exact he.symm

/-- Original `Marray_sub_success` (`ml_monadBaseScript.sml:457`): a subscript
    succeeds on an in-range index with the stored element. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_sub_success"
  (total_function_inhabitants := [value])]
theorem arraySub_success {state value exception : Type} [Nonempty value]
    (getArr : state → List value) (e : exception) (n : Nat) (s : state) (v : value)
    (s' : state) :
    (arraySub getArr e n s = (.success v, s')) ↔
      n < (getArr s).length ∧ v = holEl n (getArr s) ∧ s' = s := by
  rw [arraySub]
  by_cases h : n < (getArr s).length
  · rw [msubEq (getArr s) n e h]
    simp [h]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  · have hle : (getArr s).length ≤ n := by omega
    rw [mSubExnEq (getArr s) n e hle]
    simp [h]

/-- Original `Marray_sub_failure` (`ml_monadBaseScript.sml:472`): a subscript
    fails exactly on an out-of-range index, keeping the state and the error. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_sub_failure"]
theorem arraySub_failure {state value exception : Type}
    (getArr : state → List value) (e : exception) (n : Nat) (s : state)
    (e' : exception) (s' : state) :
    (arraySub getArr e n s = (.failure e', s')) ↔
      n ≥ (getArr s).length ∧ e' = e ∧ s' = s := by
  rw [arraySub]
  simp only [Prod.mk.injEq]
  rw [msubFailureIff]
  simp [and_assoc, and_comm, eq_comm]

/-- Original `Marray_sub_eq` (`ml_monadBaseScript.sml:487`): the full result
    shape of a subscript. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_sub_eq"
  (total_function_inhabitants := [value])]
theorem arraySub_eq {state value exception : Type} [Nonempty value]
    (getArr : state → List value) (e : exception) (n : Nat) (s : state)
    (r : Exc value exception) (s' : state) :
    (arraySub getArr e n s = (r, s')) ↔
      (n < (getArr s).length ∧ s' = s ∧ r = .success (holEl n (getArr s))) ∨
        (n ≥ (getArr s).length ∧ s' = s ∧ r = .failure e) := by
  cases r with
  | success v =>
    rw [arraySub_success]
    simp [Exc.success.injEq, and_assoc, and_comm, eq_comm]
  | failure e' =>
    rw [arraySub_failure]
    simp [Exc.failure.injEq, and_assoc, and_comm, eq_comm]

/-- Original `Marray_update_success` (`ml_monadBaseScript.sml:498`): an update
    succeeds on an in-range index and stores the updated array. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_update_success"]
theorem arrayUpdate_success {state value exception : Type}
    (getArr : state → List value) (setArr : List value → state → state)
    (e : exception) (n : Nat) (x : value) (s : state) (s' : state) (v : Unit) :
    (arrayUpdate getArr setArr e n x s = (.success v, s')) ↔
      n < (getArr s).length ∧ v = () ∧ s' = setArr ((getArr s).set n x) s := by
  rw [arrayUpdate]
  by_cases h : n < (getArr s).length
  · rw [mupdateEq (getArr s) n x e h]
    simp [h, eq_comm]
  · have hle : (getArr s).length ≤ n := by omega
    rw [mUpdateExnEq (getArr s) n x e hle]
    simp [h]

/-- Original `Marray_update_failure` (`ml_monadBaseScript.sml:514`): an update
    fails exactly on an out-of-range index, keeping the state and the error. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_update_failure"]
theorem arrayUpdate_failure {state value exception : Type}
    (getArr : state → List value) (setArr : List value → state → state)
    (e : exception) (e' : exception) (n : Nat) (x : value) (s : state) (s' : state) :
    (arrayUpdate getArr setArr e n x s = (.failure e', s')) ↔
      n ≥ (getArr s).length ∧ e' = e ∧ s' = s := by
  rw [arrayUpdate]
  by_cases h : n < (getArr s).length
  · rw [mupdateEq (getArr s) n x e h]
    constructor
    · intro he
      simp at he
    · rintro ⟨hle, -⟩
      exact absurd hle (by omega)
  · have hle : (getArr s).length ≤ n := by omega
    rw [mUpdateExnEq (getArr s) n x e hle]
    simp only [Prod.mk.injEq, Exc.failure.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hle, h1.symm, h2.symm⟩
    · rintro ⟨-, h2, h3⟩
      exact ⟨h2.symm, h3.symm⟩

/-- Original `Marray_update_eq` (`ml_monadBaseScript.sml:530`): the full result
    shape of an update. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_update_eq"]
theorem arrayUpdate_eq {state value exception : Type}
    (getArr : state → List value) (setArr : List value → state → state)
    (e : exception) (n : Nat) (x : value) (s : state) (r : Exc Unit exception)
    (s' : state) :
    (arrayUpdate getArr setArr e n x s = (r, s')) ↔
      (n < (getArr s).length ∧ s' = setArr ((getArr s).set n x) s ∧ r = .success ()) ∨
        (n ≥ (getArr s).length ∧ s' = s ∧ r = .failure e) := by
  cases r with
  | success u =>
    rw [arrayUpdate_success]
    simp [and_comm, eq_comm]
  | failure e' =>
    rw [arrayUpdate_failure]
    simp [and_assoc, and_comm, eq_comm]

/-- Original `array_resize_def`: pad or truncate `a` to length `n` with `x`.
    HOL recurses on `n` while keeping `a` in the empty case, so the Lean
    definition is well-founded on `n`. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "array_resize_def"]
def arrayResize {α : Type} (n : Nat) (x : α) (a : List α) : List α :=
  if n = 0 then []
  else
    match a with
    | [] => x :: arrayResize (n - 1) x a
    | x' :: a' => x' :: arrayResize (n - 1) x a'
termination_by n

/-- Original `array_resize_eq`: resizing is a truncation followed by padding. -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "array_resize_eq"]
theorem arrayResizeEq {α : Type} (a : List α) (n : Nat) (x : α) :
    arrayResize n x a = a.take n ++ List.replicate (n - a.length) x := by
  induction n generalizing a with
  | zero =>
      unfold arrayResize
      simp
  | succ n ih =>
      cases a with
      | nil =>
          unfold arrayResize
          simp [ih, List.replicate_succ]
      | cons y a =>
          unfold arrayResize
          simp [ih, List.take_succ_cons, Nat.succ_sub_succ_eq_sub]

/-- HOL `Marray_resize` (`ml_monadBaseScript.sml:216-220`). -/
@[hol "cakeml/translator/monadic/monad_base/ml_monadBaseScript.sml" "Marray_resize_def"]
def arrayResizeM {α β γ δ : Type} (getArr : α → List δ) (setArr : List δ → α → γ)
    (n : Nat) (x : δ) : α → Exc Unit β × γ :=
  fun s => (.success (), setArr (arrayResize n x (getArr s)) s)

end Flapjack.Translator.Monadic.MonadBase
