module

public import Flapjack.HolRef
public import Flapjack.Misc.OptionLeast.TailRec
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-! Tail-recursion predicates and a total model of the short tail-recursion
specification used by the bignum proof. `TailrecPre` and `shortTailrecPre` are
the tagged ports of HOL's `TAILREC_PRE_def` and `SHORT_TAILREC_PRE_def`.
`shortTailrec` is untagged: HOL's `SHORT_TAILREC` is built on `WHILE`, which is
unspecified on divergent input, and no approved qualifier records that choice;
on terminating inputs the selected total model agrees with HOL's function. -/
namespace Flapjack

/-- Original `TAILREC_PRE_def`: every guarded iterate satisfies the
precondition and some iterate leaves the guard. Binder order is step, guard,
precondition, x, HOL's `bool` predicates are rendered as `α → Bool`, with
`guard (...) = true` for HOL's `guard (...)` and `= false` for its negation.
`FUNPOW step` is Lean's iterate `step^[·]`. Clause by clause: for every k, if
the guard holds at all iterates below k then the precondition holds at the k-th
iterate, and some iterate fails the guard. -/
@[hol "HOL/examples/machine-code/hoare-triple/tailrecScript.sml" "TAILREC_PRE_def"]
def TailrecPre {α : Type} (step : α → α) (guard : α → Bool)
    (precondition : α → Bool) (x : α) : Prop :=
  (∀ k, (∀ m, m < k → guard ((step^[m]) x) = true) →
    precondition ((step^[k]) x) = true) ∧
  ∃ n, guard ((step^[n]) x) = false

/-- The precondition holds at the initial point. Flapjack proof helper derived
from the k = 0 clause, it is not a separate HOL declaration. -/
theorem TailrecPre_pre {α : Type} {step : α → α} {guard : α → Bool}
    {precondition : α → Bool} {x : α}
    (h : TailrecPre step guard precondition x) : precondition x = true := by
  simpa using h.1 0 (by
    intro m hm
    exact absurd hm (Nat.not_lt_zero m))

/-- A guarded tail-recursion precondition is inherited by one step. Flapjack
proof helper, HOL's `TAILREC_PRE_THM` is the whole equation, not this step. -/
theorem TailrecPre_step {α : Type} {step : α → α} {guard : α → Bool}
    {precondition : α → Bool} {x : α}
    (h : TailrecPre step guard precondition x) (hg : guard x = true) :
    TailrecPre step guard precondition (step x) := by
  constructor
  · intro k hk
    have hall : ∀ m, m < k + 1 → guard ((step^[m]) x) = true := by
      intro m hm
      cases m with
      | zero => simpa using hg
      | succ j =>
        have hj : j < k := by omega
        have hstep := hk j hj
        simpa [Function.iterate_succ_apply] using hstep
    have hpre := h.1 (k + 1) hall
    simpa [Function.iterate_succ_apply] using hpre
  · obtain ⟨n, hn⟩ := h.2
    cases n with
    | zero =>
      have hxfalse : guard x = false := by simpa using hn
      rw [hg] at hxfalse
      exact absurd hxfalse (by simp)
    | succ n => exact ⟨n, by simpa [Function.iterate_succ_apply] using hn⟩

/-- Induction on a guarded tail-recursion precondition. Flapjack proof helper
rearranged from HOL's `TAILREC_PRE_INDUCT`: the guard is `Bool`, so the premises
use `guard x = true`/`false`, and the redundant precondition conjunct is
derived from `TailrecPre_pre`, it is not the exact HOL statement. -/
theorem TailrecPre_ind {α : Type} {step : α → α} {guard : α → Bool}
    {precondition : α → Bool} {P : α → Prop}
    (base : ∀ x, TailrecPre step guard precondition x → guard x = false → P x)
    (stepCase : ∀ x, TailrecPre step guard precondition x → guard x = true →
      P (step x) → P x) :
    ∀ x, TailrecPre step guard precondition x → P x := by
  intro x hx
  obtain ⟨n, hn⟩ := hx.2
  have aux : ∀ n x, TailrecPre step guard precondition x →
      guard ((step^[n]) x) = false → P x := by
    intro n
    induction n with
    | zero =>
      intro y hy hgy
      have hfalse : guard y = false := by simpa using hgy
      exact base y hy hfalse
    | succ n ih =>
      intro y hy hgy
      by_cases hfalse : guard y = false
      · exact base y hy hfalse
      · have htrue : guard y = true := by
          cases h : guard y with
          | false => exact absurd h hfalse
          | true => rfl
        have hstep := TailrecPre_step hy htrue
        have hg' : guard ((step^[n]) (step y)) = false := by
          simpa [Function.iterate_succ_apply] using hgy
        exact stepCase y hy htrue (ih (step y) hstep hg')
  exact aux n x hx hn

/-- The one-step state function for HOL's short tail-recursion
(`OUTL ∘ FST ∘ f`). HOL's `OUTL` of an `INR` is unspecified, while this
returns `x` there. That never matters: `TailrecPre` stops at the first false
guard, and `shortGuard` is false on an `INR`, so the step value at an `INR` is
never inspected. -/
def shortStep {α β : Type} (f : α → (α ⊕ β) × Bool) (x : α) : α :=
  match (f x).1 with
  | .inl y => y
  | .inr _ => x

/-- The guard for HOL's short tail-recursion (`ISL ∘ FST ∘ f`): continue on a
left injection. -/
def shortGuard {α β : Type} (f : α → (α ⊕ β) × Bool) (x : α) : Bool :=
  match (f x).1 with
  | .inl _ => true
  | .inr _ => false

/-- The side condition for HOL's short tail-recursion (`SND ∘ f`). -/
def shortPrecondition {α β : Type} (f : α → (α ⊕ β) × Bool) (x : α) : Bool :=
  (f x).2

/-- Original `SHORT_TAILREC_PRE_def`, compared clause by clause. HOL defines
`SHORT_TAILREC_PRE f` as `TAILREC_PRE (OUTL ∘ FST ∘ f) (ISL ∘ FST ∘ f)
(SND ∘ f)`, its three components are `shortStep`, `shortGuard` and
`shortPrecondition`. The HOL `bool`-valued predicate is rendered as the `Bool`
indicator of the proposition `TailrecPre (shortStep f) (shortGuard f)
(shortPrecondition f)`, `shortTailrecPre_eq_true_iff` states the truth
correspondence. HOL's `OUTL` of an `INR` is unspecified, and `shortStep`
returns `x` there. That never matters, because `TAILREC_PRE` stops at the first
false guard (`shortGuard` is false on an `INR`). -/
@[hol "HOL/examples/machine-code/hoare-triple/tailrecScript.sml"
  "SHORT_TAILREC_PRE_def"]
noncomputable def shortTailrecPre {α β : Type} (f : α → (α ⊕ β) × Bool)
    (x : α) : Bool := by
  classical
  exact if TailrecPre (shortStep f) (shortGuard f) (shortPrecondition f) x
    then true else false

/-- The Boolean short-tail-recursion precondition holds exactly for the
propositional tail-recursion predicate. Flapjack helper connecting the `Bool`
indicator with the formula, HOL states the function equality instead. -/
theorem shortTailrecPre_eq_true_iff {α β : Type} (f : α → (α ⊕ β) × Bool)
    (x : α) :
    shortTailrecPre f x = true ↔
      TailrecPre (shortStep f) (shortGuard f) (shortPrecondition f) x := by
  classical
  unfold shortTailrecPre
  by_cases h : TailrecPre (shortStep f) (shortGuard f) (shortPrecondition f) x
  · simp [h]
  · simp [h]

/-- A total selected solution of HOL's short tail-recursion equation. This
declaration is untagged: HOL's `SHORT_TAILREC` is built on `WHILE`, which is
unspecified on divergent input, and no approved qualifier records that choice.
On terminating inputs it agrees with HOL's `SHORT_TAILREC`, on divergent inputs
it selects a fixed result, like the unspecified `WHILE` choice in HOL. -/
noncomputable def shortTailrec {α β : Type} [Nonempty β]
    (f : α → (α ⊕ β) × Bool) (x : α) : β :=
  Flapjack.HOL.tailRecModel (fun y => (f y).1) x

/-- One left step of the total short-tail-recursion model. -/
theorem shortTailrec_eq_left {α β : Type} [Nonempty β]
    (f : α → (α ⊕ β) × Bool) (x y : α) (h : (f x).1 = .inl y) :
    shortTailrec f x = shortTailrec f y := by
  unfold shortTailrec
  rw [Flapjack.HOL.tailRecModelEq]
  simp [Flapjack.HOL.tailCall, h]

/-- Right result of the total short-tail-recursion model. -/
theorem shortTailrec_eq_right {α β : Type} [Nonempty β]
    (f : α → (α ⊕ β) × Bool) (x : α) (b : β) (h : (f x).1 = .inr b) :
    shortTailrec f x = b := by
  unfold shortTailrec
  rw [Flapjack.HOL.tailRecModelEq]
  simp [Flapjack.HOL.tailCall, h]

/-- The short-tail-recursion side condition holds at the current point. -/
theorem shortTailrecPre_precondition {α β : Type} {f : α → (α ⊕ β) × Bool}
    {x : α} (h : shortTailrecPre f x = true) : (f x).2 = true := by
  have hp := (shortTailrecPre_eq_true_iff f x).mp h
  simpa [shortPrecondition] using TailrecPre_pre hp

/-- A left short-tail-recursion step preserves the precondition. -/
theorem shortTailrecPre_step {α β : Type} {f : α → (α ⊕ β) × Bool}
    {x y : α} (h : shortTailrecPre f x = true) (hleft : (f x).1 = .inl y) :
    shortTailrecPre f y = true := by
  have hp := (shortTailrecPre_eq_true_iff f x).mp h
  have hguard : shortGuard f x = true := by simp [shortGuard, hleft]
  have hstep := TailrecPre_step hp hguard
  have hstep' : shortStep f x = y := by simp [shortStep, hleft]
  have hy : TailrecPre (shortStep f) (shortGuard f) (shortPrecondition f) y := by
    simpa [hstep'] using hstep
  exact (shortTailrecPre_eq_true_iff f y).mpr hy

end Flapjack
