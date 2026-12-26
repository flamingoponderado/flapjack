module

public import Flapjack.HolRef
public import Flapjack.Misc.DivItree
public import Flapjack.Misc.Option
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

@[expose] public section

/-!
# HOL `itreeTau$itree` as a path-function carrier

HOL defines `itree` (`HOL/src/coalgebras/itreeTauScript.sml:35-72`) by
`new_type_definition` over

```
itree_rep = ('a option) list -> ('e,'r) itree_el
```

restricted to the reps satisfying `itree_rep_ok`: every path that is not
`path_ok` (a path may not continue past a `Return`, `Silence` consumes no
input, and `Event` consumes one input) must map to `Silence`.  `HolItree` is
that same subtype: a `rep` function together with the invariant.  The
constructors `Ret`/`Tau`/`Vis` are HOL's `Ret_rep`/`Tau_rep`/`Vis_rep`
definitions, and equality of `HolItree` values is equality of reps (the `ok`
field is a `Prop`, so proof irrelevance applies), exactly as HOL's
`itree_rep_11`.  Like `HolLList`, this is the reviewed path-function rendering
of a HOL `new_type_definition`; it is Flapjack infrastructure, and the tagged
declarations are the HOL laws.
-/

namespace Flapjack

/-- HOL `itree_el` (`itreeTauScript.sml:30-32`): a visible event, a return, or
    a silent step. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_el" 32]
inductive HolItreeEl (ε ρ : Type) where
  | event (e : ε)
  | ret (r : ρ)
  | silence
  deriving DecidableEq, Repr

/-- HOL `path_ok` (`itreeTauScript.sml:38-46`): a path may not continue past a
    `Return`, `Silence` consumes no input, and `Event` consumes one input. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "path_ok_def" 38]
def holPathOk {α ε ρ : Type} (path : List (Option α))
    (f : List (Option α) → HolItreeEl ε ρ) : Prop :=
  ∀ xs y ys, path = xs ++ y :: ys →
    match f xs with
    | .ret _ => False
    | .silence => y = none
    | .event _ => y.isSome

/-- HOL `itree_rep_ok` (`itreeTauScript.sml:48-52`): every bad path leads to
    the `Silence` element. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_def" 48]
def HolItreeRepOk {α ε ρ : Type} (f : List (Option α) → HolItreeEl ε ρ) : Prop :=
  ∀ path, ¬ holPathOk path f → f path = .silence

/-- HOL `itree` (`itreeTauScript.sml:65-72`, `new_type_definition`): a path
    function together with `itree_rep_ok`. -/
structure HolItree (α ε ρ : Type) where
  rep : List (Option α) → HolItreeEl ε ρ
  ok : HolItreeRepOk rep

/-- Structure equality from rep equality (HOL `itree_rep_11`, right-to-left):
    the invariant is a `Prop`, so proof irrelevance applies. -/
theorem ext_rep {α ε ρ : Type} {t u : HolItree α ε ρ} (h : t.rep = u.rep) : t = u := by
  cases t with
  | mk rep ok =>
    cases u with
    | mk rep' ok' =>
      exact (HolItree.mk.injEq rep ok rep' ok').mpr (by simpa using h)

/-- HOL's generated `itree_abs` (`itreeTauScript.sml:62-65`,
    `define_new_type_bijections`): makes an itree from a rep. HOL's
    abstraction is total; on reps violating `itree_rep_ok` the Lean helper
    returns the all-silent tree. -/
noncomputable def holItreeAbs {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) : HolItree α ε ρ := by
  classical
  exact if h : HolItreeRepOk f then ⟨f, h⟩
    else
      ⟨fun _ => .silence, by
        intro path hbad
        rfl⟩

private theorem holItreeAbs_rep_of_ok {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) (h : HolItreeRepOk f) :
    (holItreeAbs f).rep = f := by
  unfold holItreeAbs
  rw [dite_eq_left h]

/-- HOL `type_inhabited` (`itreeTauScript.sml:54`, `[local]`), the witness
    used by HOL's `new_type_definition` for `itree`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "type_inhabited" 54]
theorem holItree_type_inhabited {α ε ρ : Type} :
    ∃ f : List (Option α) → HolItreeEl ε ρ, HolItreeRepOk f := by
  refine ⟨fun _ => .silence, ?_⟩
  intro path hpath
  rfl

/-- HOL `itree_rep_ok_itree_rep` (`itreeTauScript.sml:74`, `[local]`): the
    invariant holds for the representative of every tree. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_itree_rep" 74]
theorem holItree_rep_ok_itree_rep {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolItreeRepOk t.rep :=
  t.ok

/-- HOL `itree_abs_11` (`itreeTauScript.sml:80`, `[local]`): abstraction is
    injective on representatives satisfying the invariant. Proof length: HOL 1
    line; Lean 8 proof lines plus the 2-line private `holItreeAbs_rep_of_ok`
    helper (10 lines total, about 10x), because the generated abstraction is
    modelled explicitly (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_abs_11" 80]
theorem holItree_abs_11 {α ε ρ : Type}
    (r1 r2 : List (Option α) → HolItreeEl ε ρ)
    (h : HolItreeRepOk r1 ∧ HolItreeRepOk r2) :
    holItreeAbs r1 = holItreeAbs r2 ↔ r1 = r2 := by
  rcases h with ⟨h1, h2⟩
  constructor
  · intro hEq
    have hrep := congrArg HolItree.rep hEq
    rw [holItreeAbs_rep_of_ok r1 h1, holItreeAbs_rep_of_ok r2 h2] at hrep
    exact hrep
  · rintro rfl
    rfl

/-- HOL `itree_rep_11` (`itreeTauScript.sml:87`, `[local]`): representative
    equality is tree equality. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_11" 87]
theorem holItree_rep_11 {α ε ρ : Type} (t1 t2 : HolItree α ε ρ) :
    (t1.rep = t2.rep) ↔ (t1 = t2) := by
  constructor
  · exact ext_rep
  · rintro rfl
    rfl

/-- HOL `Ret_rep_def` (`itreeTauScript.sml:96-99`). HOL's `Ret_rep` constant
    leaves the path element type unconstrained, so its path type is a general
    list; uses through `itree_rep` instantiate that element type to `Option α`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Ret_rep_def" 96]
def holRetRep {α ε ρ : Type} (x : ρ) : List α → HolItreeEl ε ρ
  | [] => .ret x
  | _ :: _ => .silence

/-- HOL `Tau_rep_def` (`itreeTauScript.sml:101-105`). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Tau_rep_def" 101]
def holTauRep {α ε ρ : Type} (f : List (Option α) → HolItreeEl ε ρ) :
    List (Option α) → HolItreeEl ε ρ
  | [] => .silence
  | none :: rest => f rest
  | some _ :: _ => .silence

/-- HOL `Vis_rep_def` (`itreeTauScript.sml:107-113`). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Vis_rep_def" 108]
def holVisRep {α ε ρ : Type} (e : ε) (g : α → List (Option α) → HolItreeEl ε ρ) :
    List (Option α) → HolItreeEl ε ρ
  | [] => .event e
  | none :: _ => .silence
  | some a :: rest => g a rest

/-- HOL `itree_rep_ok_Ret` (`itreeTauScript.sml:128`, `[local]`).
    Proof length: HOL 2 lines; Lean 11 body lines (about 5.5x), because the
    nil-path contradiction is unfolded explicitly (disclosed here and in the
    manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Ret" 128]
theorem holRetRep_ok {α ε ρ : Type} (x : ρ) :
    HolItreeRepOk (holRetRep (α := Option α) (ε := ε) x) := by
  intro path h
  cases path with
  | nil =>
    exact absurd (by
      intro xs y ys heq
      exact absurd heq (by simp)) h
  | cons y rest =>
    cases y with
    | none => rfl
    | some _ => rfl

/-- HOL `itree_rep_ok_Tau` (`itreeTauScript.sml:135`, `[local]`): prepending
    a silent step preserves the representative invariant. Proof length: HOL 11
    lines; Lean 22 body lines (2x) (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Tau" 135]
theorem holTauRep_ok {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ)
    (hf : HolItreeRepOk f) : HolItreeRepOk (holTauRep f) := by
  intro path h
  cases path with
  | nil => rfl
  | cons y rest =>
    cases y with
    | none =>
      apply hf rest
      intro hok
      apply h
      intro xs y' ys heq
      cases xs with
      | nil =>
        simp only [List.nil_append] at heq
        injection heq with hy _
        subst hy
        rfl
      | cons z xs' =>
        simp only [List.cons_append] at heq
        injection heq with hz hrest
        subst hz
        exact hok xs' y' ys hrest
    | some a => rfl

/-- HOL `itree_rep_ok_Vis` (`itreeTauScript.sml:151`, `[local]`): an event
    step whose continuations satisfy the invariant does too. HOL's outer binder
    `a` is vacuous (shadowed by the inner `∀a` and absent from the conclusion);
    it is omitted here after source review, with the remaining binder order
    `g`, then the free variable `e`, matching the capture. Proof length: HOL 11
    lines; Lean 26 body lines (about 2.4x), because the continuation case is
    expanded explicitly (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_rep_ok_Vis" 151]
theorem holVisRep_ok {α ε ρ : Type}
    (g : α → List (Option α) → HolItreeEl ε ρ) (e : ε)
    (hg : ∀ a, HolItreeRepOk (g a)) : HolItreeRepOk (holVisRep e g) := by
  intro path h
  cases path with
  | nil =>
    exact absurd (by
      intro xs y ys heq
      exact absurd heq (by simp)) h
  | cons y rest =>
    cases y with
    | none => rfl
    | some a =>
      apply hg a rest
      intro hok
      apply h
      intro xs y' ys heq
      cases xs with
      | nil =>
        simp only [List.nil_append] at heq
        injection heq with hy _
        subst hy
        simp only [holVisRep]
        rfl
      | cons z xs' =>
        simp only [List.cons_append] at heq
        injection heq with hz hrest
        subst hz
        exact hok xs' y' ys hrest

/-- HOL `Ret_rep_11` (`itreeTauScript.sml:170`, `[local]`): `Ret_rep` is
    injective in its return value. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Ret_rep_11" 170]
theorem holRetRep_11 {α ε ρ : Type} (x y : ρ) :
    holRetRep (α := α) (ε := ε) x = holRetRep (α := α) (ε := ε) y ↔
      x = y := by
  constructor
  · intro h
    have hnil := congrArg (fun f : List α → HolItreeEl ε ρ => f []) h
    simpa [holRetRep] using hnil
  · rintro rfl
    rfl

/-- HOL `Tau_rep_11` (`itreeTauScript.sml:185`, `[local]`): `Tau_rep` is
    injective. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Tau_rep_11" 185]
theorem holTauRep_11 {α ε ρ : Type}
    (x y : List (Option α) → HolItreeEl ε ρ) :
    holTauRep x = holTauRep y ↔ x = y := by
  constructor
  · intro h
    funext path
    have hpath := congrArg
      (fun f : List (Option α) → HolItreeEl ε ρ => f (none :: path)) h
    simpa [holTauRep] using hpath
  · rintro rfl
    rfl

/-- HOL `Vis_rep_11` (`itreeTauScript.sml:206`, `[local]`): `Vis_rep` is
    injective in both its event and continuation. Proof length: HOL 6 lines;
    Lean 12 body lines (2x) (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Vis_rep_11" 206]
theorem holVisRep_11 {α ε ρ : Type} (x y : ε)
    (g g' : α → List (Option α) → HolItreeEl ε ρ) :
    holVisRep x g = holVisRep y g' ↔ x = y ∧ g = g' := by
  constructor
  · intro h
    have hevent := congrArg
      (fun f : List (Option α) → HolItreeEl ε ρ => f []) h
    simp [holVisRep, HolItreeEl.event.injEq] at hevent
    refine ⟨hevent, ?_⟩
    funext a path
    have hpath := congrArg
      (fun f : List (Option α) → HolItreeEl ε ρ => f (some a :: path)) h
    simpa [holVisRep] using hpath
  · rintro ⟨rfl, rfl⟩
    rfl

/-- HOL `Ret_def` (`itreeTauScript.sml:116-118`): `Ret x` is `itree_abs` of
    `Ret_rep x`; with the structure carrier that is the subtype element. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Ret_def" 116]
def ret {α ε ρ : Type} (x : ρ) : HolItree α ε ρ :=
  ⟨holRetRep x, holRetRep_ok x⟩

/-- HOL `Tau_def` (`itreeTauScript.sml:120-122`): `itree_abs` of
    `Tau_rep` applied to the representative. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Tau_def" 120]
def tau {α ε ρ : Type} (t : HolItree α ε ρ) : HolItree α ε ρ :=
  ⟨holTauRep t.rep, holTauRep_ok t.rep t.ok⟩

/-- HOL `Vis_def` (`itreeTauScript.sml:124-126`): `itree_abs` of
    `Vis_rep` composed with the representative of each continuation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Vis_def" 124]
def vis {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) : HolItree α ε ρ :=
  ⟨holVisRep e (fun a => (g a).rep),
    holVisRep_ok (fun a => (g a).rep) e (fun a => (g a).ok)⟩

@[simp] theorem holRetRep_nil {α ε ρ : Type} (x : ρ) :
    holRetRep (α := Option α) (ε := ε) x [] = .ret x := rfl

@[simp] theorem holRetRep_cons {α ε ρ : Type} (x : ρ) (y : Option α)
    (rest : List (Option α)) :
    holRetRep (α := Option α) (ε := ε) x (y :: rest) = .silence := rfl

@[simp] theorem holTauRep_nil {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) : holTauRep f [] = .silence := rfl

@[simp] theorem holTauRep_none {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) (rest : List (Option α)) :
    holTauRep f (none :: rest) = f rest := rfl

@[simp] theorem holTauRep_some {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) (a : α) (rest : List (Option α)) :
    holTauRep f (some a :: rest) = .silence := rfl

@[simp] theorem holVisRep_nil {α ε ρ : Type} (e : ε)
    (g : α → List (Option α) → HolItreeEl ε ρ) : holVisRep e g [] = .event e := rfl

@[simp] theorem holVisRep_none {α ε ρ : Type} (e : ε)
    (g : α → List (Option α) → HolItreeEl ε ρ) (rest : List (Option α)) :
    holVisRep e g (none :: rest) = .silence := rfl

@[simp] theorem holVisRep_some {α ε ρ : Type} (e : ε)
    (g : α → List (Option α) → HolItreeEl ε ρ) (a : α) (rest : List (Option α)) :
    holVisRep e g (some a :: rest) = g a rest := rfl

@[simp] theorem ret_rep {α ε ρ : Type} (x : ρ) (path : List (Option α)) :
    (ret x : HolItree α ε ρ).rep path = holRetRep x path := rfl

@[simp] theorem tau_rep {α ε ρ : Type} (t : HolItree α ε ρ) (path : List (Option α)) :
    (tau t).rep path = holTauRep t.rep path := rfl

@[simp] theorem vis_rep {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ)
    (path : List (Option α)) :
    (vis e g).rep path = holVisRep e (fun a => (g a).rep) path := rfl

@[simp] theorem ret_rep_nil {α ε ρ : Type} (x : ρ) :
    (ret x : HolItree α ε ρ).rep [] = .ret x := rfl

@[simp] theorem ret_rep_cons {α ε ρ : Type} (x : ρ) (y : Option α)
    (rest : List (Option α)) :
    (ret x : HolItree α ε ρ).rep (y :: rest) = .silence := rfl

@[simp] theorem tau_rep_nil {α ε ρ : Type} (t : HolItree α ε ρ) :
    (tau t).rep [] = .silence := rfl

@[simp] theorem tau_rep_none {α ε ρ : Type} (t : HolItree α ε ρ)
    (rest : List (Option α)) :
    (tau t).rep (none :: rest) = t.rep rest := rfl

@[simp] theorem tau_rep_some {α ε ρ : Type} (t : HolItree α ε ρ) (a : α)
    (rest : List (Option α)) :
    (tau t).rep (some a :: rest) = .silence := rfl

@[simp] theorem vis_rep_nil {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) :
    (vis e g).rep [] = .event e := rfl

@[simp] theorem vis_rep_none {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ)
    (rest : List (Option α)) :
    (vis e g).rep (none :: rest) = .silence := rfl

@[simp] theorem vis_rep_some {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ)
    (a : α) (rest : List (Option α)) :
    (vis e g).rep (some a :: rest) = (g a).rep rest := rfl

/-- The silent continuation of a `Silence` root keeps the invariant (HOL's
    `itree_rep_ok_Tau` step). -/
theorem tauTail_ok {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolItreeRepOk (fun p => t.rep (none :: p)) := by
  intro path h
  apply t.ok
  intro hok
  apply h
  intro xs y ys heq
  exact hok (none :: xs) y ys (by
    rw [List.cons_append]
    exact congrArg (List.cons none) heq)

/-- The input continuation of an `Event` root keeps the invariant (HOL's
    `itree_rep_ok_Vis` step). -/
theorem visTail_ok {α ε ρ : Type} (t : HolItree α ε ρ) (a : α) :
    HolItreeRepOk (fun p => t.rep (some a :: p)) := by
  intro path h
  apply t.ok
  intro hok
  apply h
  intro xs y ys heq
  exact hok (some a :: xs) y ys (by
    rw [List.cons_append]
    exact congrArg (List.cons (some a)) heq)

/-- Original `itree_11`: the constructors are injective; `Ret`/`Tau` are
    injective on their argument and `Vis` is injective in the event and in the
    continuation.  The carrier is HOL's `itree_rep`/`itree_rep_ok` subtype
    (`HolItree`), so equality is rep equality as in HOL `itree_rep_11`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_11"]
theorem itree_11 {α ε ρ : Type} :
    (∀ x y : ρ, (ret x : HolItree α ε ρ) = ret y ↔ x = y) ∧
    (∀ x y : HolItree α ε ρ, tau x = tau y ↔ x = y) ∧
    (∀ (e : ε) (g : α → HolItree α ε ρ) (e' : ε) (g' : α → HolItree α ε ρ),
      vis e g = vis e' g' ↔ e = e' ∧ g = g') := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have := congrArg (fun t : HolItree α ε ρ => t.rep []) h
      simp only [ret_rep_nil, HolItreeEl.ret.injEq] at this
      exact this
    · rintro rfl
      rfl
  · intro x y
    constructor
    · intro h
      apply ext_rep
      funext path
      have := congrArg (fun t : HolItree α ε ρ => t.rep (none :: path)) h
      simpa only [tau_rep_none] using this
    · rintro rfl
      rfl
  · intro e g e' g'
    constructor
    · intro h
      have hevent := congrArg (fun t : HolItree α ε ρ => t.rep []) h
      simp only [vis_rep_nil, HolItreeEl.event.injEq] at hevent
      refine ⟨hevent, ?_⟩
      funext a
      apply ext_rep
      funext path
      have := congrArg (fun t : HolItree α ε ρ => t.rep (some a :: path)) h
      simpa only [vis_rep_some] using this
    · rintro ⟨rfl, rfl⟩
      rfl

/-- Original `Ret_11`: `Ret` is injective.  The first conjunct of `itree_11`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Ret_11" 178]
theorem ret_inj {α ε ρ : Type} (x y : ρ) :
    (ret x : HolItree α ε ρ) = ret y ↔ x = y :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).1 x y

/-- Original `Tau_11`: `Tau` is injective.  The second conjunct of `itree_11`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Tau_11" 195]
theorem tau_inj {α ε ρ : Type} (x y : HolItree α ε ρ) :
    tau x = tau y ↔ x = y :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).2.1 x y

/-- Original `Vis_11`: `Vis` is injective in the event and in the continuation.
    The third conjunct of `itree_11`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Vis_11" 217]
theorem vis_inj {α ε ρ : Type} (x : ε) (f : α → HolItree α ε ρ)
    (y : ε) (g : α → HolItree α ε ρ) :
    (vis x f : HolItree α ε ρ) = vis y g ↔ x = y ∧ f = g :=
  (itree_11 (α := α) (ε := ε) (ρ := ρ)).2.2 x f y g

/-- Original `itree_distinct`: the three constructors are distinct. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_distinct"]
theorem itree_distinct {α ε ρ : Type} :
    (∀ x t, (ret x : HolItree α ε ρ) ≠ tau t) ∧
    (∀ x e g, (ret x : HolItree α ε ρ) ≠ vis e g) ∧
    (∀ t e g, tau t ≠ (vis e g : HolItree α ε ρ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x t h
    have := congrArg (fun u : HolItree α ε ρ => u.rep []) h
    simp at this
  · intro x e g h
    have := congrArg (fun u : HolItree α ε ρ => u.rep []) h
    simp at this
  · intro t e g h
    have := congrArg (fun u : HolItree α ε ρ => u.rep []) h
    simp at this

/-- HOL `itree_distinct_lemma` (`itreeTauScript.sml:234`, `[local]`): the
    three constructors form a distinct list. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_distinct_lemma" 234]
theorem holItree_distinct_lemma {α ε ρ : Type} (x : ρ)
    (t : HolItree α ε ρ) (e : ε) (g : α → HolItree α ε ρ) :
    List.Nodup [ret x, tau t, vis e g] := by
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h1 | h2
    · exact itree_distinct.1 x t h1
    · exact itree_distinct.2.1 x e g h2
  rw [List.nodup_cons]
  refine ⟨?_, by simp⟩
  intro hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  exact itree_distinct.2.2 t e g hmem

/-- Original `itree_cases`: every itree is a `Ret`, a `Tau` or a `Vis`.  The
    continuations are rebuilt from the rep at `none :: path` / `some a :: path`,
    as in HOL's `rep_exists`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_cases"]
theorem itree_cases {α ε ρ : Type} (t : HolItree α ε ρ) :
    (∃ x, t = ret x) ∨ (∃ u, t = tau u) ∨ ∃ a g, t = vis a g := by
  cases hrep : t.rep [] with
  | ret x =>
    left
    refine ⟨x, ext_rep ?_⟩
    funext path
    cases path with
    | nil => exact hrep
    | cons y rest =>
      have hbad : ¬ holPathOk (y :: rest) t.rep := by
        intro hok
        simpa only [hrep] using (hok [] y rest rfl)
      exact t.ok (y :: rest) hbad
  | silence =>
    right
    left
    refine ⟨⟨fun p => t.rep (none :: p), tauTail_ok t⟩, ext_rep ?_⟩
    funext path
    cases path with
    | nil => exact hrep
    | cons y rest =>
      cases y with
      | none => rfl
      | some a =>
        have hbad : ¬ holPathOk (some a :: rest) t.rep := by
          intro hok
          have h := hok [] (some a) rest rfl
          simp only [hrep] at h
          exact absurd h (by simp)
        exact t.ok (some a :: rest) hbad
  | event a =>
    right
    right
    refine ⟨a, fun b => ⟨fun p => t.rep (some b :: p), visTail_ok t b⟩, ext_rep ?_⟩
    funext path
    cases path with
    | nil => exact hrep
    | cons y rest =>
      cases y with
      | none =>
        have hbad : ¬ holPathOk (none :: rest) t.rep := by
          intro hok
          have h := hok [] none rest rfl
          simp only [hrep] at h
          exact absurd h (by simp)
        exact t.ok (none :: rest) hbad
      | some b => rfl

/-- HOL `rep_exists` (`itreeTauScript.sml:258`, `[local]`): a valid
    representative is a `Ret_rep`, a `Tau_rep` of a valid representative, or
    a `Vis_rep` with valid continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "rep_exists" 258]
theorem holItree_rep_exists {α ε ρ : Type}
    (f : List (Option α) → HolItreeEl ε ρ) (hf : HolItreeRepOk f) :
    (∃ x : ρ, f = holRetRep (α := Option α) (ε := ε) x) ∨
    (∃ u : List (Option α) → HolItreeEl ε ρ,
      f = holTauRep u ∧ HolItreeRepOk u) ∨
    ∃ (a : ε) (g : α → List (Option α) → HolItreeEl ε ρ),
      f = holVisRep a g ∧ ∀ v : α, HolItreeRepOk (g v) := by
  let tree : HolItree α ε ρ := ⟨f, hf⟩
  rcases itree_cases tree with ⟨x, hx⟩ | ⟨u, hu⟩ | ⟨a, g, ha⟩
  · left
    refine ⟨x, ?_⟩
    have hrep := congrArg HolItree.rep hx
    simpa [tree, ret] using hrep
  · right
    left
    refine ⟨u.rep, ?_, u.ok⟩
    have hrep := congrArg HolItree.rep hu
    simpa [tree, tau] using hrep
  · right
    right
    refine ⟨a, fun v => (g v).rep, ?_, fun v => (g v).ok⟩
    have hrep := congrArg HolItree.rep ha
    simpa [tree, vis] using hrep

/-- Original `itree_bisimulation`: equality is the greatest bisimulation.  A
    relation satisfying the three clauses is contained in equality, and
    equality itself satisfies them.  The proof compares reps at every path by
    strong induction on the path length, following HOL's `Induct_on path`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bisimulation"]
theorem itree_bisimulation {α ε ρ : Type} (t1 t2 : HolItree α ε ρ) :
    t1 = t2 ↔ ∃ R : HolItree α ε ρ → HolItree α ε ρ → Prop,
      R t1 t2 ∧
      (∀ x t, R (ret x) t → t = ret x) ∧
      (∀ u t, R (tau u) t → ∃ v, t = tau v ∧ R u v) ∧
      (∀ a f t, R (vis a f) t → ∃ g, t = vis a g ∧ ∀ s, R (f s) (g s)) := by
  constructor
  · intro h
    subst h
    refine ⟨fun x y => x = y, rfl, ?_, ?_, ?_⟩
    · intro x t hxt
      exact hxt.symm
    · intro u t hut
      exact ⟨u, hut.symm, rfl⟩
    · intro a f t hat
      exact ⟨f, hat.symm, fun s => rfl⟩
  · rintro ⟨R, hR, h1, h2, h3⟩
    have key : ∀ (n : Nat) (u v : HolItree α ε ρ) (path : List (Option α)),
        path.length = n → R u v → u.rep path = v.rep path := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u v path hlen hRuv
        rcases itree_cases u with ⟨x, rfl⟩ | ⟨u', rfl⟩ | ⟨a, f, rfl⟩
        · have hv := h1 x v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest =>
            cases y with
            | none => rfl
            | some _ => rfl
        · obtain ⟨v', hv, hrel⟩ := h2 u' v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest =>
            cases y with
            | none =>
              have hlt : rest.length < n := by
                rw [← hlen]
                simp
              show u'.rep rest = v'.rep rest
              exact ih rest.length hlt u' v' rest rfl hrel
            | some b => rfl
        · obtain ⟨g, hv, hrel⟩ := h3 a f v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest =>
            cases y with
            | none => rfl
            | some b =>
              have hlt : rest.length < n := by
                rw [← hlen]
                simp
              show (f b).rep rest = (g b).rep rest
              exact ih rest.length hlt (f b) (g b) rest rfl (hrel b)
    apply ext_rep
    funext path
    exact key path.length t1 t2 path rfl hR

/-! ## Corecursion: `itree_unfold` -/

/-- HOL `itree_next` (`itreeTauScript.sml:375-381`): the one-step
    observation of a corecursive itree. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_next" 380]
inductive HolItreeNext (α ε ρ seed : Type) where
  | ret (r : ρ)
  | tau (s : seed)
  | vis (e : ε) (g : α → seed)

/-- HOL `itree_unfold_path_def` (`itreeTauScript.sml:385-399`): the rep of the
    corecursion at a path. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold_path_def" 385]
def holUnfoldPath {α ε ρ seed : Type} (f : seed → HolItreeNext α ε ρ seed) :
    seed → List (Option α) → HolItreeEl ε ρ
  | seed, [] =>
    match f seed with
    | .ret r => .ret r
    | .tau _ => .silence
    | .vis e _ => .event e
  | seed, none :: rest =>
    match f seed with
    | .ret _ => .silence
    | .tau s => holUnfoldPath f s rest
    | .vis _ _ => .silence
  | seed, some n :: rest =>
    match f seed with
    | .ret _ => .silence
    | .tau _ => .silence
    | .vis _ g => holUnfoldPath f (g n) rest

/-- Flapjack infrastructure for the rep invariant of `holUnfoldPath`; the
    tagged HOL `itree_rep_abs_itree_unfold_path` theorem below states the
    original representative equation. -/
theorem holUnfoldPath_ok {α ε ρ seed : Type} (f : seed → HolItreeNext α ε ρ seed)
    (seed : seed) : HolItreeRepOk (holUnfoldPath f seed) := by
  intro path h
  induction path generalizing seed with
  | nil =>
    exact absurd (by
      intro xs y ys heq
      exact absurd heq (by simp)) h
  | cons y rest ih =>
    cases y with
    | none =>
      cases hf : f seed with
      | ret r => simp only [holUnfoldPath, hf]
      | tau s =>
        simp only [holUnfoldPath, hf]
        apply ih s
        intro hok
        apply h
        intro xs y' ys heq
        cases xs with
        | nil =>
          simp only [List.nil_append] at heq
          injection heq with hy _
          subst hy
          simp only [holUnfoldPath, hf]
        | cons z xs' =>
          simp only [List.cons_append] at heq
          injection heq with hz hrest
          subst hz
          simp only [holUnfoldPath, hf]
          exact hok xs' y' ys hrest
      | vis e g => simp only [holUnfoldPath, hf]
    | some n =>
      cases hf : f seed with
      | ret r => simp only [holUnfoldPath, hf]
      | tau s => simp only [holUnfoldPath, hf]
      | vis e g =>
        simp only [holUnfoldPath, hf]
        apply ih (g n)
        intro hok
        apply h
        intro xs y' ys heq
        cases xs with
        | nil =>
          simp only [List.nil_append] at heq
          injection heq with hy _
          subst hy
          simp [holUnfoldPath, hf]
        | cons z xs' =>
          simp only [List.cons_append] at heq
          injection heq with hz hrest
          subst hz
          simp only [holUnfoldPath, hf]
          exact hok xs' y' ys hrest

/-- HOL `itree_rep_abs_itree_unfold_path` (`itreeTauScript.sml:407`, `[local]`):
    the corecursion representative agrees with `itree_unfold_path`. Proof
    length: HOL 17 lines; Lean 2 proof lines plus the 52-line untagged
    `holUnfoldPath_ok` helper (about 3.2x total), because the invariant is
    proved separately on every path (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "itree_rep_abs_itree_unfold_path" 407]
theorem holItree_rep_abs_itree_unfold_path {α ε ρ seed : Type}
    (f : seed → HolItreeNext α ε ρ seed) (s : seed) :
    (holItreeAbs (holUnfoldPath f s)).rep = holUnfoldPath f s := by
  unfold holItreeAbs
  rw [dite_eq_left (holUnfoldPath_ok f s)]

/-- HOL `itree_unfold` (`itreeTauScript.sml:403-405`): the corecursive itree
    built from a one-step function. -/
def holUnfold {α ε ρ seed : Type} (f : seed → HolItreeNext α ε ρ seed)
    (seed : seed) : HolItree α ε ρ :=
  ⟨holUnfoldPath f seed, holUnfoldPath_ok f seed⟩

/-- Original `itree_unfold`: the corecursion's one-step equation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold" 429]
theorem holUnfold_eq {α ε ρ seed : Type} (f : seed → HolItreeNext α ε ρ seed)
    (seed : seed) :
    holUnfold f seed =
      match f seed with
      | .ret r => ret r
      | .tau s => tau (holUnfold f s)
      | .vis e g => vis e (fun a => holUnfold f (g a)) := by
  cases hf : f seed with
  | ret r =>
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holUnfold, holUnfoldPath, hf]
    | cons y rest =>
      cases y with
      | none => simp [holUnfold, holUnfoldPath, hf]
      | some n => simp [holUnfold, holUnfoldPath, hf]
  | tau s =>
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holUnfold, holUnfoldPath, hf]
    | cons y rest =>
      cases y with
      | none => simp [holUnfold, holUnfoldPath, hf]
      | some n => simp [holUnfold, holUnfoldPath, hf]
  | vis e g =>
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holUnfold, holUnfoldPath, hf]
    | cons y rest =>
      cases y with
      | none => simp [holUnfold, holUnfoldPath, hf]
      | some n => simp [holUnfold, holUnfoldPath, hf]

/-- A seed whose step function returns `Tau` of itself unfolds to one `Tau`
    step from itself. -/
theorem holUnfold_tau_spin {α ε ρ seed : Type} (f : seed → HolItreeNext α ε ρ seed)
    (s : seed) (hf : f s = .tau s) :
    holUnfold f s = tau (holUnfold f s) := by
  conv_lhs => rw [holUnfold_eq]
  simp only [hf]

/-! ## Bind: `itree_bind` -/

/-- The root observation of a tree: `itree_CASE` read at the empty path, with
    the continuation trees rebuilt from the rep. -/
def holFirstStep {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolItreeNext α ε ρ (HolItree α ε ρ) :=
  match t.rep [] with
  | .ret r => .ret r
  | .event e => .vis e (fun a => ⟨fun p => t.rep (some a :: p), visTail_ok t a⟩)
  | .silence => .tau ⟨fun p => t.rep (none :: p), tauTail_ok t⟩

/-- HOL `itree_CASE` (`itreeTauScript.sml:322-328`): apply the handler that
    matches the root observation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE" 322]
def itreeCase {α ε ρ β : Type} (t : HolItree α ε ρ) (fRet : ρ → β)
    (fTau : HolItree α ε ρ → β) (fVis : ε → (α → HolItree α ε ρ) → β) : β :=
  match holFirstStep t with
  | .ret r => fRet r
  | .tau s => fTau s
  | .vis e g => fVis e g

private theorem itreeCase_ret {α ε ρ β : Type} (r : ρ) (fRet : ρ → β)
    (fTau : HolItree α ε ρ → β) (fVis : ε → (α → HolItree α ε ρ) → β) :
    itreeCase (ret r) fRet fTau fVis = fRet r := by
  simp only [itreeCase, holFirstStep, ret_rep_nil]

private theorem itreeCase_tau {α ε ρ β : Type} (t : HolItree α ε ρ) (fRet : ρ → β)
    (fTau : HolItree α ε ρ → β) (fVis : ε → (α → HolItree α ε ρ) → β) :
    itreeCase (tau t) fRet fTau fVis = fTau t := by
  simp only [itreeCase, holFirstStep, tau_rep_nil]
  congr 1

private theorem itreeCase_vis {α ε ρ β : Type} (a : ε) (g : α → HolItree α ε ρ)
    (fRet : ρ → β) (fTau : HolItree α ε ρ → β)
    (fVis : ε → (α → HolItree α ε ρ) → β) :
    itreeCase (vis a g) fRet fTau fVis = fVis a g := by
  simp only [itreeCase, holFirstStep, vis_rep_nil]
  congr 1

/-- Original `itree_CASE` (`itreeTauScript.sml:330-334`): the three equations.
    Free variables are bound in HOL's first-occurrence order
    r, ret, tau, vis, t, a, g; the handlers are renamed `fRet`/`fTau`/`fVis`
    because Lean's constructors are the lowercase `ret`/`tau`/`vis`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE" 330]
theorem itreeCase_ret_tau_vis {α ε ρ β : Type} (r : ρ) (fRet : ρ → β)
    (fTau : HolItree α ε ρ → β) (fVis : ε → (α → HolItree α ε ρ) → β)
    (t : HolItree α ε ρ) (a : ε) (g : α → HolItree α ε ρ) :
    itreeCase (ret r) fRet fTau fVis = fRet r ∧
      itreeCase (tau t) fRet fTau fVis = fTau t ∧
      itreeCase (vis a g) fRet fTau fVis = fVis a g :=
  ⟨itreeCase_ret r fRet fTau fVis, itreeCase_tau t fRet fTau fVis,
    itreeCase_vis a g fRet fTau fVis⟩

/-- Original `itree_CASE_eq` (`itreeTauScript.sml:356-361`): the case result is
    `v` exactly when the tree is one of the three constructors with a handler
    value `v`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_eq" 356]
theorem itreeCase_eq {α ε ρ β : Type} (t : HolItree α ε ρ) (fRet : ρ → β)
    (fTau : HolItree α ε ρ → β) (fVis : ε → (α → HolItree α ε ρ) → β) (v : β) :
    itreeCase t fRet fTau fVis = v ↔
      (∃ r, t = ret r ∧ fRet r = v) ∨
      (∃ u, t = tau u ∧ fTau u = v) ∨
      ∃ a g, t = vis a g ∧ fVis a g = v := by
  rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
  · rw [itreeCase_ret]
    constructor
    · intro h
      exact Or.inl ⟨r, rfl, h⟩
    · rintro (⟨r', hr, hv⟩ | ⟨u', hu, _⟩ | ⟨a', g', ha, _⟩)
      · obtain rfl := (ret_inj r r').mp hr
        exact hv
      · exact absurd hu (itree_distinct.1 r u')
      · exact absurd ha (itree_distinct.2.1 r a' g')
  · rw [itreeCase_tau]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨u, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨u', hu, hv⟩ | ⟨a', g', ha, _⟩)
      · exact absurd hr.symm (itree_distinct.1 r' u)
      · obtain rfl := (tau_inj u u').mp hu
        exact hv
      · exact absurd ha (itree_distinct.2.2 u a' g')
  · rw [itreeCase_vis]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨a, g, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨u', hu, _⟩ | ⟨a', g', ha, hv⟩)
      · exact absurd hr.symm (itree_distinct.2.1 r' a g)
      · exact absurd hu.symm (itree_distinct.2.2 u' a g)
      · obtain ⟨rfl, rfl⟩ := (vis_inj a g a' g').mp ha
        exact hv

theorem rep_silence_of_ret_nil {α ε ρ : Type} {t : HolItree α ε ρ} {r : ρ}
    (h : t.rep [] = .ret r) (y : Option α) (rest : List (Option α)) :
    t.rep (y :: rest) = .silence := by
  apply t.ok
  intro hok
  have h' := hok [] y rest rfl
  simp [h] at h'

theorem rep_silence_of_event_nil {α ε ρ : Type} {t : HolItree α ε ρ} {e : ε}
    (h : t.rep [] = .event e) (rest : List (Option α)) :
    t.rep (none :: rest) = .silence := by
  apply t.ok
  intro hok
  have h' := hok [] none rest rfl
  simp [h] at h'

theorem rep_silence_of_silence_nil {α ε ρ : Type} {t : HolItree α ε ρ}
    (h : t.rep [] = .silence) (a : α) (rest : List (Option α)) :
    t.rep (some a :: rest) = .silence := by
  apply t.ok
  intro hok
  have h' := hok [] (some a) rest rfl
  simp [h] at h'

theorem ret_of_holFirstStep {α ε ρ : Type} {t : HolItree α ε ρ} {r : ρ}
    (h : holFirstStep t = .ret r) : t = ret r := by
  cases hr : t.rep [] with
  | ret r' =>
    simp [holFirstStep, hr] at h
    subst h
    apply ext_rep
    funext path
    cases path with
    | nil => simp [hr]
    | cons y rest =>
      rw [ret_rep_cons]
      exact rep_silence_of_ret_nil hr y rest
  | event e => simp [holFirstStep, hr] at h
  | silence => simp [holFirstStep, hr] at h

theorem tau_of_holFirstStep {α ε ρ : Type} {t s : HolItree α ε ρ}
    (h : holFirstStep t = .tau s) : t = tau s := by
  cases hr : t.rep [] with
  | ret r => simp [holFirstStep, hr] at h
  | event e => simp [holFirstStep, hr] at h
  | silence =>
    simp [holFirstStep, hr] at h
    subst h
    apply ext_rep
    funext path
    cases path with
    | nil => simp [hr]
    | cons y rest =>
      cases y with
      | none => rfl
      | some a =>
        rw [tau_rep_some]
        exact rep_silence_of_silence_nil hr a rest

theorem vis_of_holFirstStep {α ε ρ : Type} {t : HolItree α ε ρ} {e : ε}
    {g : α → HolItree α ε ρ} (h : holFirstStep t = .vis e g) : t = vis e g := by
  cases hr : t.rep [] with
  | ret r => simp [holFirstStep, hr] at h
  | event e' =>
    simp [holFirstStep, hr] at h
    obtain ⟨he, hg⟩ := h
    subst he
    subst hg
    apply ext_rep
    funext path
    cases path with
    | nil => simp [hr]
    | cons y rest =>
      cases y with
      | none =>
        rw [vis_rep_none]
        exact rep_silence_of_event_nil hr rest
      | some a => rfl
  | silence => simp [holFirstStep, hr] at h

/-- HOL `itree_bind_def` (`itreeTauScript.sml:557-577`): the one-step function
    of the bind, over the sum of the bound tree and the continuation trees. -/
def holBindNext {α ε ρ δ : Type} (k : δ → HolItree α ε ρ) :
    HolItree α ε δ ⊕ HolItree α ε ρ →
      HolItreeNext α ε ρ (HolItree α ε δ ⊕ HolItree α ε ρ)
  | .inl t =>
    match holFirstStep t with
    | .ret r =>
      match holFirstStep (k r) with
      | .ret s => .ret s
      | .tau t' => .tau (.inr t')
      | .vis e g => .vis e (fun a => .inr (g a))
    | .tau t' => .tau (.inl t')
    | .vis e g => .vis e (fun a => .inl (g a))
  | .inr u =>
    match holFirstStep u with
    | .ret r => .ret r
    | .tau t' => .tau (.inr t')
    | .vis e g => .vis e (fun a => .inr (g a))

/-- HOL `itree_bind` (`itreeTauScript.sml:557-577`). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_def" 557]
def holBind {α ε ρ δ : Type} (t : HolItree α ε δ) (k : δ → HolItree α ε ρ) :
    HolItree α ε ρ :=
  holUnfold (holBindNext k) (.inl t)

@[simp] theorem holUnfold_rep {α ε ρ seed : Type}
    (f : seed → HolItreeNext α ε ρ seed) (seed : seed) (path : List (Option α)) :
    (holUnfold f seed).rep path = holUnfoldPath f seed path := rfl

@[simp] theorem holBind_rep {α ε ρ δ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε ρ) (path : List (Option α)) :
    (holBind t k).rep path = holUnfoldPath (holBindNext k) (.inl t) path := rfl

theorem holUnfoldPath_bindNext_inr {α ε ρ δ : Type} (k : δ → HolItree α ε ρ)
    (u : HolItree α ε ρ) (path : List (Option α)) :
    holUnfoldPath (holBindNext k) (.inr u) path = u.rep path := by
  induction path generalizing u with
  | nil =>
    cases hr : u.rep [] with
    | ret r => simp [holUnfoldPath, holBindNext, holFirstStep, hr]
    | event e => simp [holUnfoldPath, holBindNext, holFirstStep, hr]
    | silence => simp [holUnfoldPath, holBindNext, holFirstStep, hr]
  | cons y rest ih =>
    cases y with
    | none =>
      cases hr : u.rep [] with
      | ret r =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact (rep_silence_of_ret_nil hr none rest).symm
      | event e =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact (rep_silence_of_event_nil hr rest).symm
      | silence =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact ih ⟨fun p => u.rep (none :: p), tauTail_ok u⟩
    | some a =>
      cases hr : u.rep [] with
      | ret r =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact (rep_silence_of_ret_nil hr (some a) rest).symm
      | event e =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact ih ⟨fun p => u.rep (some a :: p), visTail_ok u a⟩
      | silence =>
        simp [holUnfoldPath, holBindNext, holFirstStep, hr]
        exact (rep_silence_of_silence_nil hr a rest).symm

/-- HOL `itree_unfold_bind_INR` (`itreeTauScript.sml:579`, `[local]`): the
    bind corecursion at an `INR` seed returns that seed tree. The statement
    uses the reviewed `holBindNext` step function for HOL's inline lambda.
    Proof length: HOL 18 lines; Lean 4 proof lines plus the 30-line private
    `holUnfoldPath_bindNext_inr` helper (34 lines, about 1.9x), because the rep
    equality is proved at every path by path induction (recorded here and in
    the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_unfold_bind_INR" 579]
theorem holUnfold_bindNext_inr {α ε δ ρ : Type} (k : δ → HolItree α ε ρ)
    (u : HolItree α ε ρ) : holUnfold (holBindNext k) (.inr u) = u := by
  apply ext_rep
  funext path
  exact holUnfoldPath_bindNext_inr (α := α) (ε := ε) (ρ := ρ) (δ := δ)
    k u path

theorem holFirstStep_ret {α ε ρ : Type} (r : ρ) :
    holFirstStep (ret r : HolItree α ε ρ) = .ret r := by
  simp [holFirstStep]

theorem holFirstStep_tau {α ε ρ : Type} (t : HolItree α ε ρ) :
    holFirstStep (tau t) = .tau t := by
  simp [holFirstStep]

theorem holFirstStep_vis {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) :
    holFirstStep (vis e g) = .vis e g := by
  simp [holFirstStep]

theorem holBind_ret {α ε ρ δ : Type} (r : δ) (k : δ → HolItree α ε ρ) :
    holBind (ret r) k = k r := by
  cases hk : holFirstStep (k r) with
  | ret s =>
    rw [ret_of_holFirstStep hk]
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
    | cons y rest =>
      cases y with
      | none =>
        simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
      | some a =>
        simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
  | tau t' =>
    rw [tau_of_holFirstStep hk]
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
    | cons y rest =>
      cases y with
      | none =>
        simp only [holBind_rep, holUnfoldPath, holBindNext, holFirstStep_ret, hk,
          tau_rep_none]
        exact holUnfoldPath_bindNext_inr k t' rest
      | some a =>
        simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
  | vis e g =>
    rw [vis_of_holFirstStep hk]
    apply ext_rep
    funext path
    cases path with
    | nil => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
    | cons y rest =>
      cases y with
      | none =>
        simp [holBind, holUnfoldPath, holBindNext, holFirstStep_ret, hk]
      | some a =>
        simp only [holBind_rep, holUnfoldPath, holBindNext, holFirstStep_ret, hk,
          vis_rep_some]
        exact holUnfoldPath_bindNext_inr k (g a) rest

theorem holBind_tau {α ε ρ δ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε ρ) :
    holBind (tau t) k = tau (holBind t k) := by
  apply ext_rep
  funext path
  cases path with
  | nil => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_tau]
  | cons y rest =>
    cases y with
    | none =>
      simp only [holBind_rep, holUnfoldPath, holBindNext, holFirstStep_tau,
        tau_rep_none]
    | some a => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_tau]

theorem holBind_vis {α ε ρ δ : Type} (e : ε) (k' : α → HolItree α ε δ)
    (k : δ → HolItree α ε ρ) :
    holBind (vis e k') k = vis e (fun x => holBind (k' x) k) := by
  apply ext_rep
  funext path
  cases path with
  | nil => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_vis]
  | cons y rest =>
    cases y with
    | none => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_vis]
    | some a => simp [holBind, holUnfoldPath, holBindNext, holFirstStep_vis]

/-- The one-step equation of the bind, from the root observation. -/
theorem holBind_step {α ε ρ δ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε ρ) :
    holBind t k =
      match holFirstStep t with
      | .ret r => k r
      | .tau t' => tau (holBind t' k)
      | .vis e g => vis e (fun a => holBind (g a) k) := by
  cases hs : holFirstStep t with
  | ret r =>
    rw [ret_of_holFirstStep hs]
    exact holBind_ret r k
  | tau t' =>
    rw [tau_of_holFirstStep hs]
    exact holBind_tau t' k
  | vis e g =>
    rw [vis_of_holFirstStep hs]
    exact holBind_vis e g k

/-- Original `itree_bind_thm`: the three computation equations of the bind. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_thm" 613]
theorem holBind_thm {α ε ρ δ : Type} :
    (∀ (r : δ) (k : δ → HolItree α ε ρ), holBind (ret r) k = k r) ∧
    (∀ (t : HolItree α ε δ) (k : δ → HolItree α ε ρ),
      holBind (tau t) k = tau (holBind t k)) ∧
    (∀ (e : ε) (k' : α → HolItree α ε δ) (k : δ → HolItree α ε ρ),
      holBind (vis e k') k = vis e (fun x => holBind (k' x) k)) :=
  ⟨holBind_ret, holBind_tau, holBind_vis⟩

/-- Original `itree_bind_right_identity`: binding into `Ret` is the identity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_right_identity" 625]
theorem holBind_right_identity {α ε ρ : Type} (t : HolItree α ε ρ) :
    holBind t (fun x => ret x) = t := by
  rw [itree_bisimulation]
  refine ⟨fun x y => x = holBind y (fun x => ret x), rfl, ?_, ?_, ?_⟩
  · intro x t' h
    rcases itree_cases t' with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, f, rfl⟩
    · simp only [holBind_ret] at h
      have hx := (itree_11.1 x r).mp h
      subst hx
      rfl
    · simp only [holBind_tau] at h
      exact absurd h (itree_distinct.1 x _)
    · simp only [holBind_vis] at h
      exact absurd h (itree_distinct.2.1 x a _)
  · intro u t' h
    rcases itree_cases t' with ⟨r, rfl⟩ | ⟨v, rfl⟩ | ⟨a, f, rfl⟩
    · simp only [holBind_ret] at h
      exact absurd h.symm (itree_distinct.1 r u)
    · simp only [holBind_tau] at h
      have hu := (itree_11.2.1 u (holBind v (fun x => ret x))).mp h
      exact ⟨v, rfl, hu⟩
    · simp only [holBind_vis] at h
      exact absurd h (itree_distinct.2.2 u a _)
  · intro a f t' h
    rcases itree_cases t' with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a', g', rfl⟩
    · simp only [holBind_ret] at h
      exact absurd h.symm (itree_distinct.2.1 r a f)
    · simp only [holBind_tau] at h
      exact absurd h.symm (itree_distinct.2.2 (holBind u (fun x => ret x)) a f)
    · simp only [holBind_vis] at h
      obtain ⟨he, hf⟩ := (itree_11.2.2 a f a'
        (fun x => holBind (g' x) (fun x => ret x))).mp h
      subst he
      refine ⟨g', rfl, ?_⟩
      intro s
      rw [hf]

/-- The one-step equation of a double bind. -/
theorem holBind_bind_step {α ε ρ δ γ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε γ) (k' : γ → HolItree α ε ρ) :
    holBind (holBind t k) k' =
      match holFirstStep t with
      | .ret r => holBind (k r) k'
      | .tau s => tau (holBind (holBind s k) k')
      | .vis e g => vis e (fun a => holBind (holBind (g a) k) k') := by
  rw [holBind_step t k]
  cases hs : holFirstStep t with
  | ret r => simp
  | tau s => simp only [holBind_tau]
  | vis e g => simp only [holBind_vis]

/-- The one-step equation of the composed continuation. -/
theorem holBind_comp_step {α ε ρ δ γ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε γ) (k' : γ → HolItree α ε ρ) :
    holBind t (fun x => holBind (k x) k') =
      match holFirstStep t with
      | .ret r => holBind (k r) k'
      | .tau s => tau (holBind s (fun x => holBind (k x) k'))
      | .vis e g => vis e (fun a => holBind (g a) (fun x => holBind (k x) k')) := by
  rw [holBind_step t (fun x => holBind (k x) k')]

/-- Original `itree_bind_assoc`: the bind is associative. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_assoc" 635]
theorem holBind_assoc {α ε ρ δ γ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε γ) (k' : γ → HolItree α ε ρ) :
    holBind (holBind t k) k' = holBind t (fun x => holBind (k x) k') := by
  rw [itree_bisimulation]
  refine ⟨fun x y => (∃ t', x = holBind (holBind t' k) k' ∧
      y = holBind t' (fun x => holBind (k x) k')) ∨ x = y,
    Or.inl ⟨t, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t'' h
    rcases h with ⟨t', he1, he2⟩ | heq
    · cases hs : holFirstStep t' with
      | ret r =>
        rw [holBind_bind_step t' k k', hs] at he1
        rw [holBind_comp_step t' k k', hs] at he2
        rw [he2, ← he1]
      | tau s =>
        rw [holBind_bind_step t' k k', hs] at he1
        exact absurd he1 (itree_distinct.1 x _)
      | vis e g =>
        rw [holBind_bind_step t' k k', hs] at he1
        exact absurd he1 (itree_distinct.2.1 x e _)
    · subst heq
      rfl
  · intro u t'' h
    rcases h with ⟨t', he1, he2⟩ | heq
    · cases hs : holFirstStep t' with
      | ret r =>
        rw [holBind_bind_step t' k k', hs] at he1
        rw [holBind_comp_step t' k k', hs] at he2
        exact ⟨u, by rw [he2, ← he1], Or.inr rfl⟩
      | tau s =>
        rw [holBind_bind_step t' k k', hs] at he1
        rw [holBind_comp_step t' k k', hs] at he2
        have hu := (itree_11.2.1 u (holBind (holBind s k) k')).mp he1
        exact ⟨holBind s (fun x => holBind (k x) k'), he2,
          Or.inl ⟨s, hu, rfl⟩⟩
      | vis e g =>
        rw [holBind_bind_step t' k k', hs] at he1
        exact absurd he1 (itree_distinct.2.2 u e _)
    · subst heq
      exact ⟨u, rfl, Or.inr rfl⟩
  · intro a f t'' h
    rcases h with ⟨t', he1, he2⟩ | heq
    · cases hs : holFirstStep t' with
      | ret r =>
        rw [holBind_bind_step t' k k', hs] at he1
        rw [holBind_comp_step t' k k', hs] at he2
        exact ⟨f, by rw [he2, ← he1], fun s => Or.inr rfl⟩
      | tau s =>
        rw [holBind_bind_step t' k k', hs] at he1
        exact absurd he1.symm (itree_distinct.2.2 _ a f)
      | vis e g =>
        rw [holBind_bind_step t' k k', hs] at he1
        rw [holBind_comp_step t' k k', hs] at he2
        obtain ⟨he, hf⟩ := (itree_11.2.2 a f e
          (fun a' => holBind (holBind (g a') k) k')).mp he1
        subst he
        refine ⟨(fun a' => holBind (g a') (fun x => holBind (k x) k')), he2,
          ?_⟩
        intro s
        rw [hf]
        exact Or.inl ⟨g s, rfl, rfl⟩
    · subst heq
      exact ⟨f, rfl, fun s => Or.inr rfl⟩

/-! ## Iteration: `itree_iter` -/

/-- HOL `itree_iter_def` (`itreeTauScript.sml:649-659`): the one-step function
    of the iteration. -/
def holIterNext {α ε δ γ : Type} (body : δ → HolItree α ε (δ ⊕ γ)) :
    HolItree α ε (δ ⊕ γ) → HolItreeNext α ε γ (HolItree α ε (δ ⊕ γ)) :=
  fun u =>
    match holFirstStep u with
    | .ret (.inl seed') => .tau (body seed')
    | .ret (.inr v) => .ret v
    | .tau t' => .tau t'
    | .vis e g => .vis e g

/-- HOL `itree_iter` (`itreeTauScript.sml:649-659`). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_def" 649]
def holIter {α ε δ γ : Type} (body : δ → HolItree α ε (δ ⊕ γ)) (seed : δ) :
    HolItree α ε γ :=
  holUnfold (holIterNext body) (body seed)

/-- The continuation of HOL's `itree_iter_thm`. -/
def holIterK {α ε δ γ : Type} (body : δ → HolItree α ε (δ ⊕ γ)) :
    δ ⊕ γ → HolItree α ε γ :=
  fun x =>
    match x with
    | .inl a => tau (holIter body a)
    | .inr b => ret b

theorem holUnfold_iterNext {α ε δ γ : Type} (body : δ → HolItree α ε (δ ⊕ γ))
    (t : HolItree α ε (δ ⊕ γ)) :
    holUnfold (holIterNext body) t =
      match holFirstStep t with
      | .ret (.inl a) => tau (holIter body a)
      | .ret (.inr b) => ret b
      | .tau u => tau (holUnfold (holIterNext body) u)
      | .vis e g => vis e (fun a => holUnfold (holIterNext body) (g a)) := by
  cases hs : holFirstStep t with
  | ret r =>
    cases r with
    | inl a =>
      rw [holUnfold_eq]
      simp only [holIterNext, hs]
      rfl
    | inr b =>
      rw [holUnfold_eq]
      simp only [holIterNext, hs]
  | tau u =>
    rw [holUnfold_eq]
    simp only [holIterNext, hs]
  | vis e g =>
    rw [holUnfold_eq]
    simp only [holIterNext, hs]

/-- Original `itree_iter_thm`: the iteration as a bind. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_thm" 661]
theorem holIter_thm {α ε δ γ : Type} (body : δ → HolItree α ε (δ ⊕ γ))
    (seed : δ) :
    holIter body seed =
      holBind (body seed)
        (fun x => match x with
          | .inl a => tau (holIter body a)
          | .inr b => ret b) := by
  have hk : (fun x => match x with
        | .inl a => tau (holIter body a)
        | .inr b => ret b) = holIterK body := rfl
  rw [hk]
  rw [itree_bisimulation]
  refine ⟨fun x y => (∃ t, x = holUnfold (holIterNext body) t ∧
      y = holBind t (holIterK body)) ∨ x = y,
    Or.inl ⟨body seed, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t'' h
    rcases h with ⟨t, he1, he2⟩ | heq
    · cases hs : holFirstStep t with
      | ret r =>
        cases r with
        | inl a =>
          rw [holUnfold_iterNext body t, hs] at he1
          exact absurd he1 (itree_distinct.1 x _)
        | inr b =>
          rw [holUnfold_iterNext body t, hs] at he1
          have hb := (itree_11.1 x b).mp he1
          subst hb
          rw [holBind_step t (holIterK body), hs] at he2
          exact he2
      | tau u =>
        rw [holUnfold_iterNext body t, hs] at he1
        exact absurd he1 (itree_distinct.1 x _)
      | vis e g =>
        rw [holUnfold_iterNext body t, hs] at he1
        exact absurd he1 (itree_distinct.2.1 x e _)
    · subst heq
      rfl
  · intro u t'' h
    rcases h with ⟨t, he1, he2⟩ | heq
    · cases hs : holFirstStep t with
      | ret r =>
        cases r with
        | inl a =>
          rw [holUnfold_iterNext body t, hs] at he1
          rw [holBind_step t (holIterK body), hs] at he2
          have hu := (itree_11.2.1 u (holIter body a)).mp he1
          exact ⟨holIter body a, he2, Or.inr hu⟩
        | inr b =>
          rw [holUnfold_iterNext body t, hs] at he1
          exact absurd he1.symm (itree_distinct.1 b u)
      | tau u' =>
        rw [holUnfold_iterNext body t, hs] at he1
        rw [holBind_step t (holIterK body), hs] at he2
        have hu := (itree_11.2.1 u (holUnfold (holIterNext body) u')).mp he1
        exact ⟨holBind u' (holIterK body), he2, Or.inl ⟨u', hu, rfl⟩⟩
      | vis e g =>
        rw [holUnfold_iterNext body t, hs] at he1
        exact absurd he1 (itree_distinct.2.2 u e _)
    · subst heq
      exact ⟨u, rfl, Or.inr rfl⟩
  · intro a f t'' h
    rcases h with ⟨t, he1, he2⟩ | heq
    · cases hs : holFirstStep t with
      | ret r =>
        cases r with
        | inl a' =>
          rw [holUnfold_iterNext body t, hs] at he1
          exact absurd he1.symm (itree_distinct.2.2 (holIter body a') a f)
        | inr b =>
          rw [holUnfold_iterNext body t, hs] at he1
          exact absurd he1.symm (itree_distinct.2.1 b a f)
      | tau u' =>
        rw [holUnfold_iterNext body t, hs] at he1
        exact absurd he1.symm
          (itree_distinct.2.2 (holUnfold (holIterNext body) u') a f)
      | vis e g =>
        rw [holUnfold_iterNext body t, hs] at he1
        rw [holBind_step t (holIterK body), hs] at he2
        obtain ⟨he, hf⟩ := (itree_11.2.2 a f e
          (fun s => holUnfold (holIterNext body) (g s))).mp he1
        subst he
        refine ⟨(fun s => holBind (g s) (holIterK body)), he2, ?_⟩
        intro s
        rw [hf]
        exact Or.inl ⟨g s, rfl, rfl⟩
    · subst heq
      exact ⟨f, rfl, fun s => Or.inr rfl⟩

/-- The iteration equation with the named continuation `holIterK`. -/
private theorem holIter_eq_bind {α ε δ γ : Type}
    (body : δ → HolItree α ε (δ ⊕ γ)) (seed : δ) :
    holIter body seed = holBind (body seed) (holIterK body) := by
  have hk : (fun x => match x with
        | .inl a => tau (holIter body a)
        | .inr b => ret b) = holIterK body := rfl
  rw [holIter_thm, hk]

/-! ## `strip_tau` -/

/-- HOL `strip_tau` (`itreeTauScript.sml:699-703`): the first non-silent
    observation of a tree, skipping any number of `Tau` steps. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau" 699]
inductive HolStripTau {α ε ρ : Type} : HolItree α ε ρ → HolItree α ε ρ → Prop where
  | tau {t t' : HolItree α ε ρ} : HolStripTau t t' → HolStripTau (tau t) t'
  | vis (e : ε) (k : α → HolItree α ε ρ) : HolStripTau (vis e k) (vis e k)
  | ret (v : ρ) : HolStripTau (ret v) (ret v)

/-- HOL `strip_tau_cases`: the three ways a `strip_tau` step can be built. -/
theorem holStripTau_cases {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') :
    (∃ u, t = tau u ∧ HolStripTau u t') ∨
    (∃ (e : ε) (k : α → HolItree α ε ρ), t = vis e k ∧ t' = vis e k) ∨
    (∃ v, t = ret v ∧ t' = ret v) := by
  cases h with
  | tau h' => exact Or.inl ⟨_, rfl, h'⟩
  | vis e k => exact Or.inr (Or.inl ⟨e, k, rfl, rfl⟩)
  | ret v => exact Or.inr (Or.inr ⟨v, rfl, rfl⟩)

theorem holStripTau_not_tau_second {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') :
    ∀ u : HolItree α ε ρ, t' = tau u → False := by
  induction h with
  | tau h' ih =>
    intro u hu
    exact ih u hu
  | vis e k =>
    intro u hu
    exact absurd hu.symm (itree_distinct.2.2 u e k)
  | ret v =>
    intro u hu
    exact absurd hu.symm (itree_distinct.1 v u).symm

theorem holStripTau_no_ret_vis {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') :
    ∀ (v : ρ) (e : ε) (k : α → HolItree α ε ρ),
      t = ret v → t' = vis e k → False := by
  induction h with
  | tau h' ih =>
    intro v e k h1 h2
    exact absurd h1.symm (itree_distinct.1 v _)
  | vis e0 k0 =>
    intro v e k h1 h2
    exact absurd h1.symm (itree_distinct.2.1 v e0 k0)
  | ret v0 =>
    intro v e k h1 h2
    exact absurd h2 (itree_distinct.2.1 v0 e k)

theorem holStripTau_no_vis_ret {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') :
    ∀ (v : ρ) (e : ε) (k : α → HolItree α ε ρ),
      t = vis e k → t' = ret v → False := by
  induction h with
  | tau h' ih =>
    intro v e k h1 h2
    exact absurd h1 (itree_distinct.2.2 _ e k)
  | vis e0 k0 =>
    intro v e k h1 h2
    exact absurd h2 (itree_distinct.2.1 v e0 k0).symm
  | ret v0 =>
    intro v e k h1 h2
    exact absurd h1 (itree_distinct.2.1 v0 e k)

theorem holStripTau_tau_inv {α ε ρ : Type} {u t' : HolItree α ε ρ}
    (h : HolStripTau u t') {t : HolItree α ε ρ} (hu : u = tau t) :
    HolStripTau t t' := by
  rcases holStripTau_cases h with ⟨u0, h1, h'⟩ | ⟨e, k, h1, _⟩ | ⟨v, h1, _⟩
  · have htu := (itree_11.2.1 u0 t).mp (h1.symm.trans hu)
    subst htu
    exact h'
  · exact absurd (hu.symm.trans h1) (itree_distinct.2.2 t e k)
  · exact absurd (hu.symm.trans h1) (itree_distinct.1 v t).symm

theorem holStripTau_ret_inv {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') {v : ρ} (h1 : t = ret v) : t' = ret v := by
  rcases holStripTau_cases h with ⟨u, hu, _⟩ | ⟨e, k, h2, _⟩ | ⟨v0, h2, h3⟩
  · exact absurd (h1.symm.trans hu) (itree_distinct.1 v u)
  · exact absurd (h1.symm.trans h2) (itree_distinct.2.1 v e k)
  · have hv : v = v0 := (itree_11.1 v v0).mp (h1.symm.trans h2)
    subst hv
    exact h3

theorem holStripTau_vis_inv {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolStripTau t t') {e : ε} {k : α → HolItree α ε ρ}
    (h1 : t = vis e k) : t' = vis e k := by
  rcases holStripTau_cases h with ⟨u, hu, _⟩ | ⟨e0, k0, h2, h3⟩ | ⟨v, h2, _⟩
  · exact absurd (h1.symm.trans hu) (itree_distinct.2.2 u e k).symm
  · obtain ⟨he, hk⟩ := (itree_11.2.2 e k e0 k0).mp (h1.symm.trans h2)
    rw [he, hk]
    exact h3
  · exact absurd (h1.symm.trans h2) (itree_distinct.2.1 v e k).symm

theorem holStripTau_not_tau {α ε ρ : Type} (t' t : HolItree α ε ρ) :
    ¬ HolStripTau t' (tau t) := by
  intro h
  exact holStripTau_not_tau_second h t rfl

theorem holStripTau_ret_vis {α ε ρ : Type} (v : ρ) (e : ε)
    (k : α → HolItree α ε ρ) : ¬ HolStripTau (ret v) (vis e k) := by
  intro h
  exact holStripTau_no_ret_vis h v e k rfl rfl

theorem holStripTau_vis_ret {α ε ρ : Type} (v : ρ) (e : ε)
    (k : α → HolItree α ε ρ) : ¬ HolStripTau (vis e k) (ret v) := by
  intro h
  exact holStripTau_no_vis_ret h v e k rfl rfl

theorem holStripTau_tau {α ε ρ : Type} (t' t : HolItree α ε ρ) :
    HolStripTau (tau t) t' ↔ HolStripTau t t' := by
  constructor
  · intro h
    rcases holStripTau_cases h with ⟨u, hu, h'⟩ | ⟨e, k, h1, _⟩ | ⟨v, h1, _⟩
    · have htu := (itree_11.2.1 t u).mp hu
      subst htu
      exact h'
    · exact absurd h1 (itree_distinct.2.2 t e k)
    · exact absurd h1 (itree_distinct.1 v t).symm
  · intro h
    exact HolStripTau.tau h

/-- Original `strip_tau_simps`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps" 705]
theorem holStripTau_simps {α ε ρ δ ζ : Type} :
    (∀ (t' t : HolItree α ε ρ), ¬ HolStripTau t' (tau t)) ∧
    (∀ (v : ζ) (e : ε) (k : δ → HolItree δ ε ζ),
      ¬ HolStripTau (ret v) (vis e k)) ∧
    (∀ (v : ζ) (e : ε) (k : δ → HolItree δ ε ζ),
      ¬ HolStripTau (vis e k) (ret v)) ∧
    (∀ (t' t : HolItree α ε ρ), HolStripTau (tau t) t' ↔ HolStripTau t t') :=
  ⟨holStripTau_not_tau, holStripTau_ret_vis, holStripTau_vis_ret, holStripTau_tau⟩

/-- Original `strip_tau_simps2`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps2" 721]
theorem holStripTau_simps2 {α ε ρ : Type} (v v' : ρ) :
    HolStripTau (ret v : HolItree α ε ρ) (ret v') ↔ v = v' := by
  constructor
  · intro h
    rcases holStripTau_cases h with ⟨u, hu, _⟩ | ⟨e, k, h1, _⟩ | ⟨v0, h1, h2⟩
    · exact absurd hu.symm (itree_distinct.1 v u).symm
    · exact absurd h1.symm (itree_distinct.2.1 v e k).symm
    · have hvv : v = v0 := (itree_11.1 v v0).mp h1
      have hv' : v' = v0 := (itree_11.1 v' v0).mp h2
      rw [hvv, hv']
  · intro h
    subst h
    exact HolStripTau.ret v

/-- Original `strip_tau_simps3`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_simps3" 727]
theorem holStripTau_simps3 {α ε ρ : Type} (e : ε) (k : α → HolItree α ε ρ)
    (e' : ε) (k' : α → HolItree α ε ρ) :
    HolStripTau (vis e k) (vis e' k') ↔ e = e' ∧ k = k' := by
  constructor
  · intro h
    rcases holStripTau_cases h with ⟨u, hu, _⟩ | ⟨e0, k0, h1, h2⟩ | ⟨v, h1, _⟩
    · exact absurd hu.symm (itree_distinct.2.2 u e k)
    · obtain ⟨he, hk⟩ := (itree_11.2.2 e k e0 k0).mp h1
      obtain ⟨he', hk'⟩ := (itree_11.2.2 e' k' e0 k0).mp h2
      rw [he, he', hk, hk']
      exact ⟨rfl, rfl⟩
    · exact absurd h1.symm (itree_distinct.2.1 v e k)
  · rintro ⟨he, hk⟩
    rw [he, hk]
    exact HolStripTau.vis e' k'

/-- Original `strip_tau_inj`: the stripped observation is unique. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_inj" 733]
theorem holStripTau_inj {α ε ρ : Type} (t t' t'' : HolItree α ε ρ)
    (h : HolStripTau t t' ∧ HolStripTau t t'') : t' = t'' := by
  obtain ⟨h1, h2⟩ := h
  induction h1 with
  | tau h' ih =>
    have h2' := holStripTau_tau_inv h2 rfl
    exact ih h2'
  | vis e k =>
    exact (holStripTau_vis_inv h2 rfl).symm
  | ret v =>
    exact (holStripTau_ret_inv h2 rfl).symm

/-! ## Weak bisimulation: `itree_wbisim` -/

/-- `rel_to_reln`: HOL's relation-to-set-of-pairs encoding, used by the
    `wbisim_functional_gfp` statement. -/
def holRelToReln {α β : Type} (R : α → β → Prop) : Set (α × β) :=
  {p | R p.1 p.2}

/-- `reln_to_rel`: HOL's inverse encoding from a set of pairs to a binary
    relation. -/
def holRelnToRel {α β : Type} (S : Set (α × β)) : α → β → Prop :=
  fun x y => (x, y) ∈ S

/-- Original `wbisim_functional_def`: the functional whose greatest fixed point
    is weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_functional_def" 748]
def holWbisimFunctional {α ε ρ : Type} :
    Set (HolItree α ε ρ × HolItree α ε ρ) →o Set (HolItree α ε ρ × HolItree α ε ρ) where
  toFun R :=
    {p | (∃ r, HolStripTau p.1 (ret r) ∧ HolStripTau p.2 (ret r)) ∨
      (∃ (e : ε) (k k' : α → HolItree α ε ρ),
        HolStripTau p.1 (vis e k) ∧ HolStripTau p.2 (vis e k') ∧
          ∀ r, (k r, k' r) ∈ R) ∨
      ∃ t t', p = (tau t, tau t') ∧ (t, t') ∈ R}
  monotone' R S hRS := by
    intro p hp
    rcases hp with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ | ⟨t, t', he, h⟩
    · exact Or.inl ⟨r, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, fun r => hRS (h3 r)⟩)
    · exact Or.inr (Or.inr ⟨t, t', he, hRS h⟩)

/-- HOL `itree_wbisim` (`itreeTauScript.sml:740-746`): the greatest fixed
    point of `wbisim_functional`. -/
def HolWbisimSet {α ε ρ : Type} : Set (HolItree α ε ρ × HolItree α ε ρ) :=
  (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp

/-- Original `itree_wbisim`: weak bisimilarity, the greatest fixed point of
    `wbisim_functional`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim" 740]
def HolWbisim {α ε ρ : Type} (t t' : HolItree α ε ρ) : Prop :=
  (t, t') ∈ HolWbisimSet

/-- HOL `itree_wbisim_coind`: coinduction, from the functional's shape. -/
theorem holWbisim_coind {α ε ρ : Type} (R : HolItree α ε ρ → HolItree α ε ρ → Prop)
    (hR : ∀ t t', R t t' →
      (∃ r, HolStripTau t (ret r) ∧ HolStripTau t' (ret r)) ∨
      (∃ (e : ε) (k k' : α → HolItree α ε ρ),
        HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧ ∀ r, R (k r) (k' r)) ∨
      ∃ t2 t3, t = tau t2 ∧ t' = tau t3 ∧ R t2 t3) :
    ∀ t t', R t t' → HolWbisim t t' := by
  intro t t' h
  have hsub : {p : HolItree α ε ρ × HolItree α ε ρ | R p.1 p.2} ≤
      holWbisimFunctional {p : HolItree α ε ρ × HolItree α ε ρ | R p.1 p.2} := by
    intro p hp
    rcases hR p.1 p.2 hp with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ | ⟨t2, t3, h1, h2, h3⟩
    · exact Or.inl ⟨r, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, fun r => h3 r⟩)
    · exact Or.inr (Or.inr ⟨t2, t3, by rw [← h1, ← h2], h3⟩)
  exact OrderHom.le_gfp (f := holWbisimFunctional) hsub h

/-- HOL `itree_wbisim_cases`: the three shapes of a weak bisimulation. -/
theorem holWbisim_cases {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolWbisim t t') :
    (∃ r, HolStripTau t (ret r) ∧ HolStripTau t' (ret r)) ∨
    (∃ (e : ε) (k k' : α → HolItree α ε ρ),
      HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
        ∀ r, HolWbisim (k r) (k' r)) ∨
    ∃ t2 t3, t = tau t2 ∧ t' = tau t3 ∧ HolWbisim t2 t3 := by
  have h' : (t, t') ∈ holWbisimFunctional HolWbisimSet := by
    have hh : (t, t') ∈ HolWbisimSet := h
    rw [HolWbisimSet, ← OrderHom.map_gfp] at hh
    exact hh
  rcases h' with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ | ⟨t2, t3, he, h3⟩
  · exact Or.inl ⟨r, h1, h2⟩
  · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, fun r => h3 r⟩)
  · have h1 : t = tau t2 := congrArg Prod.fst he
    have h2 : t' = tau t3 := congrArg Prod.snd he
    exact Or.inr (Or.inr ⟨t2, t3, h1, h2, h3⟩)

/-- HOL `itree_wbisim_coind_upto_equiv` (`itreeTauScript.sml:838`, `[local]`):
    the case shape of weak bisimilarity with an arbitrary relation admitted in
    every recursive position. The proof is 6 Lean body lines against HOL's 1
    line, below the 10-line disclosure threshold; the three `holWbisim_cases`
    disjuncts are reordered to HOL's Tau/Vis/Ret order. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "itree_wbisim_coind_upto_equiv" 838]
theorem holWbisim_coind_upto_equiv {α ε ρ : Type}
    (R : HolItree α ε ρ → HolItree α ε ρ → Prop)
    (t t' : HolItree α ε ρ) (h : HolWbisim t t') :
    (∃ t2 t3 : HolItree α ε ρ,
      t = tau t2 ∧ t' = tau t3 ∧ (R t2 t3 ∨ HolWbisim t2 t3)) ∨
    (∃ (e : ε) (k k' : α → HolItree α ε ρ),
      HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
        ∀ r, R (k r) (k' r) ∨ HolWbisim (k r) (k' r)) ∨
    ∃ r : ρ, HolStripTau t (ret r) ∧ HolStripTau t' (ret r) := by
  rcases holWbisim_cases h with ⟨r, hr1, hr2⟩ |
    ⟨e, k, k', hk1, hk2, hk3⟩ | ⟨t2, t3, ht, ht', hrel⟩
  · exact Or.inr (Or.inr ⟨r, hr1, hr2⟩)
  · exact Or.inr (Or.inl ⟨e, k, k', hk1, hk2,
      fun r => Or.inr (hk3 r)⟩)
  · exact Or.inl ⟨t2, t3, ht, ht', Or.inr hrel⟩

/-- Original `itree_wbisim_refl`: weak bisimilarity is reflexive. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_refl" 787]
theorem holWbisim_refl {α ε ρ : Type} (t : HolItree α ε ρ) : HolWbisim t t := by
  have h : ∀ t t' : HolItree α ε ρ, t = t' → HolWbisim t t' := by
    intro t t' heq
    subst heq
    refine holWbisim_coind (R := fun x y => x = y) ?_ t t rfl
    intro x y hxy
    subst hxy
    rcases itree_cases x with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
    · exact Or.inl ⟨v, HolStripTau.ret v, HolStripTau.ret v⟩
    · exact Or.inr (Or.inr ⟨u, u, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨e, g, g, HolStripTau.vis e g, HolStripTau.vis e g,
        fun r => rfl⟩)
  exact h t t rfl

/-- Original `itree_wbisim_sym` (`itreeTauScript.sml:796-804`): weak
    bisimilarity is symmetric.  Coinduction on the reversed relation, with
    `itree_wbisim_cases` on the hypothesis as in HOL. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_sym" 796]
theorem holWbisim_sym {α ε ρ : Type} (t t' : HolItree α ε ρ) :
    HolWbisim t t' → HolWbisim t' t := by
  refine holWbisim_coind (R := fun x y => HolWbisim y x) ?_ t' t
  intro x y hxy
  rcases holWbisim_cases hxy with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ |
    ⟨t2, t3, he1, he2, h3⟩
  · exact Or.inl ⟨r, h2, h1⟩
  · exact Or.inr (Or.inl ⟨e, k', k, h2, h1, fun r => h3 r⟩)
  · exact Or.inr (Or.inr ⟨t3, t2, he2, he1, h3⟩)

/-- Original `itree_strong_bisimulation`: the strong bisimulation, where the
    relation may be weakened by equality at every step. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_strong_bisimulation" 492]
theorem holStrongBisimulation {α ε ρ : Type} (t1 t2 : HolItree α ε ρ) :
    t1 = t2 ↔ ∃ R : HolItree α ε ρ → HolItree α ε ρ → Prop,
      R t1 t2 ∧
      (∀ x t, R (ret x) t → t = ret x) ∧
      (∀ u t, R (tau u) t → ∃ v, t = tau v ∧ (R u v ∨ u = v)) ∧
      (∀ a f t, R (vis a f) t → ∃ g, t = vis a g ∧ ∀ s, R (f s) (g s) ∨ f s = g s) := by
  constructor
  · intro h
    subst h
    refine ⟨fun x y => x = y, rfl, ?_, ?_, ?_⟩
    · intro x t hxt
      exact hxt.symm
    · intro u t hut
      exact ⟨u, hut.symm, Or.inr rfl⟩
    · intro a f t hat
      exact ⟨f, hat.symm, fun s => Or.inr rfl⟩
  · rintro ⟨R, hR, h1, h2, h3⟩
    rw [itree_bisimulation]
    refine ⟨fun x y => R x y ∨ x = y, Or.inl hR, ?_, ?_, ?_⟩
    · intro x t h
      rcases h with h | h
      · exact h1 x t h
      · exact h.symm
    · intro u t h
      rcases h with h | h
      · rcases h2 u t h with ⟨v, hv, hv'⟩
        exact ⟨v, hv, hv'.elim (fun hr => Or.inl hr) (fun he => Or.inr he)⟩
      · subst h
        exact ⟨u, rfl, Or.inr rfl⟩
    · intro a f t h
      rcases h with h | h
      · rcases h3 a f t h with ⟨g, hg, hg'⟩
        exact ⟨g, hg, fun s =>
          (hg' s).elim (fun hr => Or.inl hr) (fun he => Or.inr he)⟩
      · subst h
        exact ⟨f, rfl, fun s => Or.inr rfl⟩

/-! ## `spin`: the ever-silent itree -/

/-- HOL `spin` (`itreeTauScript.sml:1285-1286`): the ever-silent itree. -/
def holSpin {α ε ρ : Type} : HolItree α ε ρ :=
  holUnfold (fun _ => HolItreeNext.tau ()) ()

/-- Original `wbisim_functional_gfp`: the greatest fixed point is weak
    bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_functional_gfp" 770]
theorem holWbisimFunctional_gfp {α ε ρ : Type} :
    (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp =
      holRelToReln (fun t t' => HolWbisim t t') := by
  ext ⟨t, t'⟩
  rfl

/-- Original `itree_el_thm`: the nine path equations of the three constructors. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_el_thm" 454]
theorem itreeElThm {α β γ δ ε ζ η θ ι κ : Type} (r : β)
    (t : HolItree ζ δ ε) (e : η) (g : ζ → HolItree ζ η θ)
    (ns : List (Option ζ)) (a : ζ) :
    ((ret r : HolItree γ α β).rep [] = .ret r) ∧
    ((tau t : HolItree ζ δ ε).rep [] = .silence) ∧
    ((vis e g : HolItree ζ η θ).rep [] = .event e) ∧
    ((ret r : HolItree ζ ι β).rep (none :: ns) = .silence) ∧
    ((tau t : HolItree ζ δ ε).rep (none :: ns) = t.rep ns) ∧
    ((vis e g : HolItree ζ η θ).rep (none :: ns) = .silence) ∧
    ((ret r : HolItree ζ κ β).rep (some a :: ns) = .silence) ∧
    ((tau t : HolItree ζ δ ε).rep (some a :: ns) = .silence) ∧
    ((vis e g : HolItree ζ η θ).rep (some a :: ns) = (g a).rep ns) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Original `spin`: `spin = Tau spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "spin" 1289]
theorem holSpin_eq {α ε ρ : Type} :
    (holSpin (α := α) (ε := ε) (ρ := ρ)) = tau holSpin := by
  apply ext_rep
  funext path
  cases path with
  | nil => rfl
  | cons y rest =>
    cases y with
    | none => rfl
    | some a => rfl

/-- HOL `itree_unfold_spin` (`pan_itreePropsScript.sml:472-478`): a step
    function that maps `Tau u` to the `Tau'` constructor (the `tau` constructor
    of `itree_next`) unfolds `spin` to itself.  Proved through
    `itree_bisimulation` with the one-pair relation
    `{(itree_unfold f spin, spin)}`, as in HOL. -/
@[hol "cakeml/pancake/semantics/pan_itreePropsScript.sml" "itree_unfold_spin" 472]
theorem holUnfold_spin {α ε ρ δ ε' ζ' : Type}
    (f : HolItree α ε ρ → HolItreeNext δ ε' ζ' (HolItree α ε ρ))
    (h : ∀ u, f (tau u) = .tau u) :
    holUnfold f (holSpin (α := α) (ε := ε) (ρ := ρ)) =
      holSpin (α := δ) (ε := ε') (ρ := ζ') := by
  have hstep : f (holSpin (α := α) (ε := ε) (ρ := ρ)) =
      .tau (holSpin (α := α) (ε := ε) (ρ := ρ)) := by
    conv_lhs => rw [holSpin_eq]
    exact h _
  have hU : holUnfold f (holSpin (α := α) (ε := ε) (ρ := ρ)) =
      tau (holUnfold f (holSpin (α := α) (ε := ε) (ρ := ρ))) :=
    holUnfold_tau_spin f _ hstep
  rw [itree_bisimulation]
  refine ⟨fun a b =>
    a = holUnfold f (holSpin (α := α) (ε := ε) (ρ := ρ)) ∧
      b = holSpin (α := δ) (ε := ε') (ρ := ζ'), ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro x t ⟨hx, _⟩
    rw [hU] at hx
    exact absurd hx (itree_distinct.1 x _)
  · rintro u t ⟨hx, ht⟩
    refine ⟨holSpin (α := δ) (ε := ε') (ρ := ζ'), ht.trans holSpin_eq, ?_, rfl⟩
    rw [hU] at hx
    exact (itree_11 (α := δ) (ε := ε') (ρ := ζ')).2.1 u _ |>.mp hx
  · rintro a g t ⟨hx, _⟩
    rw [hU] at hx
    exact absurd hx (itree_distinct.2.2 _ a g).symm

/-- Original `strip_tau_spin`: a tree with no non-silent observation is
    `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_spin" 1297]
theorem holStripTau_spin {α ε ρ : Type} (t : HolItree α ε ρ)
    (h : ∀ t', ¬ HolStripTau t t') : t = holSpin := by
  rw [itree_bisimulation]
  refine ⟨fun x y => (∀ t', ¬ HolStripTau x t') ∧ y = holSpin,
    ⟨h, rfl⟩, ?_, ?_, ?_⟩
  · intro x t' hR
    exact absurd (HolStripTau.ret x) (hR.1 (ret x))
  · intro u t' hR
    refine ⟨holSpin, hR.2.trans holSpin_eq, ?_, rfl⟩
    intro t'' hsu
    exact hR.1 t'' ((holStripTau_tau t'' u).mpr hsu)
  · intro a f t' hR
    exact absurd (HolStripTau.vis a f) (hR.1 (vis a f))

/-- Original `spin_strip_tau`: nothing strips off `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "spin_strip_tau" 1315]
theorem holSpin_strip_tau {α ε ρ : Type} (t : HolItree α ε ρ) :
    ¬ HolStripTau (holSpin (α := α) (ε := ε) (ρ := ρ)) t := by
  intro h
  have aux : ∀ {s t : HolItree α ε ρ}, HolStripTau s t →
      s = (holSpin (α := α) (ε := ε) (ρ := ρ)) → False := by
    intro s t hs
    induction hs with
    | tau h' ih =>
      intro hsp
      apply ih
      exact (itree_11.2.1 _ _).mp (hsp.trans holSpin_eq)
    | vis e k =>
      intro hsp
      exact (itree_distinct.2.2 _ e k).symm (hsp.trans holSpin_eq)
    | ret v =>
      intro hsp
      exact (itree_distinct.1 v _) (hsp.trans holSpin_eq)
  exact aux h rfl

/-- Original `Tau_INJ`: `Tau` is injective. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "Tau_INJ" 1391]
theorem holTau_inj {α ε ρ : Type} :
    Function.Injective (tau : HolItree α ε ρ → HolItree α ε ρ) :=
  fun _ _ h => (itree_11.2.1 _ _).mp h

/-- Original `strip_tau_FUNPOW`: a stripped observation is a `Tau` iterate. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW" 1414]
theorem holStripTau_funpow {α ε ρ : Type} (t1 t2 : HolItree α ε ρ)
    (h : HolStripTau t1 t2) : ∃ n, t1 = (tau^[n]) t2 := by
  induction h with
  | tau h' ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [hn, Function.iterate_succ_apply']⟩
  | vis e k => exact ⟨0, rfl⟩
  | ret v => exact ⟨0, rfl⟩

/-- Original `FUNPOW_Tau_bind`: binding distributes over `Tau` iteration. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_bind" 1493]
theorem holBind_funpow {α ε ρ δ : Type} (n : Nat) (t : HolItree α ε δ)
    (g : δ → HolItree α ε ρ) :
    holBind ((tau^[n]) t) g = (tau^[n]) (holBind t g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', holBind_tau, ih,
      Function.iterate_succ_apply']

/-- Original `spin_bind`: binding `spin` is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "spin_bind" 1538]
theorem holBind_spin {α ε ρ δ : Type} (k : δ → HolItree α ε ρ) :
    holBind (holSpin (α := α) (ε := ε) (ρ := δ)) k =
      (holSpin (α := α) (ε := ε) (ρ := ρ)) := by
  have hstep : holBind (holSpin (α := α) (ε := ε) (ρ := δ)) k =
      tau (holBind holSpin k) := by
    calc holBind holSpin k = holBind (tau holSpin) k :=
          congrArg (fun t => holBind t k) holSpin_eq
      _ = tau (holBind holSpin k) := holBind_tau holSpin k
  rw [itree_bisimulation]
  refine ⟨fun x y => x = holBind holSpin k ∧ y = holSpin, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t hR
    obtain ⟨h1, h2⟩ := hR
    subst h2
    have he : (ret x : HolItree α ε ρ) = tau (ret x) := by
      rw [h1]
      exact hstep
    exact absurd he (itree_distinct.1 x _)
  · intro u t hR
    obtain ⟨h1, h2⟩ := hR
    subst h2
    refine ⟨holSpin, holSpin_eq, ?_, rfl⟩
    exact (itree_11.2.1 u (holBind holSpin k)).mp (h1.trans hstep)
  · intro a f t hR
    obtain ⟨h1, h2⟩ := hR
    subst h2
    exact absurd (h1.trans hstep)
      (itree_distinct.2.2 (holBind holSpin k) a f).symm

/-- Original `spin_FUNPOW_Tau`: any `Tau` iterate of `spin` is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "spin_FUNPOW_Tau" 1550]
theorem holSpin_funpow {α ε ρ : Type} (n : Nat) :
    (holSpin (α := α) (ε := ε) (ρ := ρ)) = (tau^[n]) holSpin := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc (holSpin (α := α) (ε := ε) (ρ := ρ))
        = tau holSpin := holSpin_eq
      _ = tau ((tau^[n]) holSpin) := congrArg tau ih
      _ = (tau^[n + 1]) holSpin := (Function.iterate_succ_apply' tau n holSpin).symm

/-- Original `itree_CASE_elim`: eliminating the case result through a predicate. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_elim" 366]
theorem itreeCase_elim {α ε ρ β : Type} (f : β → Prop) (t : HolItree α ε ρ)
    (fRet : ρ → β) (fTau : HolItree α ε ρ → β)
    (fVis : ε → (α → HolItree α ε ρ) → β) :
    f (itreeCase t fRet fTau fVis) ↔
      (∃ r, t = ret r ∧ f (fRet r)) ∨
      (∃ u, t = tau u ∧ f (fTau u)) ∨
      ∃ a g, t = vis a g ∧ f (fVis a g) := by
  rcases itree_cases t with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
  · rw [itreeCase_ret]
    constructor
    · intro h
      exact Or.inl ⟨r, rfl, h⟩
    · rintro (⟨r', hr, h⟩ | ⟨u', hu, _⟩ | ⟨a', g', ha, _⟩)
      · obtain rfl := (ret_inj r r').mp hr
        exact h
      · exact absurd hu (itree_distinct.1 r u')
      · exact absurd ha (itree_distinct.2.1 r a' g')
  · rw [itreeCase_tau]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨u, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨u', hu, h⟩ | ⟨a', g', ha, _⟩)
      · exact absurd hr.symm (itree_distinct.1 r' u)
      · obtain rfl := (tau_inj u u').mp hu
        exact h
      · exact absurd ha (itree_distinct.2.2 u a' g')
  · rw [itreeCase_vis]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨a, g, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨u', hu, _⟩ | ⟨a', g', ha, h⟩)
      · exact absurd hr.symm (itree_distinct.2.1 r' a g)
      · exact absurd hu.symm (itree_distinct.2.2 u' a g)
      · obtain ⟨rfl, rfl⟩ := (vis_inj a g a' g').mp ha
        exact h

/-- Original `itree_CASE_cong`: the case congruence. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_CASE_cong" 512]
theorem itreeCase_cong {α ε ρ β : Type} (M M' : HolItree α ε ρ)
    (fRet : ρ → β) (fTau : HolItree α ε ρ → β)
    (fVis : ε → (α → HolItree α ε ρ) → β)
    (fRet' : ρ → β) (fTau' : HolItree α ε ρ → β)
    (fVis' : ε → (α → HolItree α ε ρ) → β)
    (h : M = M' ∧ (∀ x, M' = ret x → fRet x = fRet' x) ∧
      (∀ t, M' = tau t → fTau t = fTau' t) ∧
      (∀ a g, M' = vis a g → fVis a g = fVis' a g)) :
    itreeCase M fRet fTau fVis = itreeCase M' fRet' fTau' fVis' := by
  rcases h with ⟨hMM, hRet, hTau, hVis⟩
  subst M
  rcases itree_cases M' with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
  · rw [itreeCase_ret, itreeCase_ret]
    exact hRet r rfl
  · rw [itreeCase_tau, itreeCase_tau]
    exact hTau u rfl
  · rw [itreeCase_vis, itreeCase_vis]
    exact hVis a g rfl

/-- Original `itree_loop_def`: loop is iteration on the sum answer. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_loop_def" 688]
def holLoop {α β γ δ ε : Type} (body : δ ⊕ ε → HolItree α β (δ ⊕ γ))
    (seed : ε) : HolItree α β γ :=
  holIter (fun x : δ ⊕ ε =>
    holBind (body x) (fun cb : δ ⊕ γ =>
      match cb with
      | .inl c => ret (.inl (Sum.inl c))
      | .inr b => ret (.inr b))) (.inr seed)

/-- Original `wbisim_functional_mono`: the functional is monotone. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_functional_mono" 756]
theorem holWbisimFunctional_mono {α ε ρ : Type} :
    Monotone (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) :=
  holWbisimFunctional.monotone'

/-- Original `wbisim_functional_cancel`: monotonicity at subsets. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_functional_cancel" 763]
theorem holWbisimFunctional_cancel {α ε ρ : Type}
    {X Y : Set (HolItree α ε ρ × HolItree α ε ρ)} (h : X ⊆ Y) :
    holWbisimFunctional X ⊆ holWbisimFunctional Y :=
  holWbisimFunctional.monotone' h

/-- `Tau`/`Tau` lifting of weak bisimilarity (the tau rule of the coinductive
    relation, not a separate HOL declaration). -/
theorem holWbisim_tau_tau {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolWbisim t t') : HolWbisim (tau t) (tau t') := by
  rw [HolWbisim, HolWbisimSet, ← OrderHom.map_gfp]
  exact Or.inr (Or.inr ⟨t, t', rfl, h⟩)

/-- Original `itree_wbisim_tau_eq`: `Tau t` is weakly bisimilar to `t`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eq" 807]
theorem holWbisim_tau_eq {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolWbisim (tau t) t := by
  refine holWbisim_coind (R := fun x y => x = tau y ∨ x = y) ?_ (tau t) t (Or.inl rfl)
  intro x y hxy
  rcases hxy with hxy | hxy
  · subst x
    rcases itree_cases y with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
    · exact Or.inl ⟨v, HolStripTau.tau (HolStripTau.ret v), HolStripTau.ret v⟩
    · exact Or.inr (Or.inr ⟨tau u, u, rfl, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨a, g, g, HolStripTau.tau (HolStripTau.vis a g),
        HolStripTau.vis a g, fun r => Or.inr rfl⟩)
  · subst x
    rcases itree_cases y with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨a, g, rfl⟩
    · exact Or.inl ⟨v, HolStripTau.ret v, HolStripTau.ret v⟩
    · exact Or.inr (Or.inr ⟨u, u, rfl, rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨a, g, g, HolStripTau.vis a g, HolStripTau.vis a g,
        fun r => Or.inr rfl⟩)

/-- Original `itree_wbisim_strong_coind`: strong coinduction with recursive
    queries allowed to fall back to weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strong_coind" 815]
theorem holWbisim_strong_coind {α ε ρ : Type}
    (R : HolItree α ε ρ → HolItree α ε ρ → Prop)
    (hR : ∀ t t', R t t' →
      (∃ t2 t3, t = tau t2 ∧ t' = tau t3 ∧ (R t2 t3 ∨ HolWbisim t2 t3)) ∨
      (∃ (e : ε) (k k' : α → HolItree α ε ρ),
        HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
          ∀ r, R (k r) (k' r) ∨ HolWbisim (k r) (k' r)) ∨
      ∃ r, HolStripTau t (ret r) ∧ HolStripTau t' (ret r)) :
    ∀ t t', R t t' → HolWbisim t t' := by
  intro t t' htt'
  refine holWbisim_coind (R := fun x y => R x y ∨ HolWbisim x y) ?_ t t' (Or.inl htt')
  intro x y hxy
  rcases hxy with hxy | hxy
  · rcases hR x y hxy with ⟨t2, t3, h1, h2, h3⟩ |
      ⟨e, k, k', h1, h2, h3⟩ | ⟨r, h1, h2⟩
    · exact Or.inr (Or.inr ⟨t2, t3, h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, h3⟩)
    · exact Or.inl ⟨r, h1, h2⟩
  · rcases holWbisim_cases hxy with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ |
      ⟨t2, t3, h1, h2, h3⟩
    · exact Or.inl ⟨r, h1, h2⟩
    · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, fun r => Or.inr (h3 r)⟩)
    · exact Or.inr (Or.inr ⟨t2, t3, h1, h2, Or.inr h3⟩)

/-- Original `itree_wbisim_vis`: `Vis` respects weak bisimilarity of its
    continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_vis" 888]
theorem holWbisim_vis {α ε ρ : Type} (e : ε) (k1 k2 : α → HolItree α ε ρ)
    (h : ∀ r, HolWbisim (k1 r) (k2 r)) :
    HolWbisim (vis e k1) (vis e k2) := by
  refine holWbisim_strong_coind
    (R := fun x y => ∃ (e : ε) (k1 k2 : α → HolItree α ε ρ),
      x = vis e k1 ∧ y = vis e k2 ∧ ∀ r, HolWbisim (k1 r) (k2 r))
    ?_ (vis e k1) (vis e k2) ⟨e, k1, k2, rfl, rfl, h⟩
  intro x y hxy
  rcases hxy with ⟨e', k1', k2', rfl, rfl, hk⟩
  exact Or.inr (Or.inl ⟨e', k1', k2', HolStripTau.vis e' k1',
    HolStripTau.vis e' k2', fun r => Or.inr (hk r)⟩)

/-- Original `itree_wbisim_vis_vis`: visible events match exactly. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_vis_vis" 894]
theorem holWbisim_vis_vis {α ε ρ : Type} (a : ε) (g : α → HolItree α ε ρ)
    (a' : ε) (g' : α → HolItree α ε ρ) :
    HolWbisim (vis a g) (vis a' g') ↔
      a = a' ∧ ∀ r, HolWbisim (g r) (g' r) := by
  constructor
  · intro h
    rcases holWbisim_cases h with ⟨r, h1, _⟩ | ⟨e, k, k', h1, h2, h3⟩ |
      ⟨t2, t3, h1, _⟩
    · exact absurd h1 (holStripTau_vis_ret r a g)
    · obtain ⟨hae, hgk⟩ := (holStripTau_simps3 a g e k).mp h1
      obtain ⟨ha'e, hg'k'⟩ := (holStripTau_simps3 a' g' e k').mp h2
      refine ⟨hae.trans ha'e.symm, ?_⟩
      rw [hgk, hg'k']
      exact h3
    · exact absurd h1 (itree_distinct.2.2 t2 a g).symm
  · rintro ⟨rfl, h⟩
    exact holWbisim_vis a g g' h

/-- Original `itree_wbisim_tau`: stripping a leading `Tau` preserves weak
    bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau" 905]
theorem holWbisim_tau {α ε ρ : Type} (t t' : HolItree α ε ρ)
    (h : HolWbisim (tau t) t') : HolWbisim t t' := by
  refine holWbisim_strong_coind (R := fun x y => HolWbisim (tau x) y) ?_ t t' h
  intro x y hxy
  rcases holWbisim_cases hxy with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ |
    ⟨t2, t3, h1, h2, h3⟩
  · exact Or.inr (Or.inr ⟨r, holStripTau_tau_inv h1 rfl, h2⟩)
  · exact Or.inr (Or.inl ⟨e, k, k', holStripTau_tau_inv h1 rfl, h2,
      fun r => Or.inr (h3 r)⟩)
  · have hx : x = t2 := (tau_inj x t2).mp h1
    subst hx
    rcases holWbisim_cases h3 with ⟨r, hr1, hr2⟩ | ⟨e, k, k', hk1, hk2, hk3⟩ |
      ⟨u, v, hu, hv, huv⟩
    · refine Or.inr (Or.inr ⟨r, hr1, ?_⟩)
      rw [h2]
      exact HolStripTau.tau hr2
    · refine Or.inr (Or.inl ⟨e, k, k', hk1, ?_, ?_⟩)
      · rw [h2]
        exact HolStripTau.tau hk2
      · intro r
        exact Or.inr (hk3 r)
    · exact Or.inl ⟨u, tau v, hu, by rw [h2, hv],
        Or.inl (holWbisim_tau_tau huv)⟩

/-- Original `itree_bind_ret_inv`: a bind returning `Ret` must start from a
    `Ret`, and the continuation returns the same value. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_ret_inv" 986]
theorem holBind_ret_inv {α ε ρ δ : Type} (t : HolItree α ε δ)
    (k : δ → HolItree α ε ρ) (r : ρ)
    (h : holBind t k = ret r) :
    ∃ r', t = ret r' ∧ k r' = ret r := by
  rcases itree_cases t with ⟨r', rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
  · rw [holBind_ret] at h
    exact ⟨r', rfl, h⟩
  · rw [holBind_tau] at h
    exact absurd h ((itree_distinct.1 r _).symm)
  · rw [holBind_vis] at h
    exact absurd h ((itree_distinct.2.1 r e _).symm)

/-- Original `itree_wbisim_strip_tau`: stripping a lead from the left keeps
    weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau" 930]
theorem holWbisim_strip_tau {α ε ρ : Type} (t t' t'' : HolItree α ε ρ)
    (h : HolWbisim t t' ∧ HolStripTau t t'') : HolWbisim t'' t' := by
  have aux : ∀ {u v : HolItree α ε ρ}, HolStripTau u v →
      ∀ w : HolItree α ε ρ, HolWbisim u w → HolWbisim v w := by
    intro u v hs
    induction hs with
    | tau h' ih =>
      intro w hw
      exact ih w (holWbisim_tau _ _ hw)
    | vis e k =>
      intro w hw
      exact hw
    | ret v =>
      intro w hw
      exact hw
  exact aux h.2 t' h.1

/-- Original `itree_wbisim_strip_tau_sym`: stripping from the right. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_sym" 938]
theorem holWbisim_strip_tau_sym {α ε ρ : Type} (t t' t'' : HolItree α ε ρ)
    (h : HolWbisim t t' ∧ HolStripTau t' t'') : HolWbisim t t'' := by
  rcases h with ⟨h1, h2⟩
  have hsym : HolWbisim t' t := holWbisim_sym t t' h1
  have h3 : HolWbisim t'' t := holWbisim_strip_tau t' t t'' ⟨hsym, h2⟩
  exact holWbisim_sym t'' t h3

/-- Original `itree_wbisim_strip_tau_Ret`: a stripped return matches. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_Ret" 944]
theorem holWbisim_strip_tau_Ret {α ε ρ : Type} (t t' : HolItree α ε ρ) (v : ρ)
    (h : HolWbisim t t' ∧ HolStripTau t (ret v)) : HolStripTau t' (ret v) := by
  have aux : ∀ {u w : HolItree α ε ρ}, HolStripTau u w →
      ∀ (v : ρ) (t' : HolItree α ε ρ),
        w = ret v → HolWbisim u t' → HolStripTau t' (ret v) := by
    intro u w hs
    induction hs with
    | tau h' ih =>
      intro v t' he hw
      exact ih v t' he (holWbisim_tau _ _ hw)
    | vis e k =>
      intro v t' he _hw
      exact absurd he (itree_distinct.2.1 v e k).symm
    | ret v0 =>
      intro v t' he hw
      have hv : v0 = v := (ret_inj v0 v).mp he
      subst v0
      rcases holWbisim_cases hw with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, _⟩ |
        ⟨t2, t3, h1, _⟩
      · have hvr : v = r := (holStripTau_simps2 v r).mp h1
        subst hvr
        exact h2
      · exact absurd h1 (holStripTau_ret_vis v e k)
      · exact absurd h1 (itree_distinct.1 v t2)
  exact aux h.2 v t' rfl h.1

/-- Original `itree_wbisim_strip_tau_Vis`: a stripped visible event matches,
    with weakly bisimilar continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_Vis" 953]
theorem holWbisim_strip_tau_Vis {α ε ρ : Type} (t t' : HolItree α ε ρ) (e : ε)
    (k : α → HolItree α ε ρ)
    (h : HolWbisim t t' ∧ HolStripTau t (vis e k)) :
    ∃ k', HolStripTau t' (vis e k') ∧ ∀ r, HolWbisim (k r) (k' r) := by
  have aux : ∀ {u w : HolItree α ε ρ}, HolStripTau u w →
      ∀ (e : ε) (k : α → HolItree α ε ρ) (t' : HolItree α ε ρ),
        w = vis e k → HolWbisim u t' →
        ∃ k', HolStripTau t' (vis e k') ∧ ∀ r, HolWbisim (k r) (k' r) := by
    intro u w hs
    induction hs with
    | tau h' ih =>
      intro e k t' he hw
      exact ih e k t' he (holWbisim_tau _ _ hw)
    | vis e0 k0 =>
      intro e k t' he hw
      obtain ⟨h_e0e, h_k0k⟩ := (vis_inj e0 k0 e k).mp he
      rcases holWbisim_cases hw with ⟨r, h1, _⟩ | ⟨e2, k1, k2, h1, h2, h3⟩ |
        ⟨t2, t3, h1, _⟩
      · exact absurd h1 (holStripTau_vis_ret r e0 k0)
      · obtain ⟨h_e0e2, h_k0k1⟩ := (holStripTau_simps3 e0 k0 e2 k1).mp h1
        refine ⟨k2, ?_, ?_⟩
        · have hee2 : e = e2 := h_e0e.symm.trans h_e0e2
          rw [hee2]
          exact h2
        · intro r
          have hkk1 : k = k1 := h_k0k.symm.trans h_k0k1
          rw [hkk1]
          exact h3 r
      · exact absurd h1 (itree_distinct.2.2 t2 e0 k0).symm
    | ret v0 =>
      intro e k t' he _hw
      exact absurd he (itree_distinct.2.1 v0 e k)
  exact aux h.2 e k t' rfl h.1

/-- Original `itree_wbisim_trans`: weak bisimilarity is transitive. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_trans" 965]
theorem holWbisim_trans {α ε ρ : Type} (t t' t'' : HolItree α ε ρ)
    (h : HolWbisim t t' ∧ HolWbisim t' t'') : HolWbisim t t'' := by
  rcases h with ⟨h1, h2⟩
  refine holWbisim_strong_coind
    (R := fun x z => ∃ y, HolWbisim x y ∧ HolWbisim y z) ?_ t t'' ⟨t', h1, h2⟩
  intro x z hxz
  rcases hxz with ⟨y, hxy, hyz⟩
  rcases holWbisim_cases hxy with ⟨r, hx1, hy1⟩ | ⟨e, kx, ky, hx1, hy1, hcont⟩ |
    ⟨x2, y2, hx1, hy1, hcont⟩
  · have hz1 : HolStripTau z (ret r) := holWbisim_strip_tau_Ret y z r ⟨hyz, hy1⟩
    exact Or.inr (Or.inr ⟨r, hx1, hz1⟩)
  · obtain ⟨kz, hz1, hkz⟩ := holWbisim_strip_tau_Vis y z e ky ⟨hyz, hy1⟩
    exact Or.inr (Or.inl ⟨e, kx, kz, hx1, hz1, fun r => Or.inl ⟨ky r, hcont r, hkz r⟩⟩)
  · have hyz' : HolWbisim (tau y2) z := by
      rw [← hy1]
      exact hyz
    rcases holWbisim_cases hyz' with ⟨r, hz1, hz2⟩ | ⟨e, ky, kz, hy2, hz1, hk⟩ |
      ⟨y3, z2, hy3, hz1, hcont2⟩
    · have hy2r : HolStripTau y2 (ret r) := holStripTau_tau_inv hz1 rfl
      have hx2r : HolStripTau x2 (ret r) :=
        holWbisim_strip_tau_Ret y2 x2 r ⟨holWbisim_sym x2 y2 hcont, hy2r⟩
      refine Or.inr (Or.inr ⟨r, ?_, hz2⟩)
      rw [hx1]
      exact HolStripTau.tau hx2r
    · have hy2v : HolStripTau y2 (vis e ky) := holStripTau_tau_inv hy2 rfl
      obtain ⟨kx, hx2v, hkyx⟩ :=
        holWbisim_strip_tau_Vis y2 x2 e ky
          ⟨holWbisim_sym x2 y2 hcont, hy2v⟩
      refine Or.inr (Or.inl ⟨e, kx, kz, ?_, hz1, fun r => ?_⟩)
      · rw [hx1]
        exact HolStripTau.tau hx2v
      · exact Or.inl ⟨ky r, holWbisim_sym (ky r) (kx r) (hkyx r), hk r⟩
    · have hy_eq : y2 = y3 := (tau_inj y2 y3).mp hy3
      refine Or.inl ⟨x2, z2, hx1, hz1, Or.inl ⟨y2, hcont, ?_⟩⟩
      rw [hy_eq]
      exact hcont2

private theorem holWbisim_tau_left {α ε ρ : Type} {t t' : HolItree α ε ρ}
    (h : HolWbisim t t') : HolWbisim (tau t) t' :=
  holWbisim_trans (tau t) t t' ⟨holWbisim_tau_eq t, h⟩

/-- HOL `itree_wbisim_tau_eqn0` (`itreeTauScript.sml:915`, `[local]`): a
    leading `Tau` on the left can be dropped under weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eqn0" 915]
theorem holWbisim_tau_eqn0 {α ε ρ : Type} (t t' : HolItree α ε ρ)
    (h : ∃ t0 : HolItree α ε ρ, t = tau t0 ∧ HolWbisim t0 t') :
    HolWbisim t t' := by
  rcases h with ⟨t0, rfl, ht0⟩
  exact holWbisim_tau_left ht0

/-- Original `itree_wbisim_tau_eqn`: a leading `Tau` can be dropped on either
    side of weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_tau_eqn" 923]
theorem holWbisim_tau_eqn {α ε ρ : Type} (t1 t2 : HolItree α ε ρ) :
    (HolWbisim (tau t1) t2 ↔ HolWbisim t1 t2) ∧
    (HolWbisim t1 (tau t2) ↔ HolWbisim t1 t2) := by
  constructor
  · constructor
    · exact holWbisim_tau t1 t2
    · intro h
      exact holWbisim_tau_left h
  · constructor
    · intro h
      have h' : HolWbisim t2 t1 := holWbisim_tau t2 t1 (holWbisim_sym t1 (tau t2) h)
      exact holWbisim_sym t2 t1 h'
    · intro h
      apply holWbisim_sym
      apply holWbisim_tau_left
      exact holWbisim_sym t1 t2 h

/-- Original `itree_bind_strip_tau_wbisim`: stripping before binding preserves
    weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_strip_tau_wbisim" 993]
theorem holBind_strip_tau_wbisim {α ε ρ δ : Type}
    (u u' : HolItree α ε ρ) (k : ρ → HolItree α ε δ)
    (h : HolStripTau u u') :
    HolWbisim (holBind u k) (holBind u' k) := by
  have aux : ∀ {v w : HolItree α ε ρ}, HolStripTau v w →
      ∀ (k : ρ → HolItree α ε δ), HolWbisim (holBind v k) (holBind w k) := by
    intro v w hs
    induction hs with
    | tau h' ih =>
      intro k
      rw [holBind_tau]
      exact holWbisim_tau_left (ih k)
    | vis e cont =>
      intro k
      rw [holBind_vis]
      exact holWbisim_refl _
    | ret v0 =>
      intro k
      rw [holBind_ret]
      exact holWbisim_refl _
  exact aux h k

/-- Original `itree_bind_vis_strip_tau`: a visible stripped observation maps
    through a bind to the bound continuation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_vis_strip_tau" 1001]
theorem holBind_vis_strip_tau {α ε ρ δ : Type} (u : HolItree α ε ρ)
    (k : ρ → HolItree α ε δ) (k' : α → HolItree α ε ρ) (e : ε)
    (h : HolStripTau u (vis e k')) :
    HolStripTau (holBind u k) (vis e (fun x => holBind (k' x) k)) := by
  have aux : ∀ {v w : HolItree α ε ρ}, HolStripTau v w →
      ∀ (k : ρ → HolItree α ε δ) (e : ε) (k' : α → HolItree α ε ρ),
        w = vis e k' →
        HolStripTau (holBind v k) (vis e (fun x => holBind (k' x) k)) := by
    intro v w hs
    induction hs with
    | tau h' ih =>
      intro k e k' he
      rw [holBind_tau]
      exact HolStripTau.tau (ih k e k' he)
    | vis e0 cont =>
      intro k e k' he
      obtain ⟨h_e0e, h_cont⟩ := (vis_inj e0 cont e k').mp he
      rw [holBind_vis]
      rw [h_e0e, h_cont]
      exact HolStripTau.vis e (fun x => holBind (k' x) k)
    | ret v0 =>
      intro k e k' he
      exact absurd he (itree_distinct.2.1 v0 e k')
  exact aux h k e k' rfl

/-- HOL `itree_bind_vis_tau_wbisim` (`itreeTauScript.sml:1012`, `[local]`):
    a visible tree weakly bisimilar to a `Tau` binds to a common visible
    stripped observation with related continuations. Proof length: HOL 6
    lines; Lean 20 body lines (about 3.3x), because the `holWbisim_cases`
    disjuncts, stripping inversion and bind equations are explicit (disclosed
    here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_vis_tau_wbisim" 1012]
theorem holBind_vis_tau_wbisim {α ε δ ρ : Type}
    (a : ε) (g : α → HolItree α ε δ) (u : HolItree α ε δ)
    (k : δ → HolItree α ε ρ) (h : HolWbisim (vis a g) (tau u)) :
    ∃ (e : ε) (k' k'' : α → HolItree α ε ρ),
      HolStripTau (holBind (vis a g) k) (vis e k') ∧
      HolStripTau (holBind (tau u) k) (vis e k'') ∧
      ∀ r : α, (∃ t1 t2 : HolItree α ε δ,
        HolWbisim t1 t2 ∧ k' r = holBind t1 k ∧ k'' r = holBind t2 k) ∨
        HolWbisim (k' r) (k'' r) := by
  rcases holWbisim_cases h with ⟨r, hr1, _⟩ |
    ⟨e, k1, k2, hvis, htau, hrel⟩ | ⟨t2, t3, ht, _, _⟩
  · exact absurd hr1 (holStripTau_vis_ret r a g)
  · have hvisEq : vis e k1 = vis a g := holStripTau_vis_inv hvis rfl
    obtain ⟨hea, hkg⟩ := (vis_inj e k1 a g).mp hvisEq
    subst e
    subst k1
    have hu : HolStripTau u (vis a k2) := holStripTau_tau_inv htau rfl
    have hbind1 : HolStripTau (holBind (vis a g) k)
        (vis a (fun x => holBind (g x) k)) :=
      holBind_vis_strip_tau (vis a g) k g a hvis
    have hbind2 : HolStripTau (holBind (tau u) k)
        (vis a (fun x => holBind (k2 x) k)) := by
      rw [holBind_tau]
      exact HolStripTau.tau (holBind_vis_strip_tau u k k2 a hu)
    refine ⟨a, (fun x => holBind (g x) k),
      (fun x => holBind (k2 x) k), hbind1, hbind2, ?_⟩
    intro r
    exact Or.inl ⟨g r, k2 r, hrel r, rfl, rfl⟩
  · exact absurd ht (itree_distinct.2.2 t2 a g).symm

/-- Original `itree_bind_resp_k_wbisim`: binding respects weak bisimilar
    continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_k_wbisim" 1061]
theorem holBind_resp_k_wbisim {α ε ρ δ : Type} (t : HolItree α ε ρ)
    (k1 k2 : ρ → HolItree α ε δ)
    (h : ∀ r, HolWbisim (k1 r) (k2 r)) :
    HolWbisim (holBind t k1) (holBind t k2) := by
  refine holWbisim_strong_coind
    (R := fun x y => ∃ s, x = holBind s k1 ∧ y = holBind s k2)
    ?_ (holBind t k1) (holBind t k2) ⟨t, rfl, rfl⟩
  intro x y hxy
  rcases hxy with ⟨s, rfl, rfl⟩
  rcases itree_cases s with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
  · rw [holBind_ret, holBind_ret]
    rcases holWbisim_cases (h r) with ⟨v, h1, h2⟩ | ⟨e, kk1, kk2, h1, h2, h3⟩ |
      ⟨t2, t3, h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨v, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨e, kk1, kk2, h1, h2, fun r => Or.inr (h3 r)⟩)
    · exact Or.inl ⟨t2, t3, h1, h2, Or.inr h3⟩
  · rw [holBind_tau, holBind_tau]
    exact Or.inl ⟨holBind u k1, holBind u k2, rfl, rfl,
      Or.inl ⟨u, rfl, rfl⟩⟩
  · rw [holBind_vis, holBind_vis]
    refine Or.inr (Or.inl ⟨e, (fun r => holBind (g r) k1),
      (fun r => holBind (g r) k2), HolStripTau.vis e _, HolStripTau.vis e _, ?_⟩)
    intro r
    exact Or.inl ⟨g r, rfl, rfl⟩

private theorem holTauIterate_inj {α ε ρ : Type} (n : Nat)
    {t t' : HolItree α ε ρ} (h : (tau^[n]) t = (tau^[n]) t') : t = t' := by
  induction n generalizing t t' with
  | zero =>
    simpa only [Function.iterate_zero_apply] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih ((tau_inj _ _).mp h)

/-- Original `FUNPOW_Tau_neq`: a Tau iterate of a visible event is never a
    return, and conversely. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_neq" 1397]
theorem holFunpow_tau_neq {α ε ρ : Type} (x : ρ) (n : Nat) (a : ε)
    (g : α → HolItree α ε ρ) :
    (ret x : HolItree α ε ρ) ≠ (tau^[n]) (vis a g) ∧
      vis a g ≠ (tau^[n]) (ret x) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply]
    exact ⟨itree_distinct.2.1 x a g, (itree_distinct.2.1 x a g).symm⟩
  | succ n ih =>
    constructor
    · rw [Function.iterate_succ_apply']
      exact itree_distinct.1 x _
    · rw [Function.iterate_succ_apply']
      exact (itree_distinct.2.2 _ a g).symm

/-- Original `FUNPOW_Tau_neq2`: iterates of a return and a visible event never
    coincide. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_neq2" 1405]
theorem holFunpow_tau_neq2 {α ε ρ : Type} (n' : Nat) (x : ρ) (n : Nat)
    (a : ε) (g : α → HolItree α ε ρ) :
    (tau^[n']) (ret x : HolItree α ε ρ) ≠ (tau^[n]) (vis a g) := by
  intro heq
  by_cases hlt : n' < n
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hdpos : d ≠ 0 := by
      intro h0
      exact hlt.ne (by omega)
    cases d with
    | zero => exact hdpos rfl
    | succ d' =>
      rw [hd, Function.iterate_add_apply] at heq
      rw [Function.iterate_succ_apply'] at heq
      have hret : (ret x : HolItree α ε ρ) =
          tau ((tau^[d']) (vis a g)) := holTauIterate_inj n' heq
      exact absurd hret (itree_distinct.1 x _)
  · by_cases heqnm : n' = n
    · subst n'
      have hret : (ret x : HolItree α ε ρ) = vis a g :=
        holTauIterate_inj n heq
      exact absurd hret (itree_distinct.2.1 x a g)
    · exfalso
      have hle : n ≤ n' := Nat.le_of_not_lt hlt
      have hlt2 : n < n' := Nat.lt_of_le_of_ne hle (Ne.symm heqnm)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt2.le
      have hdpos : d ≠ 0 := by
        intro h0
        exact hlt2.ne (by omega)
      cases d with
      | zero => exact hdpos rfl
      | succ d' =>
        rw [hd] at heq
        rw [Function.iterate_add_apply] at heq
        rw [Function.iterate_succ_apply'] at heq
        have hvis : vis a g = tau ((tau^[d']) (ret x)) :=
          (holTauIterate_inj n heq).symm
        exact absurd hvis (itree_distinct.2.2 _ a g).symm

/-- Original `FUNPOW_Tau_wbisim`: a Tau iterate is weakly bisimilar to its
    seed. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_wbisim" 1428]
theorem holWbisim_funpow {α ε ρ : Type} (n : Nat) (x : HolItree α ε ρ) :
    HolWbisim ((tau^[n]) x) x := by
  induction n with
  | zero => exact holWbisim_refl x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact holWbisim_tau_left ih

/-- Original `FUNPOW_Tau_wbisim_intro`: Tau iteration respects weak
    bisimilarity on both sides with independent counts. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_wbisim_intro" 1435]
theorem holWbisim_funpow_intro {α ε ρ : Type} (x y : HolItree α ε ρ)
    (n n' : Nat) (h : HolWbisim x y) :
    HolWbisim ((tau^[n]) x) ((tau^[n']) y) := by
  have h1 : HolWbisim ((tau^[n]) x) x := holWbisim_funpow n x
  have h2 : HolWbisim ((tau^[n']) y) y := holWbisim_funpow n' y
  exact holWbisim_trans _ _ _ ⟨holWbisim_trans _ _ _ ⟨h1, h⟩,
    holWbisim_sym _ _ h2⟩

/-- Original `strip_tau_vis_wbisim`: matching stripped visible events with
    bisimilar continuations are weakly bisimilar. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_vis_wbisim" 1442]
theorem holStripTauVisWbisim {α ε ρ : Type} (e : ε)
    (k k' : α → HolItree α ε ρ) (t t' : HolItree α ε ρ)
    (h : HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
      ∀ r, HolWbisim (k r) (k' r)) : HolWbisim t t' := by
  rcases h with ⟨h1, h2, hk⟩
  obtain ⟨n, hn⟩ := holStripTau_funpow t (vis e k) h1
  obtain ⟨n', hn'⟩ := holStripTau_funpow t' (vis e k') h2
  rw [hn, hn']
  exact holWbisim_funpow_intro (vis e k) (vis e k') n n'
    (holWbisim_vis e k k' hk)

/-- Original `itree_wbisim_Ret_FUNPOW`: a tree weakly bisimilar to a return is
    a Tau iterate of that return. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_Ret_FUNPOW" 1454]
theorem holWbisim_ret_funpow {α ε ρ : Type} (t : HolItree α ε ρ) (x : ρ)
    (h : HolWbisim t (ret x)) : ∃ n, t = (tau^[n]) (ret x) := by
  rcases holWbisim_cases h with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, _⟩ |
    ⟨t2, t3, h1, h2, _⟩
  · have hxr : x = r := (holStripTau_simps2 x r).mp h2
    subst x
    exact holStripTau_funpow t (ret r) h1
  · exact absurd h2 (holStripTau_ret_vis x e k')
  · exact absurd h2 (itree_distinct.1 x t3)

/-- Original `FUNPOW_Tau_imp_wbisim`: a Tau iterate of `t'` is weakly
    bisimilar to `t'`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_imp_wbisim" 1461]
theorem holFunpowImpWbisim {α ε ρ : Type} (t : HolItree α ε ρ) (n : Nat)
    (t' : HolItree α ε ρ) (h : t = (tau^[n]) t') : HolWbisim t t' := by
  subst t
  exact holWbisim_funpow n t'

/-- Original `itree_wbisim_Vis_FUNPOW`: a tree weakly bisimilar to a visible
    event is a Tau iterate of a visible event with bisimilar continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_Vis_FUNPOW" 1470]
theorem holWbisim_vis_funpow {α ε ρ : Type} (t : HolItree α ε ρ) (a : ε)
    (g : α → HolItree α ε ρ) (h : HolWbisim t (vis a g)) :
    ∃ (n : Nat) (k : α → HolItree α ε ρ),
      t = (tau^[n]) (vis a k) ∧ ∀ r, HolWbisim (k r) (g r) := by
  rcases holWbisim_cases h with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ |
    ⟨t2, t3, h1, h2, _⟩
  · exact absurd h2 (holStripTau_vis_ret r a g)
  · obtain ⟨hae, hgk⟩ := (holStripTau_simps3 a g e k').mp h2
    obtain ⟨n, hn⟩ := holStripTau_funpow t (vis e k) h1
    refine ⟨n, k, ?_, ?_⟩
    · rw [hae]
      exact hn
    · intro r
      have hkg : g = k' := hgk
      rw [hkg]
      exact h3 r
  · exact absurd h2 (itree_distinct.2.2 t3 a g).symm

/-- Original `wbisim_FUNPOW_Tau`: a Tau iterate can be added or removed on
    either side of weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_FUNPOW_Tau" 1479]
theorem holWbisim_funpow_tau {α ε ρ : Type} (t : HolItree α ε ρ) (n : Nat)
    (ht : HolItree α ε ρ) :
    (HolWbisim t ((tau^[n]) ht) ↔ HolWbisim t ht) ∧
    (HolWbisim ((tau^[n]) ht) t ↔ HolWbisim ht t) := by
  constructor
  · constructor
    · intro h
      exact holWbisim_trans t ((tau^[n]) ht) ht ⟨h, holWbisim_funpow n ht⟩
    · intro h
      exact holWbisim_trans t ht ((tau^[n]) ht)
        ⟨h, holWbisim_sym ((tau^[n]) ht) ht (holWbisim_funpow n ht)⟩
  · constructor
    · intro h
      exact holWbisim_trans ht ((tau^[n]) ht) t
        ⟨holWbisim_sym ((tau^[n]) ht) ht (holWbisim_funpow n ht), h⟩
    · intro h
      exact holWbisim_trans ((tau^[n]) ht) ht t ⟨holWbisim_funpow n ht, h⟩

/-- Original `strip_tau_FUNPOW_cancel`: iterating Tau on a tree that is not
    itself a Tau yields a stripped tree. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW_cancel" 1501]
theorem holStripTau_funpow_cancel {α ε ρ : Type} (t : HolItree α ε ρ) (n : Nat)
    (h : ∀ u, t ≠ tau u) : HolStripTau ((tau^[n]) t) t := by
  induction n with
  | zero =>
    rcases itree_cases t with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨e, k, rfl⟩
    · exact HolStripTau.ret v
    · exact absurd rfl (h u)
    · exact HolStripTau.vis e k
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact HolStripTau.tau ih

private theorem holIterate_succ_of_pos {α : Type} (f : α → α) (x : α)
    {d : Nat} (hd : 0 < d) : (f^[d]) x = f ((f^[d - 1]) x) := by
  cases d with
  | zero => omega
  | succ d' =>
    simpa only [Nat.succ_sub_one] using (Function.iterate_succ_apply' f d' x)

/-- Original `FUNPOW_Tau_Vis_eq`: equal Tau iterates of visible events have
    equal counts, events and continuations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_Vis_eq" 1510]
theorem holFunpow_tau_vis_eq {α ε ρ : Type} (n : Nat) (a : ε)
    (g : α → HolItree α ε ρ) (m : Nat) (e : ε)
    (k : α → HolItree α ε ρ)
    (heq : (tau^[n]) (vis a g : HolItree α ε ρ) = (tau^[m]) (vis e k)) :
    n = m ∧ a = e ∧ g = k := by
  by_cases hlt : n < m
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hdpos : 0 < d := by omega
    rw [hd, Function.iterate_add_apply] at heq
    have hlev : (vis a g : HolItree α ε ρ) =
        tau ((tau^[d - 1]) (vis e k)) := by
      have hvis := holTauIterate_inj n heq
      rwa [holIterate_succ_of_pos tau (vis e k) hdpos] at hvis
    exact absurd hlev (itree_distinct.2.2 _ a g).symm
  · by_cases heqnm : n = m
    · subst m
      have hvis : (vis a g : HolItree α ε ρ) = vis e k :=
        holTauIterate_inj n heq
      obtain ⟨hae, hgk⟩ := (vis_inj a g e k).mp hvis
      exact ⟨rfl, hae, hgk⟩
    · exfalso
      have hle : m ≤ n := Nat.le_of_not_lt hlt
      have hlt2 : m < n := Nat.lt_of_le_of_ne hle (Ne.symm heqnm)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt2.le
      have hdpos : 0 < d := by omega
      rw [hd] at heq
      rw [Function.iterate_add_apply] at heq
      have hinner := holTauIterate_inj m heq
      rw [holIterate_succ_of_pos tau (vis a g) hdpos] at hinner
      exact absurd hinner (itree_distinct.2.2 _ e k)

/-- Original `FUNPOW_Tau_Ret_eq`: equal Tau iterates of returns have equal
    counts and values. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_Ret_eq" 1523]
theorem holFunpow_tau_ret_eq {α ε ρ : Type} (n : Nat) (x : ρ) (m : Nat) (y : ρ)
    (heq : (tau^[n]) (ret x : HolItree α ε ρ) = (tau^[m]) (ret y)) :
    n = m ∧ x = y := by
  by_cases hlt : n < m
  · exfalso
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hdpos : 0 < d := by omega
    rw [hd, Function.iterate_add_apply] at heq
    have hret : (ret x : HolItree α ε ρ) = tau ((tau^[d - 1]) (ret y)) := by
      have hinner := holTauIterate_inj n heq
      rwa [holIterate_succ_of_pos tau (ret y) hdpos] at hinner
    exact absurd hret (itree_distinct.1 x _)
  · by_cases heqnm : n = m
    · subst m
      have hret : (ret x : HolItree α ε ρ) = ret y := holTauIterate_inj n heq
      exact ⟨rfl, (ret_inj x y).mp hret⟩
    · exfalso
      have hle : m ≤ n := Nat.le_of_not_lt hlt
      have hlt2 : m < n := Nat.lt_of_le_of_ne hle (Ne.symm heqnm)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt2.le
      have hdpos : 0 < d := by omega
      rw [hd] at heq
      rw [Function.iterate_add_apply] at heq
      have hinner := holTauIterate_inj m heq
      rw [holIterate_succ_of_pos tau (ret x) hdpos] at hinner
      exact absurd hinner (itree_distinct.1 y _).symm

/-- Original `wbisim_spin_eq`: a tree weakly bisimilar to `spin` is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_spin_eq" 1557]
theorem holWbisim_spin_eq {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolWbisim t (holSpin (α := α) (ε := ε) (ρ := ρ)) ↔
      t = holSpin (α := α) (ε := ε) (ρ := ρ) := by
  constructor
  · intro h
    rw [itree_bisimulation]
    refine ⟨fun x y => HolWbisim x (holSpin (α := α) (ε := ε) (ρ := ρ)) ∧
        y = holSpin (α := α) (ε := ε) (ρ := ρ), ⟨h, rfl⟩, ?_, ?_, ?_⟩
    · intro x t' hR
      rcases hR with ⟨hx, rfl⟩
      exfalso
      rcases holWbisim_cases hx with ⟨r, _, h2⟩ | ⟨e, k, k', _, h2, _⟩ |
        ⟨t2, t3, h1, _, _⟩
      · exact absurd h2 (holSpin_strip_tau (ret r))
      · exact absurd h2 (holSpin_strip_tau (vis e k'))
      · exact absurd h1 (itree_distinct.1 x t2)
    · intro u t' hR
      rcases hR with ⟨hu, rfl⟩
      refine ⟨holSpin, holSpin_eq, ?_, rfl⟩
      exact holWbisim_tau u holSpin hu
    · intro a f t' hR
      rcases hR with ⟨hf, rfl⟩
      exfalso
      rcases holWbisim_cases hf with ⟨r, h1, _⟩ | ⟨e, k, k', _, h2, _⟩ |
        ⟨t2, t3, h1, _, _⟩
      · exact absurd h1 (holStripTau_vis_ret r a f)
      · exact absurd h2 (holSpin_strip_tau (vis e k'))
      · exact absurd h1 (itree_distinct.2.2 t2 a f).symm
  · intro h
    rw [h]
    exact holWbisim_refl _

/-- Original `strip_tau_FUNPOW_strip_tau`: Tau-iterating a tree preserves any
    stripped observation it had. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strip_tau_FUNPOW_strip_tau" 1570]
theorem holStripTau_funpow_strip_tau {α ε ρ : Type} (t t' : HolItree α ε ρ)
    (n : Nat) (h : HolStripTau t t') :
    HolStripTau ((tau^[n]) t) t' := by
  obtain ⟨m, hm⟩ := holStripTau_funpow t t' h
  rw [hm]
  rw [← Function.iterate_add_apply]
  rcases itree_cases t' with ⟨r, rfl⟩ | ⟨u, rfl⟩ | ⟨e, k, rfl⟩
  · exact holStripTau_funpow_cancel (ret r) (n + m) (fun u h => absurd h
      (itree_distinct.1 r u))
  · exact absurd h (holStripTau_not_tau t u)
  · exact holStripTau_funpow_cancel (vis e k) (n + m) (fun u h => absurd h
      (itree_distinct.2.2 u e k).symm)

/-- Original `FUNPOW_Ret_spin_F`: no return iterate is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Ret_spin_F" 1582]
theorem holFunpow_ret_spin_f {α ε ρ : Type} (n : Nat) (x : ρ)
    (h : (tau^[n]) (ret x : HolItree α ε ρ) =
      holSpin (α := α) (ε := ε) (ρ := ρ)) : False := by
  have hsp : holSpin (α := α) (ε := ε) (ρ := ρ) = (tau^[n]) holSpin :=
    holSpin_funpow n
  have heq : (tau^[n]) (ret x) = (tau^[n]) holSpin := h.trans hsp
  have hret : (ret x : HolItree α ε ρ) = holSpin := holTauIterate_inj n heq
  exact absurd (hret.trans holSpin_eq) (itree_distinct.1 x _)

/-- Original `FUNPOW_Vis_spin_F`: no visible-event iterate is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Vis_spin_F" 1598]
theorem holFunpow_vis_spin_f {α ε ρ : Type} (n : Nat) (e : ε)
    (k : α → HolItree α ε ρ)
    (h : (tau^[n]) (vis e k : HolItree α ε ρ) =
      holSpin (α := α) (ε := ε) (ρ := ρ)) : False := by
  have hsp : holSpin (α := α) (ε := ε) (ρ := ρ) = (tau^[n]) holSpin :=
    holSpin_funpow n
  have heq : (tau^[n]) (vis e k) = (tau^[n]) holSpin := h.trans hsp
  have hvis : (vis e k : HolItree α ε ρ) = holSpin := holTauIterate_inj n heq
  exact absurd (hvis.trans holSpin_eq) (itree_distinct.2.2 _ e k).symm

/-- Original `FUNPOW_Tau_SUC_cyclic_spin`: a positive Tau cycle is `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_SUC_cyclic_spin" 1614]
theorem holFunpow_tau_succ_cyclic_spin {α ε ρ : Type} (t : HolItree α ε ρ)
    (n : Nat) :
    (t = (tau^[n + 1]) t) ↔ t = holSpin (α := α) (ε := ε) (ρ := ρ) := by
  constructor
  · intro h
    by_cases hstrip : ∃ u, HolStripTau t u
    · obtain ⟨u, hu⟩ := hstrip
      rcases itree_cases u with ⟨r, rfl⟩ | ⟨u', rfl⟩ | ⟨e, k, rfl⟩
      · obtain ⟨m, hm⟩ := holStripTau_funpow t (ret r) hu
        have heq : (tau^[m]) (ret r : HolItree α ε ρ) =
            (tau^[n + 1 + m]) (ret r) := by
          have h' : (tau^[m]) (ret r : HolItree α ε ρ) =
              (tau^[n + 1]) ((tau^[m]) (ret r : HolItree α ε ρ)) := by
            rw [← hm]
            exact h
          rwa [← Function.iterate_add_apply] at h'
        have hcontra := (holFunpow_tau_ret_eq m r (n + 1 + m) r heq).1
        omega
      · exact absurd hu (holStripTau_not_tau t u')
      · obtain ⟨m, hm⟩ := holStripTau_funpow t (vis e k) hu
        have heq : (tau^[m]) (vis e k : HolItree α ε ρ) =
            (tau^[n + 1 + m]) (vis e k) := by
          have h' : (tau^[m]) (vis e k : HolItree α ε ρ) =
              (tau^[n + 1]) ((tau^[m]) (vis e k : HolItree α ε ρ)) := by
            rw [← hm]
            exact h
          rwa [← Function.iterate_add_apply] at h'
        have hcontra := (holFunpow_tau_vis_eq m e k (n + 1 + m) e k heq).1
        omega
    · exact holStripTau_spin t (fun u hu => hstrip ⟨u, hu⟩)
  · intro h
    rw [h]
    exact holSpin_funpow (n + 1)

/-- Original `FUNPOW_Tau_abs_cyclic_spin`: a cyclic abstraction is pointwise
    `spin`. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "FUNPOW_Tau_abs_cyclic_spin" 1634]
theorem holFunpow_tau_abs_cyclic_spin {α β γ δ : Type}
    (abs : α → HolItree β γ δ) :
    (∀ r, ∃ n r', abs r = (tau^[n + 1]) (abs r')) ↔
      ∀ r, abs r = holSpin (α := β) (ε := γ) (ρ := δ) := by
  constructor
  · intro h r
    have hw : HolWbisim (abs r) (holSpin (α := β) (ε := γ) (ρ := δ)) := by
      refine holWbisim_coind
        (R := fun x y => ∃ (k : Nat) (r' : α),
          x = (tau^[k]) (abs r') ∧
            y = holSpin (α := β) (ε := γ) (ρ := δ))
        ?_ (abs r) (holSpin (α := β) (ε := γ) (ρ := δ)) ⟨0, r, rfl, rfl⟩
      intro x y hxy
      rcases hxy with ⟨k, r', hx, rfl⟩
      obtain ⟨n, r'', hstep⟩ := h r'
      have hxstep : x = (tau^[k]) ((tau^[n + 1]) (abs r'')) := by
        rw [hx, hstep]
      rw [← Function.iterate_add_apply] at hxstep
      have hkadd : k + (n + 1) = (k + n) + 1 := by omega
      rw [hkadd, Function.iterate_succ_apply'] at hxstep
      refine Or.inr (Or.inr ⟨(tau^[k + n]) (abs r''),
        holSpin (α := β) (ε := γ) (ρ := δ), hxstep, holSpin_eq, ?_⟩)
      exact ⟨k + n, r'', rfl, rfl⟩
    exact (holWbisim_spin_eq (abs r)).mp hw
  · intro h r
    refine ⟨0, r, ?_⟩
    rw [h r]
    simpa only [Nat.zero_add, Function.iterate_one] using
      (holSpin_eq (α := β) (ε := γ) (ρ := δ))

/-- Original `itree_wbisim_strip_tau_cases`: weak bisimilarity is exactly the
    spin case, matching returns, or matching visible events. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_strip_tau_cases" 1660]
theorem holWbisim_strip_tau_cases {α ε ρ : Type} (t t' : HolItree α ε ρ) :
    HolWbisim t t' ↔
      (t = holSpin (α := α) (ε := ε) (ρ := ρ) ∧
        t' = holSpin (α := α) (ε := ε) (ρ := ρ)) ∨
      (∃ r, HolStripTau t (ret r) ∧ HolStripTau t' (ret r)) ∨
      ∃ (e : ε) (k k' : α → HolItree α ε ρ),
        HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
          ∀ l, HolWbisim (k l) (k' l) := by
  constructor
  · intro h
    by_cases hstrip : ∃ u, HolStripTau t u
    · obtain ⟨u, hu⟩ := hstrip
      rcases itree_cases u with ⟨r, rfl⟩ | ⟨v, rfl⟩ | ⟨e, k, rfl⟩
      · exact Or.inr (Or.inl ⟨r, hu,
          holWbisim_strip_tau_Ret t t' r ⟨h, hu⟩⟩)
      · exact absurd hu (holStripTau_not_tau t v)
      · obtain ⟨k', h'⟩ := holWbisim_strip_tau_Vis t t' e k ⟨h, hu⟩
        exact Or.inr (Or.inr ⟨e, k, k', hu, h'.1, h'.2⟩)
    · have ht : t = holSpin (α := α) (ε := ε) (ρ := ρ) :=
        holStripTau_spin t (fun u hu => hstrip ⟨u, hu⟩)
      have hs : HolWbisim (holSpin (α := α) (ε := ε) (ρ := ρ)) t' := by
        rw [← ht]
        exact h
      have ht' : t' = holSpin (α := α) (ε := ε) (ρ := ρ) :=
        (holWbisim_spin_eq t').mp (holWbisim_sym _ _ hs)
      exact Or.inl ⟨ht, ht'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, hk⟩)
    · exact holWbisim_refl _
    · obtain ⟨n, hn⟩ := holStripTau_funpow t (ret r) h1
      obtain ⟨m, hm⟩ := holStripTau_funpow t' (ret r) h2
      rw [hn, hm]
      exact holWbisim_funpow_intro (ret r) (ret r) n m (holWbisim_refl _)
    · exact holStripTauVisWbisim e k k' t t' ⟨h1, h2, hk⟩

private theorem holWbisim_strongCases {α ε ρ : Type}
    (R : HolItree α ε ρ → HolItree α ε ρ → Prop) {x y : HolItree α ε ρ}
    (h : HolWbisim x y) :
    (∃ t2 t3, x = tau t2 ∧ y = tau t3 ∧ (R t2 t3 ∨ HolWbisim t2 t3)) ∨
    (∃ (e : ε) (k k' : α → HolItree α ε ρ),
      HolStripTau x (vis e k) ∧ HolStripTau y (vis e k') ∧
        ∀ r, R (k r) (k' r) ∨ HolWbisim (k r) (k' r)) ∨
    ∃ r, HolStripTau x (ret r) ∧ HolStripTau y (ret r) := by
  rcases holWbisim_cases h with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, h3⟩ |
    ⟨t2, t3, h1, h2, h3⟩
  · exact Or.inr (Or.inr ⟨r, h1, h2⟩)
  · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, fun r => Or.inr (h3 r)⟩)
  · exact Or.inl ⟨t2, t3, h1, h2, Or.inr h3⟩

/-- Original `itree_bind_resp_t_wbisim`: binding respects weak bisimilarity on
    the bound tree. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_t_wbisim" 1029]
theorem holBind_resp_t_wbisim {α ε ρ δ : Type}
    (a b : HolItree α ε ρ) (k : ρ → HolItree α ε δ)
    (h : HolWbisim a b) :
    HolWbisim (holBind a k) (holBind b k) := by
  refine holWbisim_strong_coind
    (R := fun x y => ∃ (t1 t2 : HolItree α ε ρ),
      HolWbisim t1 t2 ∧ x = holBind t1 k ∧ y = holBind t2 k)
    ?_ (holBind a k) (holBind b k) ⟨a, b, h, rfl, rfl⟩
  intro x y hxy
  rcases hxy with ⟨t1, t2, h12, rfl, rfl⟩
  rcases (holWbisim_strip_tau_cases t1 t2).mp h12 with
    ⟨ht1, ht2⟩ | ⟨r, ht1, ht2⟩ | ⟨e, k1, k2, ht1, ht2, hk⟩
  · rw [ht1, ht2, holBind_spin]
    exact holWbisim_strongCases _ (holWbisim_refl _)
  · obtain ⟨n, hn⟩ := holStripTau_funpow t1 (ret r) ht1
    obtain ⟨m, hm⟩ := holStripTau_funpow t2 (ret r) ht2
    have hx : HolWbisim (holBind t1 k) (k r) := by
      rw [hn, holBind_funpow, holBind_ret]
      exact holWbisim_funpow n (k r)
    have hy : HolWbisim (holBind t2 k) (k r) := by
      rw [hm, holBind_funpow, holBind_ret]
      exact holWbisim_funpow m (k r)
    have hxy : HolWbisim (holBind t1 k) (holBind t2 k) :=
      holWbisim_trans _ _ _ ⟨hx, holWbisim_sym _ _ hy⟩
    exact holWbisim_strongCases _ hxy
  · refine Or.inr (Or.inl ⟨e, (fun r => holBind (k1 r) k),
      (fun r => holBind (k2 r) k), ?_, ?_, ?_⟩)
    · exact holBind_vis_strip_tau t1 k k1 e ht1
    · exact holBind_vis_strip_tau t2 k k2 e ht2
    · intro r
      exact Or.inl ⟨k1 r, k2 r, hk r, rfl, rfl⟩

/-- Original `itree_bind_resp_wbisim`: binding respects weak bisimilarity in
    both the bound tree and the continuation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_bind_resp_wbisim" 1074]
theorem holBind_resp_wbisim {α ε ρ δ : Type}
    (a b : HolItree α ε ρ) (k1 k2 : ρ → HolItree α ε δ)
    (h : HolWbisim a b ∧ ∀ r, HolWbisim (k1 r) (k2 r)) :
    HolWbisim (holBind a k1) (holBind b k2) := by
  rcases h with ⟨hab, hk⟩
  have h1 : HolWbisim (holBind a k1) (holBind b k1) :=
    holBind_resp_t_wbisim a b k1 hab
  have h2 : HolWbisim (holBind b k1) (holBind b k2) :=
    holBind_resp_k_wbisim b k1 k2 hk
  exact holWbisim_trans _ _ _ ⟨h1, h2⟩

/-- Original `itree_wbisim_coind_upto`: coinduction with weak bisimilarity
    already allowed in every recursive position. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_coind_upto" 850]
theorem holWbisim_coind_upto {α ε ρ : Type}
    (R : HolItree α ε ρ → HolItree α ε ρ → Prop)
    (hR : ∀ t t', R t t' →
      (∃ t2 t3, t = tau t2 ∧ t' = tau t3 ∧ (R t2 t3 ∨ HolWbisim t2 t3)) ∨
      (∃ (e : ε) (k k' : α → HolItree α ε ρ),
        HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
          ∀ r, R (k r) (k' r) ∨ HolWbisim (k r) (k' r)) ∨
      (∃ r, HolStripTau t (ret r) ∧ HolStripTau t' (ret r)) ∨
      HolWbisim t t') :
    ∀ t t', R t t' → HolWbisim t t' := by
  intro t t' h
  refine holWbisim_strong_coind (R := R) ?_ t t' h
  intro x y hxy
  rcases hR x y hxy with h | h | h | hw
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact holWbisim_strongCases R hw

/-- Original `after_taus`: the existential Tau closure of a relation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "after_taus" 1214]
inductive HolAfterTaus {α ε ρ δ ζ η : Type}
    (R : HolItree α ε ρ → HolItree δ ζ η → Prop) :
    HolItree α ε ρ → HolItree δ ζ η → Prop where
  | rel {x y} : R x y → HolAfterTaus R x y
  | tauL {x y} : HolAfterTaus R x y → HolAfterTaus R (tau x) y
  | tauR {x y} : HolAfterTaus R x y → HolAfterTaus R x (tau y)

/-- Original `after_taus_FUNPOW_TauL`: Tau iteration on the left preserves the
    existential Tau closure. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_FUNPOW_TauL" 1223]
theorem holAfterTaus_funpow_tauL {α ε ρ δ ζ η : Type}
    (R : HolItree α ε ρ → HolItree δ ζ η → Prop)
    (x : HolItree α ε ρ) (y : HolItree δ ζ η) (n : Nat)
    (h : HolAfterTaus R x y) : HolAfterTaus R ((tau^[n]) x) y := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero_apply] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact HolAfterTaus.tauL ih

/-- Original `after_taus_FUNPOW_TauR`: Tau iteration on the right preserves the
    existential Tau closure. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "after_taus_FUNPOW_TauR" 1230]
theorem holAfterTaus_funpow_tauR {α ε ρ δ ζ η : Type}
    (R : HolItree α ε ρ → HolItree δ ζ η → Prop)
    (x : HolItree α ε ρ) (y : HolItree δ ζ η) (n : Nat)
    (h : HolAfterTaus R x y) : HolAfterTaus R x ((tau^[n]) y) := by
  induction n with
  | zero =>
    simpa only [Function.iterate_zero_apply] using h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact HolAfterTaus.tauR ih

/-- Original `after_taus_itree_strong_bisim_spin_spin`: equality after Taus
    with a spin right side forces a spin left side. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "after_taus_itree_strong_bisim_spin_spin" 1684]
theorem holAfterTaus_strong_bisim_spin_spin {α ε ρ : Type} :
    ∀ t t' : HolItree α ε ρ,
      HolAfterTaus (fun x y : HolItree α ε ρ => x = y) t t' →
        t' = holSpin (α := α) (ε := ε) (ρ := ρ) →
          t = holSpin (α := α) (ε := ε) (ρ := ρ) := by
  intro t t' h
  induction h with
  | rel hxy =>
    intro ht'
    exact hxy.trans ht'
  | tauL h ih =>
    intro hy
    have hx : _ = holSpin (α := α) (ε := ε) (ρ := ρ) := ih hy
    rw [hx]
    exact holSpin_eq.symm
  | tauR h ih =>
    intro hty
    have hy : _ = holSpin (α := α) (ε := ε) (ρ := ρ) :=
      (tau_inj _ _).mp (hty.trans holSpin_eq)
    exact ih hy

/-- Original `after_taus_itree_strong_bisim_strip_tau`: equality after Taus is
    common stripping or two spins. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "after_taus_itree_strong_bisim_strip_tau" 1695]
theorem holAfterTaus_strong_bisim_strip_tau {α ε ρ : Type}
    (t t' : HolItree α ε ρ) :
    HolAfterTaus (fun x y : HolItree α ε ρ => x = y) t t' ↔
      (∃ t'', HolStripTau t t'' ∧ HolStripTau t' t'') ∨
        (t = holSpin (α := α) (ε := ε) (ρ := ρ) ∧
          t' = holSpin (α := α) (ε := ε) (ρ := ρ)) := by
  constructor
  · intro h
    induction h with
    | rel hxy =>
      rename_i x y
      rw [hxy]
      by_cases hstrip : ∃ u : HolItree α ε ρ, HolStripTau y u
      · obtain ⟨u, hu⟩ := hstrip
        exact Or.inl ⟨u, hu, hu⟩
      · have hs : y = holSpin (α := α) (ε := ε) (ρ := ρ) :=
          holStripTau_spin y (fun u hu => hstrip ⟨u, hu⟩)
        exact Or.inr ⟨hs, hs⟩
    | tauL h ih =>
      rename_i x y
      rcases ih with ⟨t'', h1, h2⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨t'', HolStripTau.tau h1, h2⟩
      · rw [hx]
        exact Or.inr ⟨holSpin_eq.symm, hy⟩
    | tauR h ih =>
      rename_i x y
      rcases ih with ⟨t'', h1, h2⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨t'', h1, HolStripTau.tau h2⟩
      · rw [hy]
        exact Or.inr ⟨hx, holSpin_eq.symm⟩
  · rintro (⟨t'', h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨n, hn⟩ := holStripTau_funpow t t'' h1
      obtain ⟨m, hm⟩ := holStripTau_funpow t' t'' h2
      rw [hn, hm]
      have hbase : HolAfterTaus (fun x y : HolItree α ε ρ => x = y)
          t'' t'' := HolAfterTaus.rel rfl
      have hL := holAfterTaus_funpow_tauL
        (fun x y : HolItree α ε ρ => x = y) t'' t'' n hbase
      exact holAfterTaus_funpow_tauR
        (fun x y : HolItree α ε ρ => x = y) ((tau^[n]) t'') t'' m hL
    · rw [h1, h2]
      exact HolAfterTaus.rel rfl

/-- Original `after_taus_itree_wbisim_spin_spin`: weak bisimulation after Taus
    with a spin right side forces a spin left side. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "after_taus_itree_wbisim_spin_spin" 1715]
theorem holAfterTaus_wbisim_spin_spin {α ε ρ : Type} :
    ∀ t t' : HolItree α ε ρ,
      HolAfterTaus HolWbisim t t' →
        t' = holSpin (α := α) (ε := ε) (ρ := ρ) →
          t = holSpin (α := α) (ε := ε) (ρ := ρ) := by
  intro t t' h
  induction h with
  | rel hxy =>
    rename_i x y
    intro ht'
    have hx : HolWbisim x (holSpin (α := α) (ε := ε) (ρ := ρ)) := by
      rw [← ht']
      exact hxy
    exact (holWbisim_spin_eq x).mp hx
  | tauL h ih =>
    rename_i x y
    intro hy
    have hx : x = holSpin (α := α) (ε := ε) (ρ := ρ) := ih hy
    rw [hx]
    exact holSpin_eq.symm
  | tauR h ih =>
    rename_i x y
    intro hty
    have hy : y = holSpin (α := α) (ε := ε) (ρ := ρ) :=
      (tau_inj y (holSpin (α := α) (ε := ε) (ρ := ρ))).mp
        (hty.trans holSpin_eq)
    exact ih hy

/-- Original `after_taus_itree_wbisim_itree_wbisim`: the Tau closure of weak
    bisimilarity is weak bisimilarity itself. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "after_taus_itree_wbisim_itree_wbisim" 1727]
theorem holAfterTaus_wbisim_wbisim {α ε ρ : Type}
    (t t' : HolItree α ε ρ) :
    HolAfterTaus HolWbisim t t' ↔ HolWbisim t t' := by
  constructor
  · intro h
    induction h with
    | rel hxy => exact hxy
    | tauL h ih => exact holWbisim_tau_left ih
    | tauR h ih =>
      exact holWbisim_sym _ _
        (holWbisim_tau_left (holWbisim_sym _ _ ih))
  · intro h
    exact HolAfterTaus.rel h

/-- Original `itree_iter_seed_wbisim`: equal answers at the two seeds give
    weakly bisimilar iterations of the same body. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_seed_wbisim" 1188]
theorem holIter_seed_wbisim {α β γ δ ε ζ : Type}
    (body : HolItree α β γ → HolItree δ ε (HolItree α β γ ⊕ ζ))
    (seed seed' : HolItree α β γ)
    (h : HolWbisim seed seed' ∧ HolWbisim (body seed) (body seed')) :
    HolWbisim (holIter body seed) (holIter body seed') := by
  rw [holIter_eq_bind body seed, holIter_eq_bind body seed']
  exact holBind_resp_wbisim (body seed) (body seed')
    (holIterK body) (holIterK body)
    ⟨h.2, fun r => holWbisim_refl _⟩

/-- Original `itree_iter_resp_wbisim`: iteration respects pointwise weak
    bisimilarity of the body.  The coinductive relation pairs
    `itree_bind sa itcb1` with `itree_bind sb itcb2` for weakly bisimilar
    seeds `sa` and `sb`, as in HOL's proof. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_resp_wbisim" 1129]
theorem holIter_resp_wbisim {α β γ δ : Type}
    (t : α) (k1 k2 : α → HolItree β γ (α ⊕ δ))
    (h : ∀ r, HolWbisim (k1 r) (k2 r)) :
    HolWbisim (holIter k1 t) (holIter k2 t) := by
  let K1 : α ⊕ δ → HolItree β γ δ := holIterK k1
  let K2 : α ⊕ δ → HolItree β γ δ := holIterK k2
  let R : HolItree β γ δ → HolItree β γ δ → Prop := fun x y =>
    ∃ (sa sb : HolItree β γ (α ⊕ δ)),
      HolWbisim sa sb ∧ x = holBind sa K1 ∧ y = holBind sb K2
  refine holWbisim_strong_coind (R := R) ?_ (holIter k1 t)
    (holIter k2 t) ?_
  · intro x y hxy
    rcases hxy with ⟨sa, sb, hw, rfl, rfl⟩
    rcases (holWbisim_strip_tau_cases sa sb).mp hw with
      ⟨hsa, hsb⟩ | ⟨r, hsa, hsb⟩ | ⟨e, ka, kb, hsa, hsb, hkw⟩
    · rw [hsa, hsb, holBind_spin, holBind_spin]
      refine Or.inl ⟨holSpin, holSpin, holSpin_eq, holSpin_eq, ?_⟩
      exact Or.inr (holWbisim_refl _)
    · obtain ⟨n, hn⟩ := holStripTau_funpow sa (ret r) hsa
      obtain ⟨m, hm⟩ := holStripTau_funpow sb (ret r) hsb
      rw [hn, hm, holBind_funpow, holBind_funpow, holBind_ret, holBind_ret]
      cases r with
      | inl a =>
        simp only [K1, K2, holIterK]
        have hbindu : holBind ((tau^[n]) (k1 a)) K1 =
            (tau^[n]) (holIter k1 a) := by
          rw [holBind_funpow, ← holIter_eq_bind k1 a]
        have hbindv : holBind ((tau^[m]) (k2 a)) K2 =
            (tau^[m]) (holIter k2 a) := by
          rw [holBind_funpow, ← holIter_eq_bind k2 a]
        have hx : (tau^[n]) (tau (holIter k1 a)) =
            tau (holBind ((tau^[n]) (k1 a)) K1) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
            hbindu]
        have hy : (tau^[m]) (tau (holIter k2 a)) =
            tau (holBind ((tau^[m]) (k2 a)) K2) := by
          rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
            hbindv]
        refine Or.inl ⟨holBind ((tau^[n]) (k1 a)) K1,
          holBind ((tau^[m]) (k2 a)) K2, hx, hy, ?_⟩
        exact Or.inl ⟨(tau^[n]) (k1 a), (tau^[m]) (k2 a),
          holWbisim_funpow_intro (k1 a) (k2 a) n m (h a), rfl, rfl⟩
      | inr b =>
        simp only [K1, K2, holIterK]
        refine Or.inr (Or.inr ⟨b, ?_, ?_⟩)
        · exact holStripTau_funpow_cancel (ret b) n
            (fun u hu => itree_distinct.1 b u hu)
        · exact holStripTau_funpow_cancel (ret b) m
            (fun u hu => itree_distinct.1 b u hu)
    · obtain ⟨n, hn⟩ := holStripTau_funpow sa (vis e ka) hsa
      obtain ⟨m, hm⟩ := holStripTau_funpow sb (vis e kb) hsb
      rw [hn, hm, holBind_funpow, holBind_funpow, holBind_vis, holBind_vis]
      refine Or.inr (Or.inl ⟨e,
        (fun l => holBind (ka l) K1), (fun l => holBind (kb l) K2),
        ?_, ?_, ?_⟩)
      · exact holStripTau_funpow_cancel (vis e (fun l => holBind (ka l) K1)) n
          (fun u hu =>
            (itree_distinct.2.2 u e (fun l => holBind (ka l) K1)) hu.symm)
      · exact holStripTau_funpow_cancel (vis e (fun l => holBind (kb l) K2)) m
          (fun u hu =>
            (itree_distinct.2.2 u e (fun l => holBind (kb l) K2)) hu.symm)
      · intro l
        exact Or.inl ⟨ka l, kb l, hkw l, rfl, rfl⟩
  · refine ⟨k1 t, k2 t, h t, ?_, ?_⟩
    · exact holIter_eq_bind k1 t
    · exact holIter_eq_bind k2 t

/-- HOL `itree_iter_ret_tau_wbisim` (`itreeTauScript.sml:1081`, `[local]`):
    the `Ret`-versus-`Tau` iteration compatibility case with arbitrary
    continuation equalities. Proof length: HOL 27 lines; Lean 53 body lines
    (about 2x), because the sum case split and stripping-to-return argument
    are written explicitly. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_ret_tau_wbisim" 1081]
theorem holIter_ret_tau_wbisim {α ε δ γ : Type}
    (itcb1 : (δ ⊕ γ) → HolItree α ε γ)
    (k1 : δ → HolItree α ε (δ ⊕ γ))
    (itcb2 : (δ ⊕ γ) → HolItree α ε γ)
    (k2 : δ → HolItree α ε (δ ⊕ γ))
    (x : δ ⊕ γ) (u : HolItree α ε (δ ⊕ γ))
    (h : itcb1 = (fun z : δ ⊕ γ => match z with
        | .inl a => tau (holIter k1 a)
        | .inr b => ret b) ∧
      itcb2 = (fun z : δ ⊕ γ => match z with
        | .inl a => tau (holIter k2 a)
        | .inr b => ret b) ∧
      HolWbisim (ret x) (tau u) ∧
      (∀ r : δ, HolWbisim (k1 r) (k2 r))) :
    (∃ t2 t3 : HolItree α ε γ,
      holBind (ret x) itcb1 = tau t2 ∧
      holBind (tau u) itcb2 = tau t3 ∧
      ((∃ sa sb : HolItree α ε (δ ⊕ γ),
        HolWbisim sa sb ∧ t2 = holBind sa itcb1 ∧
          t3 = holBind sb itcb2) ∨ HolWbisim t2 t3)) ∨
    (∃ (e : ε) (k k' : α → HolItree α ε γ),
      HolStripTau (holBind (ret x) itcb1) (vis e k) ∧
      HolStripTau (holBind (tau u) itcb2) (vis e k') ∧
      ∀ r : α, (∃ sa sb : HolItree α ε (δ ⊕ γ),
        HolWbisim sa sb ∧ k r = holBind sa itcb1 ∧
          k' r = holBind sb itcb2) ∨ HolWbisim (k r) (k' r)) ∨
    ∃ r : γ, HolStripTau (holBind (ret x) itcb1) (ret r) ∧
      HolStripTau (holBind (tau u) itcb2) (ret r) := by
  rcases h with ⟨hitcb1, hitcb2, hw, hk⟩
  have hstrip : HolStripTau u (ret x) := by
    rcases holWbisim_cases hw with ⟨r, hr1, hr2⟩ | ⟨e, k, k', h1, _, _⟩ |
      ⟨t2, t3, h1, _, _⟩
    · have hrx : r = x := ((holStripTau_simps2 x r).mp hr1).symm
      subst hrx
      exact holStripTau_tau_inv hr2 rfl
    · exact absurd h1 (holStripTau_ret_vis x e k)
    · exact absurd h1 (itree_distinct.1 x t2)
  cases x with
  | inl a =>
    left
    refine ⟨holIter k1 a, holBind u itcb2, ?_, ?_, ?_⟩
    · rw [holBind_ret, hitcb1]
    · rw [holBind_tau]
    · right
      have hwb1 : HolWbisim (holBind u itcb2)
          (holBind (ret (.inl a)) itcb2) :=
        holBind_strip_tau_wbisim u (ret (.inl a)) itcb2 hstrip
      have hK2 : holBind (ret (.inl a)) itcb2 =
          tau (holIter k2 a) := by
        rw [holBind_ret, hitcb2]
      have hwb2 : HolWbisim (holBind u itcb2) (tau (holIter k2 a)) := by
        simpa [hK2] using hwb1
      have hwb3 : HolWbisim (holBind u itcb2) (holIter k2 a) :=
        (holWbisim_tau_eqn (holBind u itcb2) (holIter k2 a)).2.mp hwb2
      have hiter : HolWbisim (holIter k1 a) (holIter k2 a) :=
        holIter_resp_wbisim a k1 k2 hk
      exact holWbisim_trans (holIter k1 a) (holIter k2 a)
        (holBind u itcb2) ⟨hiter, holWbisim_sym _ _ hwb3⟩
  | inr b =>
    right
    right
    refine ⟨b, ?_, ?_⟩
    · rw [holBind_ret, hitcb1]
      exact HolStripTau.ret b
    · have hwb : HolWbisim (holBind u itcb2)
          (holBind (ret (.inr b)) itcb2) :=
        holBind_strip_tau_wbisim u (ret (.inr b)) itcb2 hstrip
      have hK2 : holBind (ret (.inr b)) itcb2 = ret b := by
        rw [holBind_ret, hitcb2]
      have hwbind : HolWbisim (holBind u itcb2) (ret b) := by
        simpa [hK2] using hwb
      obtain ⟨n, hn⟩ := holWbisim_ret_funpow (holBind u itcb2) b hwbind
      have hcancel : HolStripTau ((tau^[n]) (ret b : HolItree α ε γ))
          (ret b : HolItree α ε γ) :=
        holStripTau_funpow_cancel (ret b : HolItree α ε γ) n
          (fun z hz => itree_distinct.1 b z hz)
      have hstripBind : HolStripTau (holBind u itcb2) (ret b) := by
        rw [hn]
        exact hcancel
      rw [holBind_tau]
      exact HolStripTau.tau hstripBind

/-- Original `itree_iter_body_seed_wbisim`: weakly bisimilar seeds and
    pointwise weakly bisimilar bodies give weakly bisimilar iterations. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_iter_body_seed_wbisim" 1199]
theorem holIter_body_seed_wbisim {α β γ δ ε ζ : Type}
    (body body' : HolItree α β γ → HolItree δ ε (HolItree α β γ ⊕ ζ))
    (seed seed' : HolItree α β γ)
    (h : HolWbisim seed seed' ∧
      ∀ seed seed', HolWbisim (body seed) (body' seed')) :
    HolWbisim (holIter body seed) (holIter body' seed') := by
  rw [holIter_eq_bind body seed, holIter_eq_bind body' seed']
  refine holBind_resp_wbisim (body seed) (body' seed')
    (holIterK body) (holIterK body') ⟨h.2 seed seed', ?_⟩
  intro r
  cases r with
  | inl a =>
    simp only [holIterK]
    exact holWbisim_tau_tau
      (holIter_resp_wbisim a body body' (fun s => h.2 s s))
  | inr b =>
    simp only [holIterK]
    exact holWbisim_refl _

/-- `set_compatible`: HOL companionTheory's set-compatibility predicate,
    used by `upto_taus_compatible`. -/
def holSetCompatible {σ : Type} (b f : Set σ → Set σ) : Prop :=
  Monotone f ∧ ∀ X, f (b X) ⊆ b (f X)

/-- HOL companionTheory's `set_companion`: the union of every set-compatible
    function's image of a set, used to prove the tagged coinduction theorems
    below. -/
def holSetCompanion {σ : Type} (b : Set σ → Set σ) (X : Set σ) : Set σ :=
  {x | ∃ f : Set σ → Set σ, holSetCompatible b f ∧ x ∈ f X}

private theorem holSetCompanion_monotone {σ : Type} (b : Set σ → Set σ) :
    Monotone (holSetCompanion b) := by
  intro X Y hXY x hx
  rcases hx with ⟨f, hf, hx⟩
  exact ⟨f, hf, hf.1 hXY hx⟩

private theorem holSetCompanion_expansive {σ : Type} (b : Set σ → Set σ)
    (X : Set σ) : X ⊆ holSetCompanion b X := by
  intro x hx
  refine ⟨fun Y => Y, ⟨?_, ?_⟩, hx⟩
  · intro A B hAB y hy
    exact hAB hy
  · intro Y y hy
    exact hy

private theorem holSetCompanion_compatible {σ : Type} {b : Set σ → Set σ}
    (hb : Monotone b) : holSetCompatible b (holSetCompanion b) := by
  refine ⟨holSetCompanion_monotone b, ?_⟩
  intro X x hx
  rcases hx with ⟨f, hf, hx⟩
  have hfX : f X ⊆ holSetCompanion b X := fun z hz => ⟨f, hf, hz⟩
  exact hb hfX (hf.2 X hx)

private theorem holSetCompatible_comp {σ : Type} {b f g : Set σ → Set σ}
    (hf : holSetCompatible b f) (hg : holSetCompatible b g) :
    holSetCompatible b (fun X => f (g X)) := by
  refine ⟨?_, ?_⟩
  · intro X Y hXY
    exact hf.1 (hg.1 hXY)
  · intro X x hx
    exact hf.2 (g X) (hf.1 (hg.2 X) hx)

private theorem holSetCompanion_idem {σ : Type} {b : Set σ → Set σ}
    (hb : Monotone b) (X : Set σ) :
    holSetCompanion b (holSetCompanion b X) =
      holSetCompanion b X := by
  apply Set.Subset.antisymm
  · intro y hy
    rcases hy with ⟨f, hf, hy⟩
    have hC := holSetCompanion_compatible hb
    have hcomp : holSetCompatible b
        (fun Y => f (holSetCompanion b Y)) :=
      holSetCompatible_comp hf hC
    exact ⟨fun Y => f (holSetCompanion b Y), hcomp, hy⟩
  · exact holSetCompanion_expansive b (holSetCompanion b X)

private theorem holSetCompatible_enhance {σ : Type} {b f : Set σ → Set σ}
    (hf : holSetCompatible b f) {X Y : Set σ} (hY : Y ⊆ f X) :
    Y ⊆ holSetCompanion b X :=
  fun _ hy => ⟨f, hf, hY hy⟩

private theorem holSet_gfp_sub_companion {σ : Type}
    (b : Set σ →o Set σ) (X : Set σ) :
    b.gfp ⊆ holSetCompanion b X := by
  refine holSetCompatible_enhance (b := (b : Set σ → Set σ))
    (f := fun _ : Set σ => b.gfp) ?_ (Set.Subset.refl _)
  refine ⟨?_, ?_⟩
  · intro A B _ y hy
    exact hy
  · intro Y y hy
    have hfix : b (b.gfp) = b.gfp := OrderHom.map_gfp b
    rw [hfix]
    exact hy

private theorem holSetCompanion_coinduct {σ : Type} (b : Set σ →o Set σ)
    (X : Set σ) (hX : X ⊆ b (holSetCompanion b X)) :
    X ⊆ b.gfp := by
  have hb : Monotone (b : Set σ → Set σ) := b.monotone
  have hCX : holSetCompanion b X ⊆ b (holSetCompanion b X) := by
    intro y hy
    have h1 : holSetCompanion b X ⊆
        holSetCompanion b (b (holSetCompanion b X)) :=
      holSetCompanion_monotone b hX
    have h2 : holSetCompanion b (b (holSetCompanion b X)) ⊆
        b (holSetCompanion b (holSetCompanion b X)) :=
      (holSetCompanion_compatible hb).2 _
    have hmap : b (holSetCompanion b (holSetCompanion b X)) =
        b (holSetCompanion b X) := congrArg b (holSetCompanion_idem hb X)
    have h2' : holSetCompanion b (b (holSetCompanion b X)) ⊆
        b (holSetCompanion b X) := by
      rwa [hmap] at h2
    exact h2' (h1 hy)
  have hle : holSetCompanion b X ⊆ b.gfp :=
    OrderHom.le_gfp (f := b) hCX
  exact fun x hx => hle (holSetCompanion_expansive b X hx)

/-- Original `upto_taus_func_def`: the Tau-closure of a relation-set. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "upto_taus_func_def" 1237]
def holUpto_taus_func {α β γ δ ε ζ : Type}
    (R : Set (HolItree α β γ × HolItree δ ε ζ)) :
    Set (HolItree α β γ × HolItree δ ε ζ) :=
  R ∪ holRelToReln (HolAfterTaus (holRelnToRel R))

private theorem holAfterTaus_mono {α ε ρ δ ζ η : Type}
    {R S : HolItree α ε ρ → HolItree δ ζ η → Prop}
    (hRS : ∀ x y, R x y → S x y) {x : HolItree α ε ρ}
    {y : HolItree δ ζ η} (h : HolAfterTaus R x y) : HolAfterTaus S x y := by
  induction h with
  | rel hxy => exact HolAfterTaus.rel (hRS _ _ hxy)
  | tauL h ih => exact HolAfterTaus.tauL ih
  | tauR h ih => exact HolAfterTaus.tauR ih

private theorem holUpto_taus_func_tauL {α β γ : Type}
    (X : Set (HolItree α β γ × HolItree α β γ)) {x y : HolItree α β γ}
    (h : (x, y) ∈ holUpto_taus_func X) :
    (tau x, y) ∈ holUpto_taus_func X := by
  rcases h with hR | hA
  · exact Or.inr (HolAfterTaus.tauL (HolAfterTaus.rel hR))
  · exact Or.inr (HolAfterTaus.tauL hA)

private theorem holUpto_taus_func_tauR {α β γ : Type}
    (X : Set (HolItree α β γ × HolItree α β γ)) {x y : HolItree α β γ}
    (h : (x, y) ∈ holUpto_taus_func X) :
    (x, tau y) ∈ holUpto_taus_func X := by
  rcases h with hR | hA
  · exact Or.inr (HolAfterTaus.tauR (HolAfterTaus.rel hR))
  · exact Or.inr (HolAfterTaus.tauR hA)

private theorem holWbisimFunctional_tau_closed {α β γ : Type}
    (X : Set (HolItree α β γ × HolItree α β γ)) {t t' : HolItree α β γ}
    (h : (t, t') ∈ holWbisimFunctional (holUpto_taus_func X)) :
    (tau t, t') ∈ holWbisimFunctional (holUpto_taus_func X) ∧
      (t, tau t') ∈ holWbisimFunctional (holUpto_taus_func X) := by
  rcases h with ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, hk⟩ |
    ⟨u, v, hpair, huv⟩
  · exact ⟨Or.inl ⟨r, HolStripTau.tau h1, h2⟩,
      Or.inl ⟨r, h1, HolStripTau.tau h2⟩⟩
  · exact ⟨Or.inr (Or.inl ⟨e, k, k', HolStripTau.tau h1, h2, hk⟩),
      Or.inr (Or.inl ⟨e, k, k', h1, HolStripTau.tau h2, hk⟩)⟩
  · rw [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    refine ⟨Or.inr (Or.inr ⟨tau u, v, rfl,
      holUpto_taus_func_tauL X huv⟩),
      Or.inr (Or.inr ⟨u, tau v, rfl, holUpto_taus_func_tauR X huv⟩)⟩

private theorem holAfterTaus_subset_wbisimFunctional {α β γ : Type}
    (X : Set (HolItree α β γ × HolItree α β γ)) {x y : HolItree α β γ}
    (h : HolAfterTaus
      (holRelnToRel (holWbisimFunctional (α := α) (ε := β) (ρ := γ) X))
      x y) :
    (x, y) ∈ holWbisimFunctional
      (holUpto_taus_func (α := α) (β := β) (γ := γ)
        (δ := α) (ε := β) (ζ := γ) X) := by
  induction h with
  | rel hxy =>
    exact holWbisimFunctional_cancel
      (X := X)
      (Y := holUpto_taus_func (α := α) (β := β) (γ := γ)
        (δ := α) (ε := β) (ζ := γ) X)
      (fun p hp => Or.inl hp) hxy
  | tauL h ih => exact (holWbisimFunctional_tau_closed X ih).1
  | tauR h ih => exact (holWbisimFunctional_tau_closed X ih).2

/-- Original `upto_taus_compatible`: the Tau-up-to functional is compatible
    with the weak-bisimulation functional. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "upto_taus_compatible" 1241]
theorem holUpto_taus_compatible {α β γ : Type} :
    holSetCompatible
      (holWbisimFunctional (α := α) (ε := β) (ρ := γ))
      (holUpto_taus_func (α := α) (β := β) (γ := γ)
        (δ := α) (ε := β) (ζ := γ)) := by
  constructor
  · intro X Y hXY p hp
    rcases p with ⟨x, y⟩
    rcases hp with hpR | hpA
    · exact Or.inl (hXY hpR)
    · right
      have hpa : HolAfterTaus (holRelnToRel X) x y := hpA
      have hrel : ∀ u v, holRelnToRel X u v → holRelnToRel Y u v :=
        fun u v huv => hXY huv
      exact holAfterTaus_mono hrel hpa
  · intro X p hp
    rcases p with ⟨x, y⟩
    rcases hp with hpR | hpA
    · exact holWbisimFunctional_cancel (fun q hq => Or.inl hq) hpR
    · have hpa : HolAfterTaus
          (holRelnToRel (holWbisimFunctional (α := α) (ε := β) (ρ := γ) X))
          x y := hpA
      exact holAfterTaus_subset_wbisimFunctional X hpa

/-- Original `itree_wbisim_coind_upto'`: the compositional coinduction
    principle using the companion of the weak-bisimulation functional. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_wbisim_coind_upto'" 872]
theorem holWbisim_coind_upto' {α ε ρ : Type}
    (R : HolItree α ε ρ → HolItree α ε ρ → Prop)
    (hR : holRelToReln R ⊆
      holRelToReln (fun t t' => HolWbisim t t') ∪
        holWbisimFunctional
          (holSetCompanion holWbisimFunctional (holRelToReln R))) :
    holRelToReln R ⊆ holRelToReln (fun t t' => HolWbisim t t') := by
  set X := holRelToReln R
  have hgfp : holWbisimFunctional.gfp =
      holRelToReln (fun t t' : HolItree α ε ρ => HolWbisim t t') :=
    holWbisimFunctional_gfp
  have hX : X ⊆
      (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp ∪
        holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
          (holSetCompanion (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X) := by
    have hR' := hR
    rw [← hgfp] at hR'
    simpa [X] using hR'
  have hW : (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp ⊆
      holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
        (holSetCompanion (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X) := by
    have hsub := holSet_gfp_sub_companion
      (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X
    have hmap : holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
        (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp =
        (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp :=
      OrderHom.map_gfp (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ))
    calc (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp
        = holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
            (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp := hmap.symm
      _ ⊆ holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
            (holSetCompanion (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X) :=
        holWbisimFunctional_mono hsub
  have hX' : X ⊆
      holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)
        (holSetCompanion (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X) := by
    intro x hx
    rcases hX hx with h | h
    · exact hW h
    · exact h
  have hco : X ⊆ (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)).gfp :=
    holSetCompanion_coinduct (holWbisimFunctional (α := α) (ε := ε) (ρ := ρ)) X hX'
  rw [hgfp] at hco
  exact hco

/-- Original `itree_coind_upto_taus`: coinduction up to Tau closure of the
    relation, via the companion of the weak-bisimulation functional. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "itree_coind_upto_taus" 1263]
theorem holCoind_upto_taus {α β γ : Type}
    (R : HolItree α β γ → HolItree α β γ → Prop)
    (hR : holRelToReln R ⊆
      holRelToReln (fun t t' : HolItree α β γ => HolWbisim t t') ∪
        holWbisimFunctional
          (holUpto_taus_func (holRelToReln R) ∪
            holRelToReln (fun t t' : HolItree α β γ => HolWbisim t t'))) :
    holRelToReln R ⊆
      holRelToReln (fun t t' : HolItree α β γ => HolWbisim t t') := by
  refine holWbisim_coind_upto' R ?_
  have hcomp : holSetCompatible
      (holWbisimFunctional (α := α) (ε := β) (ρ := γ))
      (holUpto_taus_func (α := α) (β := β) (γ := γ)
        (δ := α) (ε := β) (ζ := γ)) :=
    holUpto_taus_compatible
  have hU : holUpto_taus_func (α := α) (β := β) (γ := γ)
      (δ := α) (ε := β) (ζ := γ) (holRelToReln R) ⊆
      holSetCompanion (holWbisimFunctional (α := α) (ε := β) (ρ := γ))
        (holRelToReln R) :=
    holSetCompatible_enhance
      (b := (holWbisimFunctional (α := α) (ε := β) (ρ := γ)))
      (f := holUpto_taus_func (α := α) (β := β) (γ := γ)
        (δ := α) (ε := β) (ζ := γ))
      hcomp (Set.Subset.refl _)
  have hWsub : holWbisimFunctional.gfp ⊆
      holSetCompanion holWbisimFunctional (holRelToReln R) :=
    holSet_gfp_sub_companion holWbisimFunctional (holRelToReln R)
  have hUW : holUpto_taus_func (holRelToReln R) ∪
      holRelToReln (fun t t' : HolItree α β γ => HolWbisim t t') ⊆
      holSetCompanion holWbisimFunctional (holRelToReln R) := by
    intro q hq
    rcases hq with hqU | hqW
    · exact hU hqU
    · exact hWsub (by
        rw [holWbisimFunctional_gfp]
        exact hqW)
  intro p hp
  rcases hR hp with hpW | hpF
  · exact Or.inl hpW
  · exact Or.inr (holWbisimFunctional_mono hUW hpF)

/-- The one-step predicate of `strong_bisim_upfrom_abs`. -/
def holStrongBisimStep {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (R : Set (HolItree β γ δ × HolItree β γ δ))
    (q : HolItree β γ δ × HolItree β γ δ) : Prop :=
  (∃ x, q = (ret x, ret x)) ∨
  (∃ (e : γ) (k k' : β → HolItree β γ δ),
    q = (vis e k, vis e k') ∧
      ∀ l, (k l, k' l) ∈ R ∨ ∃ r, k l = p.1 r ∧ k' l = p.2 r) ∨
  (∃ (t t' : HolItree β γ δ) (r : α),
    q = (tau t, tau t') ∧ t = p.1 r ∧ t' = p.2 r) ∨
  ∃ (t t' : HolItree β γ δ), q = (tau t, tau t') ∧ (t, t') ∈ R

/-- HOL `strong_bisim_upfrom_abs`'s one-step functional: a greatest fixed
    point over pairs of trees, parameterized by `(abs, abs')`. -/
def holStrongBisimFunctional {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ)) :
    Set (HolItree β γ δ × HolItree β γ δ) →o
      Set (HolItree β γ δ × HolItree β γ δ) where
  toFun R := {q | holStrongBisimStep p R q}
  monotone' R S hRS := by
    intro q hq
    rcases hq with h | h | h | h
    · exact Or.inl h
    · rcases h with ⟨e, k, k', heq, hrec⟩
      refine Or.inr (Or.inl ⟨e, k, k', heq, fun l => ?_⟩)
      rcases hrec l with hr | hab
      · exact Or.inl (hRS hr)
      · exact Or.inr hab
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases h with ⟨t, t', heq, hR⟩
      exact Or.inr (Or.inr (Or.inr ⟨t, t', heq, hRS hR⟩))

/-- Original `strong_bisim_upfrom_abs`: the strong bisimulation up to an
    abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "strong_bisim_upfrom_abs" 1742]
def HolStrongBisimUpfromAbs {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (t t' : HolItree β γ δ) : Prop :=
  (t, t') ∈ (holStrongBisimFunctional p).gfp

private theorem holStrongBisimUpfromAbs_cases {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    {t t' : HolItree β γ δ} (h : HolStrongBisimUpfromAbs p t t') :
    (∃ x, t = ret x ∧ t' = ret x) ∨
    (∃ (e : γ) (k k' : β → HolItree β γ δ),
      t = vis e k ∧ t' = vis e k' ∧
        ∀ l, HolStrongBisimUpfromAbs p (k l) (k' l) ∨
          ∃ r, k l = p.1 r ∧ k' l = p.2 r) ∨
    (∃ (t0 t0' : HolItree β γ δ) (r : α),
      t = tau t0 ∧ t' = tau t0' ∧ t0 = p.1 r ∧ t0' = p.2 r) ∨
    ∃ (t0 t0' : HolItree β γ δ),
      t = tau t0 ∧ t' = tau t0' ∧ HolStrongBisimUpfromAbs p t0 t0' := by
  have hh : holStrongBisimStep p (holStrongBisimFunctional p).gfp (t, t') := by
    have hg : (t, t') ∈ (holStrongBisimFunctional p).gfp := h
    rw [← OrderHom.map_gfp] at hg
    exact hg
  rcases hh with ⟨x, hq⟩ | ⟨e, k, k', hq, hrec⟩ |
    ⟨t0, t0', r, hq, h1, h2⟩ | ⟨t0, t0', hq, hrec⟩
  · rw [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    exact Or.inl ⟨x, rfl, rfl⟩
  · rw [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    exact Or.inr (Or.inl ⟨e, k, k', rfl, rfl, hrec⟩)
  · rw [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inl ⟨t0, t0', r, rfl, rfl, h1, h2⟩))
  · rw [Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr ⟨t0, t0', rfl, rfl, hrec⟩))

/-- Original `strong_bisim_upfrom_abs_coind`: coinduction for the strong
    bisimulation up to an abstraction pair. -/
theorem holStrongBisimUpfromAbs_coind {α β γ δ : Type}
    (R : ((α → HolItree β γ δ) × (α → HolItree β γ δ)) →
      HolItree β γ δ → HolItree β γ δ → Prop)
    (hR : ∀ a0 a1 a2, R a0 a1 a2 →
      (∃ (abs abs' : α → HolItree β γ δ) (x : δ),
        a0 = (abs, abs') ∧ a1 = ret x ∧ a2 = ret x) ∨
      (∃ (abs abs' : α → HolItree β γ δ) (e : γ)
        (k k' : β → HolItree β γ δ),
        a0 = (abs, abs') ∧ a1 = vis e k ∧ a2 = vis e k' ∧
          ∀ l, R (abs, abs') (k l) (k' l) ∨
            ∃ r, k l = abs r ∧ k' l = abs' r) ∨
      (∃ (abs abs' : α → HolItree β γ δ) (t t' : HolItree β γ δ),
        a0 = (abs, abs') ∧ a1 = tau t ∧ a2 = tau t' ∧
          ∃ r, t = abs r ∧ t' = abs' r) ∨
      ∃ (abs abs' : α → HolItree β γ δ) (t t' : HolItree β γ δ),
        a0 = (abs, abs') ∧ a1 = tau t ∧ a2 = tau t' ∧
          R (abs, abs') t t') :
    ∀ a0 a1 a2, R a0 a1 a2 → HolStrongBisimUpfromAbs a0 a1 a2 := by
  intro a0 a1 a2 h0
  let S : Set (HolItree β γ δ × HolItree β γ δ) := {q | R a0 q.1 q.2}
  have hsub : S ≤ holStrongBisimFunctional a0 S := by
    intro q hq
    rcases q with ⟨x, y⟩
    change R a0 x y at hq
    change holStrongBisimStep a0 S (x, y)
    rcases hR a0 x y hq with h1 | h2 | h3 | h4
    · rcases h1 with ⟨abs, abs', x0, _, rfl, rfl⟩
      exact Or.inl ⟨x0, rfl⟩
    · rcases h2 with ⟨abs, abs', e, k, k', ha0, rfl, rfl, hrec⟩
      have hp1 : a0.1 = abs := by rw [ha0]
      have hp2 : a0.2 = abs' := by rw [ha0]
      refine Or.inr (Or.inl ⟨e, k, k', rfl, fun l => ?_⟩)
      rcases hrec l with hr | ⟨r, h1, h2⟩
      · have hr' : R a0 (k l) (k' l) := by
          rw [ha0]
          exact hr
        exact Or.inl hr'
      · exact Or.inr ⟨r,
          by
            rw [hp1]
            exact h1,
          by
            rw [hp2]
            exact h2⟩
    · rcases h3 with ⟨abs, abs', t, t', ha0, rfl, rfl, r, h1, h2⟩
      have hp1 : a0.1 = abs := by rw [ha0]
      have hp2 : a0.2 = abs' := by rw [ha0]
      exact Or.inr (Or.inr (Or.inl ⟨t, t', r, rfl,
        by
          rw [hp1]
          exact h1,
        by
          rw [hp2]
          exact h2⟩))
    · rcases h4 with ⟨abs, abs', t, t', ha0, rfl, rfl, hrec⟩
      have hrec' : R a0 t t' := by
        rw [ha0]
        exact hrec
      exact Or.inr (Or.inr (Or.inr ⟨t, t', rfl, hrec'⟩))
  have hmem : (a1, a2) ∈ S := by
    simpa [S] using h0
  exact OrderHom.le_gfp (f := holStrongBisimFunctional a0) hsub hmem

private theorem holStrongBisim_tau_lift {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    {t t' : HolItree β γ δ} (h : HolStrongBisimUpfromAbs p t t') :
    HolStrongBisimUpfromAbs p (tau t) (tau t') := by
  change (tau t, tau t') ∈ (holStrongBisimFunctional p).gfp
  rw [← OrderHom.map_gfp]
  exact Or.inr (Or.inr (Or.inr ⟨t, t', rfl, h⟩))

private theorem holStrongBisim_tau_abs {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (r : α) :
    HolStrongBisimUpfromAbs (abs, abs') (tau (abs r)) (tau (abs' r)) := by
  change (tau (abs r), tau (abs' r)) ∈
    (holStrongBisimFunctional (abs, abs')).gfp
  rw [← OrderHom.map_gfp]
  exact Or.inr (Or.inr (Or.inl ⟨abs r, abs' r, r, rfl, rfl, rfl⟩))

/-- Original `strong_bisim_upfrom_abs_FUNPOW_Tau`: Tau iteration preserves the
    strong bisimulation up to an abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "strong_bisim_upfrom_abs_FUNPOW_Tau" 1750]
theorem holStrongBisim_funpow_tau {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t t' : HolItree β γ δ) (n : Nat)
    (h : HolStrongBisimUpfromAbs (abs, abs') t t') :
    HolStrongBisimUpfromAbs (abs, abs') ((tau^[n]) t) ((tau^[n]) t') := by
  revert t t'
  induction n with
  | zero =>
    intro t t' h
    simpa only [Function.iterate_zero_apply] using h
  | succ n ih =>
    intro t t' h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact holStrongBisim_tau_lift (abs, abs') (ih t t' h)

/-- Original `strong_bisim_upfrom_abs_FUNPOW_Tau_SUC_abs`: positive Tau
    iterates of an abstraction are strongly bisimilar up to it. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "strong_bisim_upfrom_abs_FUNPOW_Tau_SUC_abs" 1761]
theorem holStrongBisim_funpow_tau_succ_abs {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (n : Nat) (r : α) :
    HolStrongBisimUpfromAbs (abs, abs')
      ((tau^[n + 1]) (abs r)) ((tau^[n + 1]) (abs' r)) := by
  have hbase := holStrongBisim_tau_abs abs abs' r
  have h := holStrongBisim_funpow_tau abs abs' (tau (abs r)) (tau (abs' r)) n hbase
  have h1 : (tau^[n]) (tau (abs r)) = (tau^[n + 1]) (abs r) :=
    (Function.iterate_succ_apply tau n (abs r)).symm
  have h2 : (tau^[n]) (tau (abs' r)) = (tau^[n + 1]) (abs' r) :=
    (Function.iterate_succ_apply tau n (abs' r)).symm
  rwa [h1, h2] at h

/-- Original `itree_strong_bisim_upfrom_abs`: every tree is strongly bisimilar
    to itself up to any abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "itree_strong_bisim_upfrom_abs" 1856]
theorem holStrongBisim_refl {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t : HolItree β γ δ) :
    HolStrongBisimUpfromAbs (abs, abs') t t := by
  refine holStrongBisimUpfromAbs_coind
    (R := fun a0 x y => a0 = (abs, abs') ∧ x = y) ?_ (abs, abs') t t ⟨rfl, rfl⟩
  intro a0 a1 a2 h
  rcases h with ⟨ha0, rfl⟩
  rcases itree_cases a1 with ⟨x, rfl⟩ | ⟨u, rfl⟩ | ⟨e, k, rfl⟩
  · exact Or.inl ⟨abs, abs', x, ha0, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨abs, abs', u, u, ha0, rfl, rfl,
      ⟨rfl, rfl⟩⟩))
  · exact Or.inr (Or.inl ⟨abs, abs', e, k, k, ha0, rfl, rfl,
      fun l => Or.inl ⟨rfl, rfl⟩⟩)

private theorem holStrongBisim_eq_of_cyclic {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ)
    (hcyc : ∀ r, HolStrongBisimUpfromAbs (abs, abs') (abs r) (abs' r))
    {t t' : HolItree β γ δ}
    (h : HolStrongBisimUpfromAbs (abs, abs') t t') : t = t' := by
  refine (holStrongBisimulation t t').mpr
    ⟨fun x y => HolStrongBisimUpfromAbs (abs, abs') x y, h, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases holStrongBisimUpfromAbs_cases (abs, abs') hxy with
      ⟨x0, h1, h2⟩ | ⟨e, k, k', h1, h2, _⟩ |
      ⟨t0, t0', r, h1, h2, _, _⟩ | ⟨t0, t0', h1, h2, _⟩
    · obtain rfl := (ret_inj x x0).mp h1
      exact h2
    · exact absurd h1 (itree_distinct.2.1 x e k)
    · exact absurd h1 (itree_distinct.1 x t0)
    · exact absurd h1 (itree_distinct.1 x t0)
  · intro u y hxy
    rcases holStrongBisimUpfromAbs_cases (abs, abs') hxy with
      ⟨x0, h1, h2⟩ | ⟨e, k, k', h1, h2, _⟩ |
      ⟨t0, t0', r, h1, h2, ht0, ht0'⟩ | ⟨t0, t0', h1, h2, hrec⟩
    · exact absurd h1 (itree_distinct.1 x0 u).symm
    · exact absurd h1 (itree_distinct.2.2 u e k)
    · have hu0 : u = t0 := (tau_inj u t0).mp h1
      refine ⟨t0', h2, ?_⟩
      have hu_p : u = abs r := by rw [hu0, ht0]
      left
      rw [hu_p, ht0']
      exact hcyc r
    · have hu0 : u = t0 := (tau_inj u t0).mp h1
      refine ⟨t0', h2, Or.inl ?_⟩
      rw [hu0]
      exact hrec
  · intro a f y hxy
    rcases holStrongBisimUpfromAbs_cases (abs, abs') hxy with
      ⟨x0, h1, h2⟩ | ⟨e, k, k', h1, h2, hrec⟩ |
      ⟨t0, t0', r, h1, h2, _, _⟩ | ⟨t0, t0', h1, h2, _⟩
    · exact absurd h1 (itree_distinct.2.1 x0 a f).symm
    · obtain ⟨hae, hfk⟩ := (vis_inj a f e k).mp h1
      refine ⟨k', ?_, fun s => ?_⟩
      · rw [hae]
        exact h2
      · rcases hrec s with hr | ⟨r, hs1, hs2⟩
        · have hr' : HolStrongBisimUpfromAbs (abs, abs') (f s) (k' s) := by
            rw [hfk]
            exact hr
          exact Or.inl hr'
        · have hfs : f s = abs r := by
            rw [hfk]
            exact hs1
          have hk's : k' s = abs' r := hs2
          left
          rw [hfs, hk's]
          exact hcyc r
    · exact absurd h1 (itree_distinct.2.2 t0 a f).symm
    · exact absurd h1 (itree_distinct.2.2 t0 a f).symm

/-- Original `strong_bisim_upfrom_abs_strong`: for equal abstractions, the
    strong bisimulation up to the abstraction is equality. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "strong_bisim_upfrom_abs_strong" 1769]
theorem holStrongBisim_strong {α β γ δ : Type}
    (abs : α → HolItree β γ δ) (t t' : HolItree β γ δ) :
    HolStrongBisimUpfromAbs (abs, abs) t t' ↔ t = t' := by
  constructor
  · intro h
    exact holStrongBisim_eq_of_cyclic abs abs
      (fun r => holStrongBisim_refl abs abs (abs r)) h
  · intro h
    rw [h]
    exact holStrongBisim_refl abs abs t'

/-- Original `cyclic_strong_bisim_upfrom_abs`: cyclic strong bisimulation up
    to an abstraction pair is equality of the two abstractions. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "cyclic_strong_bisim_upfrom_abs" 1790]
theorem holStrongBisim_cyclic {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) :
    (∀ r, HolStrongBisimUpfromAbs (abs, abs') (abs r) (abs' r)) ↔
      abs = abs' := by
  constructor
  · intro hcyc
    funext r
    exact holStrongBisim_eq_of_cyclic abs abs' hcyc (hcyc r)
  · intro h r
    rw [h]
    exact holStrongBisim_refl abs' abs' (abs' r)

/-- Original `cyclic_strong_bisim_upfrom_abs_strong_upfrom`: cyclic strong
    bisimulation plus a strong-bisimilarity witness gives equality. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "cyclic_strong_bisim_upfrom_abs_strong_upfrom" 1845]
theorem holStrongBisim_cyclic_strong {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t t' : HolItree β γ δ)
    (h : (∀ r, HolStrongBisimUpfromAbs (abs, abs') (abs r) (abs' r)) ∧
      HolStrongBisimUpfromAbs (abs, abs') t t') : t = t' := by
  rcases h with ⟨hcyc, hst⟩
  exact holStrongBisim_eq_of_cyclic abs abs' hcyc hst

private theorem holStrongBisim_step_of_wbisim {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ)
    (a0 : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (ha0 : a0 = (abs, abs'))
    (R : ((α → HolItree β γ δ) × (α → HolItree β γ δ)) →
      HolItree β γ δ → HolItree β γ δ → Prop)
    (hR : ∀ x y, HolStrongBisimUpfromAbs (abs, abs') x y → R (abs, abs') x y)
    {x y : HolItree β γ δ}
    (h : HolStrongBisimUpfromAbs (abs, abs') x y) :
    (∃ (a b : α → HolItree β γ δ) (x0 : δ),
      a0 = (a, b) ∧ x = ret x0 ∧ y = ret x0) ∨
    (∃ (a b : α → HolItree β γ δ) (e : γ)
      (k k' : β → HolItree β γ δ),
      a0 = (a, b) ∧ x = vis e k ∧ y = vis e k' ∧
        ∀ l, R (a, b) (k l) (k' l) ∨
          ∃ r, k l = a r ∧ k' l = b r) ∨
    (∃ (a b : α → HolItree β γ δ) (t t' : HolItree β γ δ),
      a0 = (a, b) ∧ x = tau t ∧ y = tau t' ∧
        ∃ r, t = a r ∧ t' = b r) ∨
    ∃ (a b : α → HolItree β γ δ) (t t' : HolItree β γ δ),
      a0 = (a, b) ∧ x = tau t ∧ y = tau t' ∧ R (a, b) t t' := by
  rcases holStrongBisimUpfromAbs_cases (abs, abs') h with
    ⟨x0, hx, hy⟩ | ⟨e, k, k', hx, hy, hrec⟩ |
    ⟨t, t', r, hx, hy, ht, ht'⟩ | ⟨t, t', hx, hy, hrec⟩
  · exact Or.inl ⟨abs, abs', x0, ha0, hx, hy⟩
  · refine Or.inr (Or.inl
      ⟨abs, abs', e, k, k', ha0, hx, hy, fun l => ?_⟩)
    rcases hrec l with hmem | ⟨r, h1, h2⟩
    · exact Or.inl (hR _ _ hmem)
    · exact Or.inr ⟨r, h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl
      ⟨abs, abs', t, t', ha0, hx, hy, r, ht, ht'⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨abs, abs', t, t', ha0, hx, hy, hR _ _ hrec⟩))

/-- Original `strong_bisim_upfrom_abs_strong_bind`: binding preserves strong
    bisimulation up to an abstraction pair in the continuation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "strong_bisim_upfrom_abs_strong_bind" 1804]
theorem holStrongBisim_strong_bind {α β γ δ ε : Type}
    (abs abs' : β → HolItree γ δ ε)
    (k k' : α → HolItree γ δ ε)
    (t : HolItree γ δ α)
    (h : ∀ r, HolStrongBisimUpfromAbs (abs, abs') (k r) (k' r)) :
    HolStrongBisimUpfromAbs (abs, abs') (holBind t k) (holBind t k') := by
  let R : ((β → HolItree γ δ ε) × (β → HolItree γ δ ε)) →
      HolItree γ δ ε → HolItree γ δ ε → Prop := fun ap x y =>
    ap = (abs, abs') ∧
      ((∃ t0 : HolItree γ δ α,
        x = holBind t0 k ∧ y = holBind t0 k') ∨
        HolStrongBisimUpfromAbs (abs, abs') x y)
  refine holStrongBisimUpfromAbs_coind (R := R) ?_ (abs, abs')
    (holBind t k) (holBind t k') ⟨rfl, Or.inl ⟨t, rfl, rfl⟩⟩
  intro a0 a1 a2 hR
  rcases hR with ⟨ha0, hcase⟩
  rcases hcase with ⟨t0, ha1, ha2⟩ | hH
  · subst a1
    subst a2
    rcases itree_cases t0 with ⟨x, rfl⟩ | ⟨u, rfl⟩ | ⟨e, g, rfl⟩
    · rw [holBind_ret, holBind_ret]
      exact holStrongBisim_step_of_wbisim abs abs' a0 ha0 R
        (fun x y hb => ⟨rfl, Or.inr hb⟩) (h x)
    · rw [holBind_tau, holBind_tau]
      exact Or.inr (Or.inr (Or.inr
        ⟨abs, abs', holBind u k, holBind u k', ha0, rfl, rfl,
          ⟨rfl, Or.inl ⟨u, rfl, rfl⟩⟩⟩))
    · rw [holBind_vis, holBind_vis]
      refine Or.inr (Or.inl ⟨abs, abs', e,
        (fun l => holBind (g l) k), (fun l => holBind (g l) k'),
        ha0, rfl, rfl, ?_⟩)
      intro l
      exact Or.inl ⟨rfl, Or.inl ⟨g l, rfl, rfl⟩⟩
  · exact holStrongBisim_step_of_wbisim abs abs' a0 ha0 R
      (fun x y hb => ⟨rfl, Or.inr hb⟩) hH

/-- The one-step predicate of `weak_bisim_upfrom_abs`. -/
def holWeakBisimStep {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (R : Set (HolItree β γ δ × HolItree β γ δ))
    (q : HolItree β γ δ × HolItree β γ δ) : Prop :=
  (∃ x, HolStripTau q.1 (ret x) ∧ HolStripTau q.2 (ret x)) ∨
  (∃ (e : γ) (k k' : β → HolItree β γ δ),
    HolStripTau q.1 (vis e k) ∧ HolStripTau q.2 (vis e k') ∧
      ((∀ l, (k l, k' l) ∈ R) ∨
        ∃ (n n' : Nat) (r : α),
          ∀ l, (k l, k' l) ∈ R ∨
            ((tau^[n]) (p.1 r) = k l ∧ (tau^[n']) (p.2 r) = k' l))) ∨
  (∃ (n n' : Nat) (r : α),
    q.1 = (tau^[n + 1]) (p.1 r) ∧ q.2 = (tau^[n' + 1]) (p.2 r)) ∨
  ∃ (n n' : Nat) (t t' : HolItree β γ δ),
    q.1 = (tau^[n + 1]) t ∧ q.2 = (tau^[n' + 1]) t' ∧ (t, t') ∈ R

/-- HOL `weak_bisim_upfrom_abs`'s one-step functional. -/
def holWeakBisimFunctional {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ)) :
    Set (HolItree β γ δ × HolItree β γ δ) →o
      Set (HolItree β γ δ × HolItree β γ δ) where
  toFun R := {q | holWeakBisimStep p R q}
  monotone' R S hRS := by
    intro q hq
    rcases hq with h | h | h | h
    · exact Or.inl h
    · rcases h with ⟨e, k, k', h1, h2, hcase⟩
      refine Or.inr (Or.inl ⟨e, k, k', h1, h2, ?_⟩)
      rcases hcase with hall | ⟨n, n', r, hrec⟩
      · exact Or.inl (fun l => hRS (hall l))
      · refine Or.inr ⟨n, n', r, fun l => ?_⟩
        rcases hrec l with hr | hpair
        · exact Or.inl (hRS hr)
        · exact Or.inr hpair
    · exact Or.inr (Or.inr (Or.inl h))
    · rcases h with ⟨n, n', t, t', hq1, hq2, hR⟩
      exact Or.inr (Or.inr (Or.inr ⟨n, n', t, t', hq1, hq2, hRS hR⟩))

/-- Original `weak_bisim_upfrom_abs`: the weak bisimulation up to an
    abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "weak_bisim_upfrom_abs" 1865]
def HolWeakBisimUpfromAbs {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (t t' : HolItree β γ δ) : Prop :=
  (t, t') ∈ (holWeakBisimFunctional p).gfp

private theorem holWeakBisimUpfromAbs_cases {α β γ δ : Type}
    (p : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    {t t' : HolItree β γ δ} (h : HolWeakBisimUpfromAbs p t t') :
    (∃ x, HolStripTau t (ret x) ∧ HolStripTau t' (ret x)) ∨
    (∃ (e : γ) (k k' : β → HolItree β γ δ),
      HolStripTau t (vis e k) ∧ HolStripTau t' (vis e k') ∧
        ((∀ l, HolWeakBisimUpfromAbs p (k l) (k' l)) ∨
          ∃ (n n' : Nat) (r : α),
            ∀ l, HolWeakBisimUpfromAbs p (k l) (k' l) ∨
              ((tau^[n]) (p.1 r) = k l ∧ (tau^[n']) (p.2 r) = k' l))) ∨
    (∃ (n n' : Nat) (r : α),
      t = (tau^[n + 1]) (p.1 r) ∧ t' = (tau^[n' + 1]) (p.2 r)) ∨
    ∃ (n n' : Nat) (t0 t0' : HolItree β γ δ),
      t = (tau^[n + 1]) t0 ∧ t' = (tau^[n' + 1]) t0' ∧
        HolWeakBisimUpfromAbs p t0 t0' := by
  have hh : holWeakBisimStep p (holWeakBisimFunctional p).gfp (t, t') := by
    have hg : (t, t') ∈ (holWeakBisimFunctional p).gfp := h
    rw [← OrderHom.map_gfp] at hg
    exact hg
  rcases hh with ⟨x, h1, h2⟩ | ⟨e, k, k', h1, h2, hcase⟩ |
    ⟨n, n', r, h1, h2⟩ | ⟨n, n', t0, t0', h1, h2, hrec⟩
  · exact Or.inl ⟨x, h1, h2⟩
  · exact Or.inr (Or.inl ⟨e, k, k', h1, h2, hcase⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n, n', r, h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨n, n', t0, t0', h1, h2, hrec⟩))

/-- Original `weak_bisim_upfrom_abs_coind`: coinduction for the weak
    bisimulation up to an abstraction pair. -/
theorem holWeakBisimUpfromAbs_coind {α β γ δ : Type}
    (R : ((α → HolItree β γ δ) × (α → HolItree β γ δ)) →
      HolItree β γ δ → HolItree β γ δ → Prop)
    (hR : ∀ a0 a1 a2, R a0 a1 a2 →
      (∃ (abs abs' : α → HolItree β γ δ) (x : δ),
        a0 = (abs, abs') ∧ HolStripTau a1 (ret x) ∧
          HolStripTau a2 (ret x)) ∨
      (∃ (abs abs' : α → HolItree β γ δ) (e : γ)
        (k k' : β → HolItree β γ δ),
        a0 = (abs, abs') ∧ HolStripTau a1 (vis e k) ∧
          HolStripTau a2 (vis e k') ∧
          ((∀ l, R (abs, abs') (k l) (k' l)) ∨
            ∃ (n n' : Nat) (r : α),
              ∀ l, R (abs, abs') (k l) (k' l) ∨
                ((tau^[n]) (abs r) = k l ∧ (tau^[n']) (abs' r) = k' l))) ∨
      (∃ (abs abs' : α → HolItree β γ δ) (n n' : Nat) (r : α),
        a0 = (abs, abs') ∧ a1 = (tau^[n + 1]) (abs r) ∧
          a2 = (tau^[n' + 1]) (abs' r)) ∨
      ∃ (abs abs' : α → HolItree β γ δ) (n n' : Nat)
        (t t' : HolItree β γ δ),
        a0 = (abs, abs') ∧ a1 = (tau^[n + 1]) t ∧
          a2 = (tau^[n' + 1]) t' ∧ R (abs, abs') t t') :
    ∀ a0 a1 a2, R a0 a1 a2 → HolWeakBisimUpfromAbs a0 a1 a2 := by
  intro a0 a1 a2 h0
  let S : Set (HolItree β γ δ × HolItree β γ δ) := {q | R a0 q.1 q.2}
  have hsub : S ≤ holWeakBisimFunctional a0 S := by
    intro q hq
    rcases q with ⟨x, y⟩
    change R a0 x y at hq
    change holWeakBisimStep a0 S (x, y)
    rcases hR a0 x y hq with h1 | h2 | h3 | h4
    · rcases h1 with ⟨abs, abs', r, _, hx, hy⟩
      exact Or.inl ⟨r, hx, hy⟩
    · rcases h2 with ⟨abs, abs', e, k, k', ha0, hx, hy, hcase⟩
      have hp1 : a0.1 = abs := by rw [ha0]
      have hp2 : a0.2 = abs' := by rw [ha0]
      refine Or.inr (Or.inl ⟨e, k, k', hx, hy, ?_⟩)
      rcases hcase with hall | ⟨n, n', r, hrec⟩
      · refine Or.inl ?_
        intro l
        have hr : R a0 (k l) (k' l) := by
          rw [ha0]
          exact hall l
        exact hr
      · refine Or.inr ⟨n, n', r, fun l => ?_⟩
        rcases hrec l with hr | ⟨hl, hr'⟩
        · have hr' : R a0 (k l) (k' l) := by
            rw [ha0]
            exact hr
          exact Or.inl hr'
        · refine Or.inr ⟨?_, ?_⟩
          · rw [hp1]
            exact hl
          · rw [hp2]
            exact hr'
    · rcases h3 with ⟨abs, abs', n, n', r, ha0, hx, hy⟩
      have hp1 : a0.1 = abs := by rw [ha0]
      have hp2 : a0.2 = abs' := by rw [ha0]
      refine Or.inr (Or.inr (Or.inl ⟨n, n', r, ?_, ?_⟩))
      · rw [hp1]
        exact hx
      · rw [hp2]
        exact hy
    · rcases h4 with ⟨abs, abs', n, n', t, t', ha0, hx, hy, hrec⟩
      have hrec' : R a0 t t' := by
        rw [ha0]
        exact hrec
      exact Or.inr (Or.inr (Or.inr ⟨n, n', t, t', hx, hy, hrec'⟩))
  have hmem : (a1, a2) ∈ S := by
    simpa [S] using h0
  exact OrderHom.le_gfp (f := holWeakBisimFunctional a0) hsub hmem

/-- Original `weak_bisim_upfrom_abs_spin`: `spin` is weakly bisimilar to
    itself up to any abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "weak_bisim_upfrom_abs_spin" 1874]
theorem holWeakBisim_spin {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) :
    HolWeakBisimUpfromAbs (abs, abs')
      (holSpin (α := β) (ε := γ) (ρ := δ))
      (holSpin (α := β) (ε := γ) (ρ := δ)) := by
  refine holWeakBisimUpfromAbs_coind
    (R := fun _ x y => x = holSpin (α := β) (ε := γ) (ρ := δ) ∧
      y = holSpin (α := β) (ε := γ) (ρ := δ))
    ?_ (abs, abs')
    (holSpin (α := β) (ε := γ) (ρ := δ))
    (holSpin (α := β) (ε := γ) (ρ := δ)) ⟨rfl, rfl⟩
  intro a0 a1 a2 h
  rcases a0 with ⟨abs0, abs0'⟩
  rcases h with ⟨h1, h2⟩
  subst a1
  subst a2
  refine Or.inr (Or.inr (Or.inr ⟨abs0, abs0', 0, 0,
    holSpin (α := β) (ε := γ) (ρ := δ),
    holSpin (α := β) (ε := γ) (ρ := δ), rfl, ?_, ?_, ⟨rfl, rfl⟩⟩))
  · simpa only [Nat.zero_add, Function.iterate_one] using
      (holSpin_eq (α := β) (ε := γ) (ρ := δ))
  · simpa only [Nat.zero_add, Function.iterate_one] using
      (holSpin_eq (α := β) (ε := γ) (ρ := δ))

/-- Original `weak_bisim_upfrom_abs_tauL`: a leading Tau on the left preserves
    weak bisimulation up to an abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "weak_bisim_upfrom_abs_tauL" 1882]
theorem holWeakBisim_tauL {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t'' t''' : HolItree β γ δ)
    (h : HolWeakBisimUpfromAbs (abs, abs') t'' t''') :
    HolWeakBisimUpfromAbs (abs, abs') (tau t'') t''' := by
  have hc := holWeakBisimUpfromAbs_cases (abs, abs') h
  change (tau t'', t''') ∈ (holWeakBisimFunctional (abs, abs')).gfp
  rw [← OrderHom.map_gfp]
  change holWeakBisimStep (abs, abs')
    (holWeakBisimFunctional (abs, abs')).gfp (tau t'', t''')
  rcases hc with ⟨x, h1, h2⟩ | ⟨e, k, k', h1, h2, hcase⟩ |
    ⟨n, n', r, h1, h2⟩ | ⟨n, n', t0, t0', h1, h2, hrec⟩
  · exact Or.inl ⟨x, HolStripTau.tau h1, h2⟩
  · exact Or.inr (Or.inl ⟨e, k, k', HolStripTau.tau h1, h2, hcase⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨n + 1, n', r, ?_, h2⟩))
    rw [h1]
    exact (Function.iterate_succ_apply' tau (n + 1) ((abs, abs').1 r)).symm
  · refine Or.inr (Or.inr (Or.inr ⟨n + 1, n', t0, t0', ?_, h2, hrec⟩))
    rw [h1]
    exact (Function.iterate_succ_apply' tau (n + 1) t0).symm

/-- Original `weak_bisim_upfrom_abs_tauR`: a leading Tau on the right preserves
    weak bisimulation up to an abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "weak_bisim_upfrom_abs_tauR" 1898]
theorem holWeakBisim_tauR {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t'' t''' : HolItree β γ δ)
    (h : HolWeakBisimUpfromAbs (abs, abs') t'' t''') :
    HolWeakBisimUpfromAbs (abs, abs') t'' (tau t''') := by
  have hc := holWeakBisimUpfromAbs_cases (abs, abs') h
  change (t'', tau t''') ∈ (holWeakBisimFunctional (abs, abs')).gfp
  rw [← OrderHom.map_gfp]
  change holWeakBisimStep (abs, abs')
    (holWeakBisimFunctional (abs, abs')).gfp (t'', tau t''')
  rcases hc with ⟨x, h1, h2⟩ | ⟨e, k, k', h1, h2, hcase⟩ |
    ⟨n, n', r, h1, h2⟩ | ⟨n, n', t0, t0', h1, h2, hrec⟩
  · exact Or.inl ⟨x, h1, HolStripTau.tau h2⟩
  · exact Or.inr (Or.inl ⟨e, k, k', h1, HolStripTau.tau h2, hcase⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨n, n' + 1, r, h1, ?_⟩))
    rw [h2]
    exact (Function.iterate_succ_apply' tau (n' + 1) ((abs, abs').2 r)).symm
  · refine Or.inr (Or.inr (Or.inr ⟨n, n' + 1, t0, t0', h1, ?_, hrec⟩))
    rw [h2]
    exact (Function.iterate_succ_apply' tau (n' + 1) t0').symm

private theorem holWeakBisim_of_wbisim {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) {t t' : HolItree β γ δ}
    (h : HolWbisim t t') :
    HolWeakBisimUpfromAbs (abs, abs') t t' := by
  refine holWeakBisimUpfromAbs_coind
    (R := fun a0 x y => a0 = (abs, abs') ∧ HolWbisim x y)
    ?_ (abs, abs') t t' ⟨rfl, h⟩
  intro a0 a1 a2 hr
  rcases hr with ⟨ha0, hw⟩
  rcases (holWbisim_strip_tau_cases a1 a2).mp hw with
    ⟨h1, h2⟩ | ⟨r, hs1, hs2⟩ | ⟨e, k, k', hs1, hs2, hcont⟩
  · subst a1
    subst a2
    refine Or.inr (Or.inr (Or.inr ⟨abs, abs', 0, 0,
      holSpin (α := β) (ε := γ) (ρ := δ),
      holSpin (α := β) (ε := γ) (ρ := δ), ha0, ?_, ?_,
      ⟨rfl, holWbisim_refl _⟩⟩))
    · simpa only [Nat.zero_add, Function.iterate_one] using
        (holSpin_eq (α := β) (ε := γ) (ρ := δ))
    · simpa only [Nat.zero_add, Function.iterate_one] using
        (holSpin_eq (α := β) (ε := γ) (ρ := δ))
  · exact Or.inl ⟨abs, abs', r, ha0, hs1, hs2⟩
  · exact Or.inr (Or.inl ⟨abs, abs', e, k, k', ha0, hs1, hs2,
      Or.inl (fun l => ⟨rfl, hcont l⟩)⟩)

/-- Original `itree_wbisim_weak_upfrom_abs`: weak bisimilarity implies weak
    bisimulation up to the same abstraction. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "itree_wbisim_weak_upfrom_abs" 1989]
theorem holWbisim_weak_upfrom_abs {α β γ δ : Type}
    (t' t'' : HolItree α β γ) (abs : δ → HolItree α β γ)
    (h : HolWbisim t' t'') :
    HolWeakBisimUpfromAbs (abs, abs) t' t'' :=
  holWeakBisim_of_wbisim abs abs h

/-- Original `itree_wbisim_weak_bisim_upfrom_abs`: weak bisimilarity implies
    weak bisimulation up to any abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "itree_wbisim_weak_bisim_upfrom_abs" 2095]
theorem holWbisim_weak_bisim_upfrom_abs {α β γ δ : Type}
    (t t' : HolItree α β γ) (abs abs' : δ → HolItree α β γ)
    (h : HolWbisim t t') :
    HolWeakBisimUpfromAbs (abs, abs') t t' :=
  holWeakBisim_of_wbisim abs abs' h

/-- Original `weak_bisim_upfrom_cyclic_abs_FUNPOW_Tau`: both sides may be
    Tau-iterated independently while preserving weak bisimulation up to the
    abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "weak_bisim_upfrom_cyclic_abs_FUNPOW_Tau" 1914]
theorem holWeakBisim_funpow_tau {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t'' t''' : HolItree β γ δ)
    (n n' : Nat)
    (h : HolWeakBisimUpfromAbs (abs, abs') t'' t''') :
    HolWeakBisimUpfromAbs (abs, abs')
      ((tau^[n]) t'') ((tau^[n']) t''') := by
  have hc := holWeakBisimUpfromAbs_cases (abs, abs') h
  change ((tau^[n]) t'', (tau^[n']) t''') ∈
    (holWeakBisimFunctional (abs, abs')).gfp
  rw [← OrderHom.map_gfp]
  change holWeakBisimStep (abs, abs')
    (holWeakBisimFunctional (abs, abs')).gfp
    ((tau^[n]) t'', (tau^[n']) t''')
  rcases hc with ⟨x, h1, h2⟩ | ⟨e, k, k', h1, h2, hcase⟩ |
    ⟨n0, n0', r, h1, h2⟩ | ⟨n0, n0', t0, t0', h1, h2, hrec⟩
  · exact Or.inl ⟨x, holStripTau_funpow_strip_tau t'' (ret x) n h1,
      holStripTau_funpow_strip_tau t''' (ret x) n' h2⟩
  · exact Or.inr (Or.inl ⟨e, k, k',
      holStripTau_funpow_strip_tau t'' (vis e k) n h1,
      holStripTau_funpow_strip_tau t''' (vis e k') n' h2, hcase⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨n + n0, n' + n0', r, ?_, ?_⟩))
    · rw [h1, ← Function.iterate_add_apply]
      rw [show n + (n0 + 1) = (n + n0) + 1 by omega]
    · rw [h2, ← Function.iterate_add_apply]
      rw [show n' + (n0' + 1) = (n' + n0') + 1 by omega]
  · refine Or.inr (Or.inr (Or.inr
      ⟨n + n0, n' + n0', t0, t0', ?_, ?_, hrec⟩))
    · rw [h1, ← Function.iterate_add_apply]
      rw [show n + (n0 + 1) = (n + n0) + 1 by omega]
    · rw [h2, ← Function.iterate_add_apply]
      rw [show n' + (n0' + 1) = (n' + n0') + 1 by omega]

private theorem holWeakBisim_cyclic_to_wbisim {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ)
    (hcyc : ∀ r, HolWeakBisimUpfromAbs (abs, abs') (abs r) (abs' r))
    {t t' : HolItree β γ δ}
    (h : HolWeakBisimUpfromAbs (abs, abs') t t') : HolWbisim t t' := by
  refine holWbisim_coind_upto
    (R := fun x y => HolWeakBisimUpfromAbs (abs, abs') x y) ?_ t t' h
  intro x y hxy
  rcases holWeakBisimUpfromAbs_cases (abs, abs') hxy with
    ⟨r, h1, h2⟩ | ⟨e, k, k', h1, h2, hcase⟩ |
    ⟨n, n', r, h1, h2⟩ | ⟨n, n', t0, t0', h1, h2, hrec⟩
  · exact Or.inr (Or.inr (Or.inl ⟨r, h1, h2⟩))
  · refine Or.inr (Or.inl ⟨e, k, k', h1, h2, fun l => ?_⟩)
    rcases hcase with hall | ⟨n, n', r, hrec⟩
    · exact Or.inl (hall l)
    · rcases hrec l with hw | ⟨hkl, hkl'⟩
      · exact Or.inl hw
      · have hlift := holWeakBisim_funpow_tau abs abs' (abs r) (abs' r)
          n n' (hcyc r)
        rw [hkl, hkl'] at hlift
        exact Or.inl hlift
  · refine Or.inl ⟨(tau^[n]) (abs r), (tau^[n']) (abs' r), ?_, ?_, ?_⟩
    · rw [h1, Function.iterate_succ_apply']
    · rw [h2, Function.iterate_succ_apply']
    · exact Or.inl (holWeakBisim_funpow_tau abs abs'
        (abs r) (abs' r) n n' (hcyc r))
  · refine Or.inl ⟨(tau^[n]) t0, (tau^[n']) t0', ?_, ?_, ?_⟩
    · rw [h1, Function.iterate_succ_apply']
    · rw [h2, Function.iterate_succ_apply']
    · exact Or.inl (holWeakBisim_funpow_tau abs abs'
        t0 t0' n n' hrec)

/-- Original `cyclic_weak_bisim_upfrom_abs_weak_upfrom`: cyclic weak
    bisimulation up to an abstraction pair plus one step gives weak
    bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "cyclic_weak_bisim_upfrom_abs_weak_upfrom" 2074]
theorem holWeakBisim_cyclic_weak {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ) (t t' : HolItree β γ δ)
    (h : (∀ r, HolWeakBisimUpfromAbs (abs, abs') (abs r) (abs' r)) ∧
      HolWeakBisimUpfromAbs (abs, abs') t t') : HolWbisim t t' := by
  rcases h with ⟨hcyc, hw⟩
  exact holWeakBisim_cyclic_to_wbisim abs abs' hcyc hw

/-- Original `weak_bisim_upfrom_weak_abs`: for equal abstractions the weak
    bisimulation up to the abstraction is weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "weak_bisim_upfrom_weak_abs" 2015]
theorem holWeakBisim_weak_abs {α β γ δ : Type}
    (abs : α → HolItree β γ δ) (t t' : HolItree β γ δ) :
    HolWeakBisimUpfromAbs (abs, abs) t t' ↔ HolWbisim t t' := by
  constructor
  · intro h
    exact holWeakBisim_cyclic_to_wbisim abs abs
      (fun r => holWbisim_weak_bisim_upfrom_abs (abs r) (abs r)
        abs abs (holWbisim_refl (abs r))) h
  · intro h
    exact holWbisim_weak_upfrom_abs t t' abs h

/-- Original `cyclic_weak_bisim_upfrom_abs`: cyclic weak bisimulation up to an
    abstraction pair is pointwise weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "cyclic_weak_bisim_upfrom_abs" 2045]
theorem holWeakBisim_cyclic {α β γ δ : Type}
    (abs : α → HolItree β γ δ) (abs' : α → HolItree β γ δ) :
    (∀ r, HolWeakBisimUpfromAbs (abs, abs') (abs r) (abs' r)) ↔
      ∀ r, HolWbisim (abs r) (abs' r) := by
  constructor
  · intro hcyc r
    exact holWeakBisim_cyclic_to_wbisim abs abs' hcyc (hcyc r)
  · intro hw r
    exact holWbisim_weak_bisim_upfrom_abs (abs r) (abs' r) abs abs' (hw r)

private theorem holWeakBisim_step_of_wbisim {α β γ δ : Type}
    (abs abs' : α → HolItree β γ δ)
    (a0 : (α → HolItree β γ δ) × (α → HolItree β γ δ))
    (ha0 : a0 = (abs, abs'))
    (R : ((α → HolItree β γ δ) × (α → HolItree β γ δ)) →
      HolItree β γ δ → HolItree β γ δ → Prop)
    (hR : ∀ x y, HolWeakBisimUpfromAbs (abs, abs') x y → R (abs, abs') x y)
    {x y : HolItree β γ δ}
    (h : HolWeakBisimUpfromAbs (abs, abs') x y) :
    (∃ (a b : α → HolItree β γ δ) (x0 : δ),
      a0 = (a, b) ∧ HolStripTau x (ret x0) ∧
        HolStripTau y (ret x0)) ∨
    (∃ (a b : α → HolItree β γ δ) (e : γ)
      (k k' : β → HolItree β γ δ),
      a0 = (a, b) ∧ HolStripTau x (vis e k) ∧
        HolStripTau y (vis e k') ∧
        ((∀ l, R (a, b) (k l) (k' l)) ∨
          ∃ (n n' : Nat) (r : α),
            ∀ l, R (a, b) (k l) (k' l) ∨
              ((tau^[n]) (a r) = k l ∧ (tau^[n']) (b r) = k' l))) ∨
    (∃ (a b : α → HolItree β γ δ) (n n' : Nat) (r : α),
      a0 = (a, b) ∧ x = (tau^[n + 1]) (a r) ∧
        y = (tau^[n' + 1]) (b r)) ∨
    ∃ (a b : α → HolItree β γ δ) (n n' : Nat)
      (t t' : HolItree β γ δ),
      a0 = (a, b) ∧ x = (tau^[n + 1]) t ∧
        y = (tau^[n' + 1]) t' ∧ R (a, b) t t' := by
  rcases holWeakBisimUpfromAbs_cases (abs, abs') h with
    ⟨x0, hx, hy⟩ | ⟨e, k, k', hx, hy, hcase⟩ |
    ⟨n, n', r, hx, hy⟩ | ⟨n, n', t, t', hx, hy, hrec⟩
  · exact Or.inl ⟨abs, abs', x0, ha0, hx, hy⟩
  · refine Or.inr (Or.inl ⟨abs, abs', e, k, k', ha0, hx, hy, ?_⟩)
    rcases hcase with hall | ⟨n, n', r, hrec⟩
    · exact Or.inl (fun l => hR _ _ (hall l))
    · refine Or.inr ⟨n, n', r, fun l => ?_⟩
      rcases hrec l with hmem | hpair
      · exact Or.inl (hR _ _ hmem)
      · exact Or.inr hpair
  · exact Or.inr (Or.inr (Or.inl ⟨abs, abs', n, n', r, ha0, hx, hy⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨abs, abs', n, n', t, t', ha0, hx, hy, hR _ _ hrec⟩))

/-- Original `weak_bisim_upfrom_abs_wbisim_bind`: weakly bisimilar trees bound
    to weakly bisimilar continuations remain weakly bisimilar up to the
    abstraction pair. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml"
  "weak_bisim_upfrom_abs_wbisim_bind" 1938]
theorem holWeakBisim_wbisim_bind {α β γ δ ε : Type}
    (t t' : HolItree α β γ)
    (abs abs' : δ → HolItree α β ε)
    (k k' : γ → HolItree α β ε)
    (h : HolWbisim t t' ∧
      ∀ r, HolWeakBisimUpfromAbs (abs, abs') (k r) (k' r)) :
    HolWeakBisimUpfromAbs (abs, abs') (holBind t k) (holBind t' k') := by
  rcases h with ⟨hwt, hk⟩
  let R : ((δ → HolItree α β ε) × (δ → HolItree α β ε)) →
      HolItree α β ε → HolItree α β ε → Prop := fun ap x y =>
    ap = (abs, abs') ∧
      ((∃ (u v : HolItree α β γ),
        x = holBind u k ∧ y = holBind v k' ∧ HolWbisim u v) ∨
        HolWeakBisimUpfromAbs (abs, abs') x y)
  refine holWeakBisimUpfromAbs_coind (R := R) ?_ (abs, abs')
    (holBind t k) (holBind t' k')
    ⟨rfl, Or.inl ⟨t, t', rfl, rfl, hwt⟩⟩
  intro a0 a1 a2 hR
  rcases hR with ⟨ha0, hcase⟩
  rcases hcase with ⟨u, v, ha1, ha2, hw⟩ | hH
  · subst a1
    subst a2
    rcases (holWbisim_strip_tau_cases u v).mp hw with
      ⟨hu, hv⟩ | ⟨r, hsu, hsv⟩ | ⟨e, ku, kv, hsu, hsv, hkc⟩
    · rw [hu, hv, holBind_spin, holBind_spin]
      refine Or.inr (Or.inr (Or.inr
        ⟨abs, abs', 0, 0, holSpin, holSpin, ha0, ?_, ?_, ?_⟩))
      · simpa only [Nat.zero_add, Function.iterate_one] using holSpin_eq
      · simpa only [Nat.zero_add, Function.iterate_one] using holSpin_eq
      · exact ⟨rfl, Or.inr (holWeakBisim_spin abs abs')⟩
    · obtain ⟨n, hn⟩ := holStripTau_funpow u (ret r) hsu
      obtain ⟨m, hm⟩ := holStripTau_funpow v (ret r) hsv
      have hH' : HolWeakBisimUpfromAbs (abs, abs')
          (holBind u k) (holBind v k') := by
        rw [hn, hm, holBind_funpow, holBind_funpow, holBind_ret, holBind_ret]
        exact holWeakBisim_funpow_tau abs abs'
          (k r) (k' r) n m (hk r)
      exact holWeakBisim_step_of_wbisim abs abs' a0 ha0 R
        (fun x y hb => ⟨rfl, Or.inr hb⟩) hH'
    · obtain ⟨n, hn⟩ := holStripTau_funpow u (vis e ku) hsu
      obtain ⟨m, hm⟩ := holStripTau_funpow v (vis e kv) hsv
      have hbindu : holBind u k =
          (tau^[n]) (vis e (fun l => holBind (ku l) k)) := by
        rw [hn, holBind_funpow, holBind_vis]
      have hbindv : holBind v k' =
          (tau^[m]) (vis e (fun l => holBind (kv l) k')) := by
        rw [hm, holBind_funpow, holBind_vis]
      have hstripu : HolStripTau (holBind u k)
          (vis e (fun l => holBind (ku l) k)) := by
        rw [hbindu]
        exact holStripTau_funpow_cancel _ n
          (fun u hu =>
            (itree_distinct.2.2 u e (fun l => holBind (ku l) k)) hu.symm)
      have hstripv : HolStripTau (holBind v k')
          (vis e (fun l => holBind (kv l) k')) := by
        rw [hbindv]
        exact holStripTau_funpow_cancel _ m
          (fun u hu =>
            (itree_distinct.2.2 u e (fun l => holBind (kv l) k')) hu.symm)
      refine Or.inr (Or.inl ⟨abs, abs', e,
        (fun l => holBind (ku l) k), (fun l => holBind (kv l) k'),
        ha0, hstripu, hstripv, ?_⟩)
      refine Or.inl ?_
      intro l
      exact ⟨rfl, Or.inl ⟨ku l, kv l, rfl, rfl, hkc l⟩⟩
  · exact holWeakBisim_step_of_wbisim abs abs' a0 ha0 R
      (fun x y hb => ⟨rfl, Or.inr hb⟩) hH

/-! ## Relation to tauless itrees: `untau` -/

open Classical in
noncomputable def holUntauStep {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolDivItreeNext α ε ρ (HolItree α ε ρ) :=
  match holOptionSome (fun t' => HolStripTau t t') with
  | none => .div
  | some t' =>
      itreeCase t'
        (fun v => .ret v)
        (fun _ => .div)
        (fun e k => .vis e k)

/-- HOL `untau_def` (`itreeTauScript.sml:1306-1311`): `untau` maps a tree to
    the Div-carrying tree of its stripped non-silent observation. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "untau_def" 1306
  (total_function_inhabitants := [ρ])]
noncomputable def holUntau {α ε ρ : Type} [Nonempty ρ] :
    HolItree α ε ρ → HolDivItree α ε ρ :=
  holDivUnfold holUntauStep

private theorem holUntau_apply {α ε ρ : Type} [Nonempty ρ]
    (t : HolItree α ε ρ) :
    holUntau t =
      match holUntauStep t with
      | .ret r => holDivTreeRet r
      | .div => holDivDiv
      | .vis e g => holDivVis e (fun a => holUntau (g a)) := by
  unfold holUntau
  rw [holDivUnfold_eq]
  cases hs : holUntauStep t with
  | ret r => rfl
  | div => rfl
  | vis e g => rfl

private theorem holUntauStep_of_stripTau {α ε ρ : Type}
    {t t' : HolItree α ε ρ} (h : HolStripTau t t') :
    holUntauStep (α := α) (ε := ε) (ρ := ρ) t =
      itreeCase t'
        (fun v => HolDivItreeNext.ret v)
        (fun _ => HolDivItreeNext.div)
        (fun e k => HolDivItreeNext.vis e k) := by
  have hopt : holOptionSome (fun x => HolStripTau t x) = some t' :=
    (holOptionSome_eq_some_iff (fun x => HolStripTau t x)
      (fun x y hx hy => holStripTau_inj t x y ⟨hx, hy⟩) t').mpr h
  unfold holUntauStep
  simp only [hopt]

private theorem holUntauStep_ret_of_stripTau {α ε ρ : Type}
    {t : HolItree α ε ρ} {v : ρ} (h : HolStripTau t (ret v)) :
    holUntauStep t = .ret v := by
  rw [holUntauStep_of_stripTau h, itreeCase_ret]

private theorem holUntauStep_vis_of_stripTau {α ε ρ : Type}
    {t : HolItree α ε ρ} {e : ε} {k : α → HolItree α ε ρ}
    (h : HolStripTau t (vis e k)) :
    holUntauStep t = .vis e k := by
  rw [holUntauStep_of_stripTau h, itreeCase_vis]

private theorem holUntauStep_ret_strip {α ε ρ : Type}
    {t : HolItree α ε ρ} {v : ρ} (h : holUntauStep t = .ret v) :
    HolStripTau t (ret v) := by
  unfold holUntauStep at h
  cases hopt : holOptionSome (fun t' => HolStripTau t t') with
  | none =>
      simp only [hopt] at h
      cases h
  | some t' =>
      simp only [hopt] at h
      rcases itree_cases t' with ⟨v0, rfl⟩ | ⟨u, rfl⟩ | ⟨e, k, rfl⟩
      · rw [itreeCase_ret] at h
        injection h with hv
        subst hv
        exact holOptionSome_some hopt
      · rw [itreeCase_tau] at h
        cases h
      · rw [itreeCase_vis] at h
        cases h

private theorem holUntauStep_vis_strip {α ε ρ : Type}
    {t : HolItree α ε ρ} {e : ε} {k : α → HolItree α ε ρ}
    (h : holUntauStep t = .vis e k) :
    HolStripTau t (vis e k) := by
  unfold holUntauStep at h
  cases hopt : holOptionSome (fun t' => HolStripTau t t') with
  | none =>
      simp only [hopt] at h
      cases h
  | some t' =>
      simp only [hopt] at h
      rcases itree_cases t' with ⟨v0, rfl⟩ | ⟨u, rfl⟩ | ⟨e0, k0, rfl⟩
      · rw [itreeCase_ret] at h
        cases h
      · rw [itreeCase_tau] at h
        cases h
      · rw [itreeCase_vis] at h
        injection h with he hk
        subst he
        subst hk
        exact holOptionSome_some hopt

private theorem holUntauStep_div_spin {α ε ρ : Type}
    {t : HolItree α ε ρ} (h : holUntauStep t = .div) :
    t = holSpin := by
  unfold holUntauStep at h
  cases hopt : holOptionSome (fun t' => HolStripTau t t') with
  | none => exact holStripTau_spin t (holOptionSome_none hopt)
  | some t' =>
      simp only [hopt] at h
      rcases itree_cases t' with ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨e, k, rfl⟩
      · rw [itreeCase_ret] at h
        cases h
      · exact absurd (holOptionSome_some hopt) (holStripTau_not_tau t u)
      · rw [itreeCase_vis] at h
        cases h

private theorem holUntau_eq_ret_of_stripTau {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} {v : ρ} (h : HolStripTau t (ret v)) :
    holUntau t = holDivTreeRet v := by
  rw [holUntau_apply]
  simp only [holUntauStep_ret_of_stripTau h]

private theorem holUntau_eq_vis_of_stripTau {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} {e : ε} {k : α → HolItree α ε ρ}
    (h : HolStripTau t (vis e k)) :
    holUntau t = holDivVis e (fun a => holUntau (k a)) := by
  rw [holUntau_apply]
  simp only [holUntauStep_vis_of_stripTau h]

private theorem stripTau_of_untau_eq_ret {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} {v : ρ}
    (h : holUntau t = holDivTreeRet v) :
    HolStripTau t (ret v) := by
  have hs := h
  rw [holUntau_apply] at hs
  cases hstep : holUntauStep t with
  | ret r =>
      simp only [hstep] at hs
      have hr : r = v := (holDivRet_inj r v).mp hs
      subst hr
      exact holUntauStep_ret_strip hstep
  | div =>
      simp only [hstep] at hs
      exact absurd hs.symm (holDivItree_distinct.1 v)
  | vis e g =>
      simp only [hstep] at hs
      exact absurd hs.symm (holDivItree_distinct.2.1 v (fun a => holUntau (g a)) e)

private theorem stripTau_of_untau_eq_vis {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} {e : ε} {k : α → HolDivItree α ε ρ}
    (h : holUntau t = holDivVis e k) :
    ∃ k' : α → HolItree α ε ρ,
      HolStripTau t (vis e k') ∧ ∀ a, holUntau (k' a) = k a := by
  have hs := h
  rw [holUntau_apply] at hs
  cases hstep : holUntauStep t with
  | ret r =>
      simp only [hstep] at hs
      exact absurd hs (holDivItree_distinct.2.1 r k e)
  | div =>
      simp only [hstep] at hs
      exact absurd hs (holDivItree_distinct.2.2 k e)
  | vis e' g =>
      simp only [hstep] at hs
      obtain ⟨he, hg⟩ :=
        (holDivVis_inj e' (fun a => holUntau (g a)) e k).mp hs
      subst he
      exact ⟨g, holUntauStep_vis_strip hstep, fun a => congrFun hg a⟩

private theorem holUntauStep_div_of_untau_eq_div {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} (h : holUntau t = holDivDiv) :
    holUntauStep t = .div := by
  have hs := h
  rw [holUntau_apply] at hs
  cases hstep : holUntauStep t with
  | ret r =>
      simp only [hstep] at hs
      exact absurd hs (holDivItree_distinct.1 r)
  | div => rfl
  | vis e g =>
      simp only [hstep] at hs
      exact absurd hs.symm
        (holDivItree_distinct.2.2 (fun a => holUntau (g a)) e)

private theorem untau_eq_div_spin {α ε ρ : Type} [Nonempty ρ]
    {t : HolItree α ε ρ} (h : holUntau t = holDivDiv) :
    t = holSpin :=
  holUntauStep_div_spin (holUntauStep_div_of_untau_eq_div h)

/-- HOL `untau_spin` (`itreeTauScript.sml:1323-1330`): the image of `spin` is
    divergence. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "untau_spin" 1323
  (total_function_inhabitants := [ρ])]
theorem holUntau_spin {α ε ρ : Type} [Nonempty ρ] :
    holUntau (holSpin (α := α) (ε := ε) (ρ := ρ)) =
      holDivDiv (α := α) (ε := ε) (ρ := ρ) := by
  have hopt : holOptionSome
      (fun t' => HolStripTau (holSpin (α := α) (ε := ε) (ρ := ρ)) t') = none := by
    cases h : holOptionSome
        (fun t' => HolStripTau (holSpin (α := α) (ε := ε) (ρ := ρ)) t') with
    | none => rfl
    | some t' =>
        exact absurd (holOptionSome_some h) (holSpin_strip_tau t')
  rw [holUntau_apply]
  simp only [holUntauStep, hopt]

/-- HOL `untau_IMP_wbisim` (`itreeTauScript.sml:1332-1346`): equal `untau`
    images imply weak bisimilarity. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "untau_IMP_wbisim" 1332
  (total_function_inhabitants := [ρ])]
theorem holUntau_IMP_wbisim {α ε ρ : Type} [Nonempty ρ]
    (t t' : HolItree α ε ρ) :
    holUntau t = holUntau t' → HolWbisim t t' := by
  intro hEq
  refine holWbisim_strong_coind
    (R := fun x y => holUntau x = holUntau y) ?_ t t' hEq
  intro x y hxy
  have hx := hxy
  rw [holUntau_apply, holUntau_apply] at hx
  cases hxs : holUntauStep x with
  | ret rx =>
      simp only [hxs] at hx
      cases hys : holUntauStep y with
      | ret ry =>
          simp only [hys] at hx
          have hr : rx = ry := (holDivRet_inj rx ry).mp hx
          subst hr
          exact Or.inr (Or.inr ⟨rx, holUntauStep_ret_strip hxs,
            holUntauStep_ret_strip hys⟩)
      | div =>
          simp only [hys] at hx
          exact absurd hx (holDivItree_distinct.1 rx)
      | vis ey gy =>
          simp only [hys] at hx
          exact absurd hx (holDivItree_distinct.2.1 rx
            (fun a => holUntau (gy a)) ey)
  | div =>
      simp only [hxs] at hx
      have hxspin : x = holSpin := holUntauStep_div_spin hxs
      cases hys : holUntauStep y with
      | ret ry =>
          simp only [hys] at hx
          exact absurd hx.symm (holDivItree_distinct.1 ry)
      | div =>
          have hyspin : y = holSpin := holUntauStep_div_spin hys
          refine Or.inl ⟨holSpin, holSpin, ?_, ?_, Or.inl rfl⟩
          · exact hxspin.trans holSpin_eq
          · exact hyspin.trans holSpin_eq
      | vis ey gy =>
          simp only [hys] at hx
          exact absurd hx (holDivItree_distinct.2.2
            (fun a => holUntau (gy a)) ey)
  | vis ex gx =>
      simp only [hxs] at hx
      cases hys : holUntauStep y with
      | ret ry =>
          simp only [hys] at hx
          exact absurd hx.symm (holDivItree_distinct.2.1 ry
            (fun a => holUntau (gx a)) ex)
      | div =>
          simp only [hys] at hx
          exact absurd hx.symm (holDivItree_distinct.2.2
            (fun a => holUntau (gx a)) ex)
      | vis ey gy =>
          simp only [hys] at hx
          obtain ⟨he, hg⟩ :=
            (holDivVis_inj ex (fun a => holUntau (gx a)) ey
              (fun a => holUntau (gy a))).mp hx
          subst he
          refine Or.inr (Or.inl ⟨ex, gx, gy, holUntauStep_vis_strip hxs,
            holUntauStep_vis_strip hys, ?_⟩)
          intro r
          exact Or.inl (congrFun hg r)

/-- HOL `wbisim_IMP_untau` (`itreeTauScript.sml:1348-1390`): weak bisimilarity
    implies equal `untau` images. -/
@[hol "HOL/src/coalgebras/itreeTauScript.sml" "wbisim_IMP_untau" 1348
  (total_function_inhabitants := [ρ])]
theorem holWbisim_IMP_untau {α ε ρ : Type} [Nonempty ρ]
    (t t' : HolItree α ε ρ) :
    HolWbisim t t' → holUntau t = holUntau t' := by
  intro hw
  refine (holDivBisimulation (holUntau t) (holUntau t')).mpr ?_
  refine ⟨fun a b => ∃ (t2 t3 : HolItree α ε ρ),
      HolWbisim t2 t3 ∧ a = holUntau t2 ∧ b = holUntau t3,
    ⟨t, t', hw, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro x b ⟨t2, t3, hw23, ha, hb⟩
    have ha' : holUntau t2 = holDivTreeRet x := ha.symm
    have hs2 : HolStripTau t2 (ret x) := stripTau_of_untau_eq_ret ha'
    have hs3 : HolStripTau t3 (ret x) :=
      holWbisim_strip_tau_Ret t2 t3 x ⟨hw23, hs2⟩
    have hbu : holUntau t3 = holDivTreeRet x :=
      holUntau_eq_ret_of_stripTau hs3
    exact hb.trans hbu
  · intro b ⟨t2, t3, hw23, ha, hb⟩
    have ha' : holUntau t2 = holDivDiv := ha.symm
    have h2spin : t2 = holSpin := untau_eq_div_spin ha'
    have hwSt : HolWbisim (holSpin (α := α) (ε := ε) (ρ := ρ)) t3 := by
      rw [← h2spin]
      exact hw23
    have hw3s : HolWbisim t3 (holSpin (α := α) (ε := ε) (ρ := ρ)) :=
      holWbisim_sym _ _ hwSt
    have h3spin : t3 = holSpin := (holWbisim_spin_eq t3).mp hw3s
    have hbu : holUntau t3 = holDivDiv := by
      rw [h3spin]
      exact holUntau_spin
    exact hb.trans hbu
  · intro a f b ⟨t2, t3, hw23, ha, hb⟩
    have ha' : holUntau t2 = holDivVis a f := ha.symm
    obtain ⟨k, hst2, hcont⟩ := stripTau_of_untau_eq_vis ha'
    obtain ⟨k', hst3, hwcont⟩ :=
      holWbisim_strip_tau_Vis t2 t3 a k ⟨hw23, hst2⟩
    refine ⟨fun s => holUntau (k' s), ?_, ?_⟩
    · have hbu : holUntau t3 =
          holDivVis a (fun s => holUntau (k' s)) :=
        holUntau_eq_vis_of_stripTau hst3
      exact hb.trans hbu
    · intro s
      exact ⟨k s, k' s, hwcont s, (hcont s).symm, rfl⟩

end Flapjack
