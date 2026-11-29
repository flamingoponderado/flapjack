module

public import Flapjack.HolRef
public import Mathlib.Data.List.Basic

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
inductive HolItreeEl (ε ρ : Type) where
  | event (e : ε)
  | ret (r : ρ)
  | silence
  deriving DecidableEq, Repr

/-- HOL `path_ok` (`itreeTauScript.sml:38-46`): a path may not continue past a
    `Return`, `Silence` consumes no input, and `Event` consumes one input. -/
def holPathOk {α ε ρ : Type} (path : List (Option α))
    (f : List (Option α) → HolItreeEl ε ρ) : Prop :=
  ∀ xs y ys, path = xs ++ y :: ys →
    match f xs with
    | .ret _ => False
    | .silence => y = none
    | .event _ => y.isSome

/-- HOL `itree_rep_ok` (`itreeTauScript.sml:48-52`): every bad path leads to
    the `Silence` element. -/
def HolItreeRepOk {α ε ρ : Type} (f : List (Option α) → HolItreeEl ε ρ) : Prop :=
  ∀ path, ¬ holPathOk path f → f path = .silence

/-- HOL `itree` (`itreeTauScript.sml:65-72`, `new_type_definition`): a path
    function together with `itree_rep_ok`. -/
structure HolItree (α ε ρ : Type) where
  rep : List (Option α) → HolItreeEl ε ρ
  ok : HolItreeRepOk rep

/-- HOL `Ret_rep_def` (`itreeTauScript.sml:96-99`). -/
def holRetRep {α ε ρ : Type} (x : ρ) : List (Option α) → HolItreeEl ε ρ
  | [] => .ret x
  | _ :: _ => .silence

/-- HOL `Tau_rep_def` (`itreeTauScript.sml:101-105`). -/
def holTauRep {α ε ρ : Type} (f : List (Option α) → HolItreeEl ε ρ) :
    List (Option α) → HolItreeEl ε ρ
  | [] => .silence
  | none :: rest => f rest
  | some _ :: _ => .silence

/-- HOL `Vis_rep_def` (`itreeTauScript.sml:107-113`). -/
def holVisRep {α ε ρ : Type} (e : ε) (g : α → List (Option α) → HolItreeEl ε ρ) :
    List (Option α) → HolItreeEl ε ρ
  | [] => .event e
  | none :: _ => .silence
  | some a :: rest => g a rest

theorem holRetRep_ok {α ε ρ : Type} (x : ρ) : HolItreeRepOk (holRetRep (α := α) (ε := ε) x) := by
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

theorem holTauRep_ok {α ε ρ : Type} {f : List (Option α) → HolItreeEl ε ρ}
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

theorem holVisRep_ok {α ε ρ : Type} (e : ε)
    {g : α → List (Option α) → HolItreeEl ε ρ}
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

/-- HOL `Ret_def` (`itreeTauScript.sml:116-118`). -/
def ret {α ε ρ : Type} (x : ρ) : HolItree α ε ρ :=
  ⟨holRetRep x, holRetRep_ok x⟩

/-- HOL `Tau_def` (`itreeTauScript.sml:120-122`). -/
def tau {α ε ρ : Type} (t : HolItree α ε ρ) : HolItree α ε ρ :=
  ⟨holTauRep t.rep, holTauRep_ok t.ok⟩

/-- HOL `Vis_def` (`itreeTauScript.sml:124-126`). -/
def vis {α ε ρ : Type} (e : ε) (g : α → HolItree α ε ρ) : HolItree α ε ρ :=
  ⟨holVisRep e (fun a => (g a).rep), holVisRep_ok e (fun a => (g a).ok)⟩

/-- Structure equality from rep equality (HOL `itree_rep_11`, right-to-left):
    the invariant is a `Prop`, so proof irrelevance applies. -/
theorem ext_rep {α ε ρ : Type} {t u : HolItree α ε ρ} (h : t.rep = u.rep) : t = u := by
  cases t with
  | mk rep ok =>
    cases u with
    | mk rep' ok' =>
      exact (HolItree.mk.injEq rep ok rep' ok').mpr (by simpa using h)

@[simp] theorem holRetRep_nil {α ε ρ : Type} (x : ρ) :
    holRetRep (α := α) (ε := ε) x [] = .ret x := rfl

@[simp] theorem holRetRep_cons {α ε ρ : Type} (x : ρ) (y : Option α)
    (rest : List (Option α)) :
    holRetRep (α := α) (ε := ε) x (y :: rest) = .silence := rfl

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
    right; left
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
    right; right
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
inductive HolItreeNext (α ε ρ seed : Type) where
  | ret (r : ρ)
  | tau (s : seed)
  | vis (e : ε) (g : α → seed)

/-- HOL `itree_unfold_path_def` (`itreeTauScript.sml:385-399`): the rep of the
    corecursion at a path. -/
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

/-- HOL `itree_rep_abs_itree_unfold_path` (`itreeTauScript.sml:407-427`): the
    corecursion rep satisfies `itree_rep_ok`. -/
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

/-! ## Bind: `itree_bind` -/

/-- The root observation of a tree: `itree_CASE` read at the empty path, with
    the continuation trees rebuilt from the rep. -/
def holFirstStep {α ε ρ : Type} (t : HolItree α ε ρ) :
    HolItreeNext α ε ρ (HolItree α ε ρ) :=
  match t.rep [] with
  | .ret r => .ret r
  | .event e => .vis e (fun a => ⟨fun p => t.rep (some a :: p), visTail_ok t a⟩)
  | .silence => .tau ⟨fun p => t.rep (none :: p), tauTail_ok t⟩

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

theorem holUnfold_bindNext_inr {α ε ρ δ : Type} (k : δ → HolItree α ε ρ)
    (u : HolItree α ε ρ) : holUnfold (holBindNext k) (.inr u) = u := by
  apply ext_rep
  funext path
  exact holUnfoldPath_bindNext_inr k u path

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

end Flapjack
