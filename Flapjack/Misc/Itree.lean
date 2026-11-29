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
  | cons y rest => cases y <;> rfl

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
          | cons y rest => cases y <;> rfl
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

end Flapjack
