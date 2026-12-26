module

public import Flapjack.HolRef
public import Flapjack.HolArb
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

@[expose] public section

/-!
# HOL `itreeScript` (the Div-carrying, Tau-free interaction tree)

Carrier rendering of HOL `HOL/src/coalgebras/itreeScript.sml`'s `itree`, a
`new_type_definition` over `itree_rep = 'a list -> (ε, ρ) itree_el` restricted
by `path_ok` and `itree_rep_ok`.  `HolDivItreeEl` has HOL's three constructors
`event`/`ret`/`stuck`.  HOL writes `Return ARB` on bad paths, rendered as
`.ret (holArb ρ)` with the inhabitedness witness carried by `HolDivItree` and
recorded on the tagged declarations via `total_function_inhabitants`.  This is
the same path-function carrier construction as `Flapjack/Misc/Itree.lean`.
-/

namespace Flapjack

/-- HOL `itree_el` (`itreeScript.sml:39-41`): visible event, return, or stuck
    (root divergence). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_el" 40]
inductive HolDivItreeEl (ε ρ : Type) where
  | event (e : ε)
  | ret (r : ρ)
  | stuck

/-- HOL `path_ok` (`itreeScript.sml:46-52`): before every element of the path
    the observation must be an event (not stuck or a return). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "path_ok_def" 46]
def holDivPathOk {α ε ρ : Type} (path : List α)
    (f : List α → HolDivItreeEl ε ρ) : Prop :=
  ∀ xs y ys, path = xs ++ y :: ys →
    f xs ≠ .stuck ∧ (∀ z, f xs ≠ .ret z)

/-- HOL `itree_rep_ok` (`itreeScript.sml:54-58`): every bad path leads to the
    unspecified return `Return ARB`, rendered by `holArb`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_def" 54
  (total_function_inhabitants := [ρ])]
def HolDivItreeRepOk {α ε ρ : Type} [Nonempty ρ]
    (f : List α → HolDivItreeEl ε ρ) : Prop :=
  ∀ path, ¬ holDivPathOk path f → f path = .ret (holArb ρ)

/-- HOL `itree` (`itreeScript.sml:66-72`, `new_type_definition`): a path
    function with the rep invariant. -/
structure HolDivItree (α ε ρ : Type) [Nonempty ρ] where
  rep : List α → HolDivItreeEl ε ρ
  ok : HolDivItreeRepOk rep

theorem holDivItree_ext_rep {α ε ρ : Type} [Nonempty ρ]
    {t u : HolDivItree α ε ρ} (h : t.rep = u.rep) : t = u := by
  cases t with
  | mk rep ok =>
    cases u with
    | mk rep' ok' =>
      exact (HolDivItree.mk.injEq rep ok rep' ok').mpr (by simpa using h)

/-- HOL's generated `itree_abs` (`itreeScript.sml:68-71`,
    `define_new_type_bijections`): makes a Div-itree from a rep. On invalid
    reps the Lean helper returns the all-`Return ARB` tree. -/
noncomputable def holDivItreeAbs {α ε ρ : Type} [Nonempty ρ]
    (f : List α → HolDivItreeEl ε ρ) : HolDivItree α ε ρ := by
  classical
  exact if h : HolDivItreeRepOk f then ⟨f, h⟩
    else
      ⟨fun _ => .ret (holArb ρ), by
        intro path hbad
        rfl⟩

private theorem holDivItreeAbs_rep_of_ok {α ε ρ : Type} [Nonempty ρ]
    (f : List α → HolDivItreeEl ε ρ) (h : HolDivItreeRepOk f) :
    (holDivItreeAbs f).rep = f := by
  unfold holDivItreeAbs
  rw [dite_eq_left h]

/-- HOL `type_inhabited` (`itreeScript.sml:60`, `[local]`), the witness used
    by HOL's `new_type_definition` for `itree`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "type_inhabited" 60
  (total_function_inhabitants := [ρ])]
theorem holDivItree_type_inhabited {α ε ρ : Type} [Nonempty ρ] :
    ∃ f : List α → HolDivItreeEl ε ρ, HolDivItreeRepOk f := by
  refine ⟨fun _ => .ret (holArb ρ), ?_⟩
  intro path hbad
  rfl

/-- HOL `itree_rep_ok_itree_rep` (`itreeScript.sml:80`, `[local]`): the
    invariant holds for the representative of every tree. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_itree_rep" 80
  (total_function_inhabitants := [ρ])]
theorem holDivItree_rep_ok_itree_rep {α ε ρ : Type} [Nonempty ρ]
    (t : HolDivItree α ε ρ) : HolDivItreeRepOk t.rep :=
  t.ok

/-- HOL `itree_abs_11` (`itreeScript.sml:86`, `[local]`): abstraction is
    injective on representatives satisfying the invariant. Proof length: HOL 1
    line; Lean 9 proof lines plus the 2-line private `holDivItreeAbs_rep_of_ok`
    helper (11 lines total, about 11x), because the generated abstraction is
    modelled explicitly (disclosed here and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_abs_11" 86
  (total_function_inhabitants := [ρ])]
theorem holDivItree_abs_11 {α ε ρ : Type} [Nonempty ρ]
    (r1 r2 : List α → HolDivItreeEl ε ρ)
    (h : HolDivItreeRepOk r1 ∧ HolDivItreeRepOk r2) :
    holDivItreeAbs r1 = holDivItreeAbs r2 ↔ r1 = r2 := by
  rcases h with ⟨h1, h2⟩
  constructor
  · intro hEq
    have hrep := congrArg HolDivItree.rep hEq
    rw [holDivItreeAbs_rep_of_ok r1 h1,
      holDivItreeAbs_rep_of_ok r2 h2] at hrep
    exact hrep
  · rintro rfl
    rfl

/-- HOL `itree_rep_11` (`itreeScript.sml:93`, `[local]`): representative
    equality is tree equality. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_11" 93
  (total_function_inhabitants := [ρ])]
theorem holDivItree_rep_11 {α ε ρ : Type} [Nonempty ρ]
    (t1 t2 : HolDivItree α ε ρ) :
    (t1.rep = t2.rep) ↔ (t1 = t2) := by
  constructor
  · exact holDivItree_ext_rep
  · rintro rfl
    rfl

theorem holDivPathOk_nil {α ε ρ : Type} (f : List α → HolDivItreeEl ε ρ) :
    holDivPathOk [] f := by
  intro xs y ys heq
  cases xs with
  | nil => simp at heq
  | cons _ _ => simp at heq

private theorem event_not_stuck {ε ρ : Type} (e : ε) :
    (HolDivItreeEl.event e : HolDivItreeEl ε ρ) ≠ .stuck := by
  intro h
  cases h

private theorem event_not_ret {ε ρ : Type} (e : ε) (z : ρ) :
    (HolDivItreeEl.event e : HolDivItreeEl ε ρ) ≠ .ret z := by
  intro h
  cases h

private theorem stuck_not_event {ε ρ : Type} (e : ε) :
    (HolDivItreeEl.stuck : HolDivItreeEl ε ρ) ≠ .event e := by
  intro h
  cases h

private theorem ret_not_event {ε ρ : Type} (r : ρ) (e : ε) :
    (HolDivItreeEl.ret r : HolDivItreeEl ε ρ) ≠ .event e := by
  intro h
  cases h

/-- HOL `Ret_rep` (`itreeScript.sml:102-105`): root `Return x`, bad paths to
    `Return ARB`, rendered by `holArb`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_rep_def" 102
  (total_function_inhabitants := [ρ])]
noncomputable def holDivRetRep {α ε ρ : Type} [Nonempty ρ] (x : ρ) :
    List α → HolDivItreeEl ε ρ
  | [] => .ret x
  | _ :: _ => .ret (holArb ρ)

/-- HOL `Div_rep` (`itreeScript.sml:107-110`): root `Stuck`, bad paths to
    `Return ARB`, rendered by `holArb`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Div_rep_def" 107
  (total_function_inhabitants := [ρ])]
noncomputable def holDivDivRep {α ε ρ : Type} [Nonempty ρ] :
    List α → HolDivItreeEl ε ρ
  | [] => .stuck
  | _ :: _ => .ret (holArb ρ)

/-- HOL `Vis_rep` (`itreeScript.sml:112-117`): root `Event e`, continuation
    `g a` at `a :: rest`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_rep_def" 112]
def holDivVisRep {α ε ρ : Type} (e : ε)
    (g : α → List α → HolDivItreeEl ε ρ) :
    List α → HolDivItreeEl ε ρ
  | [] => .event e
  | a :: rest => g a rest

/-- HOL `itree_rep_ok_Ret` (`itreeScript.sml:131`, `[local]`): `Ret_rep x`
    satisfies the invariant. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Ret" 131
  (total_function_inhabitants := [ρ])]
theorem holDivRetRep_ok {α ε ρ : Type} [Nonempty ρ] (x : ρ) :
    HolDivItreeRepOk (holDivRetRep (α := α) (ε := ε) x) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons _ _ => rfl

/-- HOL `itree_rep_ok_Div` (`itreeScript.sml:138`, `[local]`): `Div_rep`
    satisfies the invariant. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Div" 138
  (total_function_inhabitants := [ρ])]
theorem holDivDivRep_ok {α ε ρ : Type} [Nonempty ρ] :
    HolDivItreeRepOk (holDivDivRep (α := α) (ε := ε) (ρ := ρ)) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons _ _ => rfl

private theorem holDivPathOk_vis_cons {α ε ρ : Type} (e : ε)
    (g : α → List α → HolDivItreeEl ε ρ) (a : α) (rest : List α) :
    holDivPathOk (a :: rest) (holDivVisRep e g) ↔ holDivPathOk rest (g a) := by
  constructor
  · intro h xs y ys heq
    have h' := h (a :: xs) y ys (by simp only [List.cons_append, heq])
    simpa only [holDivVisRep] using h'
  · intro h xs y ys heq
    cases xs with
    | nil =>
        simp only [List.nil_append] at heq
        injection heq with hay hrest
        subst hay
        subst hrest
        simp only [holDivVisRep]
        exact ⟨event_not_stuck e, fun z => event_not_ret e z⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with haz hrest
        subst haz
        subst hrest
        have hz := h zs y ys rfl
        simpa only [holDivVisRep] using hz

/-- HOL `itree_rep_ok_Vis` (`itreeScript.sml:145`, `[local]`): an event step
    whose continuations satisfy the invariant does too. HOL's outer binder `a`
    is vacuous (shadowed by the inner `∀a` and absent from the conclusion), so
    it is omitted after source review, with remaining binder order `g`, then the
    free variable `e`, matching the capture.
    Proof-length note: HOL's proof is 11 lines; this port is about 3x that with
    the private path-invariant helper counted, because the path cases are
    written out explicitly. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_Vis" 145
  (total_function_inhabitants := [ρ])]
theorem holDivVisRep_ok {α ε ρ : Type} [Nonempty ρ]
    (g : α → List α → HolDivItreeEl ε ρ) (e : ε)
    (hg : ∀ a, HolDivItreeRepOk (g a)) :
    HolDivItreeRepOk (holDivVisRep e g) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons a rest =>
      have hbadRest : ¬ holDivPathOk rest (g a) := by
        intro hok
        exact hbad ((holDivPathOk_vis_cons e g a rest).mpr hok)
      have h := hg a rest hbadRest
      simpa only [holDivVisRep] using h

/-- HOL `Ret_rep_11` (`itreeScript.sml:165`, `[local]`): `Ret_rep` is
    injective in its return value. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_rep_11" 165
  (total_function_inhabitants := [ρ])]
theorem holDivRetRep_11 {α ε ρ : Type} [Nonempty ρ] (x y : ρ) :
    holDivRetRep (α := α) (ε := ε) x = holDivRetRep (α := α) (ε := ε) y ↔
      x = y := by
  constructor
  · intro h
    have hnil := congrArg
      (fun f : List α → HolDivItreeEl ε ρ => f []) h
    simpa [holDivRetRep] using hnil
  · rintro rfl
    rfl

/-- HOL `Vis_rep_11` (`itreeScript.sml:180`, `[local]`): `Vis_rep` is
    injective in both its event and continuation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_rep_11" 180]
theorem holDivVisRep_11 {α ε ρ : Type} (x y : ε)
    (g g' : α → List α → HolDivItreeEl ε ρ) :
    holDivVisRep x g = holDivVisRep y g' ↔ x = y ∧ g = g' := by
  constructor
  · intro h
    have hevent := congrArg
      (fun f : List α → HolDivItreeEl ε ρ => f []) h
    simp [holDivVisRep, HolDivItreeEl.event.injEq] at hevent
    refine ⟨hevent, ?_⟩
    funext a path
    have hpath := congrArg
      (fun f : List α → HolDivItreeEl ε ρ => f (a :: path)) h
    simpa [holDivVisRep] using hpath
  · rintro ⟨rfl, rfl⟩
    rfl

/-- HOL `Ret` (`itreeScript.sml:119-121`): the return constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_def" 119
  (total_function_inhabitants := [ρ])]
noncomputable def holDivTreeRet {α ε ρ : Type} [Nonempty ρ] (x : ρ) :
    HolDivItree α ε ρ where
  rep := holDivRetRep x
  ok := holDivRetRep_ok x

/-- HOL `Div` (`itreeScript.sml:123-125`): the silent-divergence constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Div_def" 123
  (total_function_inhabitants := [ρ])]
noncomputable def holDivDiv {α ε ρ : Type} [Nonempty ρ] : HolDivItree α ε ρ where
  rep := holDivDivRep
  ok := holDivDivRep_ok

/-- HOL `Vis` (`itreeScript.sml:127-129`): the visible-event constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_def" 127
  (total_function_inhabitants := [ρ])]
def holDivVis {α ε ρ : Type} [Nonempty ρ] (e : ε)
    (g : α → HolDivItree α ε ρ) : HolDivItree α ε ρ where
  rep := holDivVisRep e (fun a => (g a).rep)
  ok := holDivVisRep_ok (fun a => (g a).rep) e (fun a => (g a).ok)

@[simp] theorem holDivRet_rep_nil {α ε ρ : Type} [Nonempty ρ] (x : ρ) :
    (holDivTreeRet (α := α) (ε := ε) x).rep [] = .ret x := rfl

@[simp] theorem holDivRet_rep_cons {α ε ρ : Type} [Nonempty ρ] (x : ρ)
    (a : α) (rest : List α) :
    (holDivTreeRet (α := α) (ε := ε) x).rep (a :: rest) =
      .ret (holArb ρ) := rfl

@[simp] theorem holDivDiv_rep_nil {α ε ρ : Type} [Nonempty ρ] :
    (holDivDiv (α := α) (ε := ε) (ρ := ρ)).rep [] = .stuck := rfl

@[simp] theorem holDivDiv_rep_cons {α ε ρ : Type} [Nonempty ρ]
    (a : α) (rest : List α) :
    (holDivDiv (α := α) (ε := ε) (ρ := ρ)).rep (a :: rest) =
      .ret (holArb ρ) := rfl

@[simp] theorem holDivVis_rep_nil {α ε ρ : Type} [Nonempty ρ] (e : ε)
    (g : α → HolDivItree α ε ρ) :
    (holDivVis e g).rep [] = .event e := rfl

@[simp] theorem holDivVis_rep_cons {α ε ρ : Type} [Nonempty ρ] (e : ε)
    (g : α → HolDivItree α ε ρ) (a : α) (rest : List α) :
    (holDivVis e g).rep (a :: rest) = (g a).rep rest := rfl

/-- HOL `itree_11` (`itreeScript.sml:203`): `Ret` and `Vis` are injective. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_11"
  (total_function_inhabitants := [ρ])]
theorem holDivItree_11 {α ε ρ : Type} [Nonempty ρ] :
    (∀ x y : ρ, (holDivTreeRet x : HolDivItree α ε ρ) = holDivTreeRet y ↔ x = y) ∧
    ∀ (x : ε) (f : α → HolDivItree α ε ρ) (y : ε)
      (g : α → HolDivItree α ε ρ),
      holDivVis x f = holDivVis y g ↔ x = y ∧ f = g := by
  constructor
  · intro x y
    constructor
    · intro h
      have hrep := congrArg
        (fun t : HolDivItree α ε ρ => t.rep []) h
      simp only [holDivRet_rep_nil] at hrep
      simpa only [HolDivItreeEl.ret.injEq] using hrep
    · rintro rfl
      rfl
  · intro x f y g
    constructor
    · intro h
      have hevent := congrArg
        (fun t : HolDivItree α ε ρ => t.rep []) h
      simp only [holDivVis_rep_nil] at hevent
      injection hevent with he
      refine ⟨he, ?_⟩
      funext a
      apply holDivItree_ext_rep
      funext path
      have hpath := congrArg
        (fun t : HolDivItree α ε ρ => t.rep (a :: path)) h
      simpa only [holDivVis_rep_cons] using hpath
    · rintro ⟨rfl, rfl⟩
      rfl

/-- HOL `Ret_11` (`itreeScript.sml:173-178`): `Ret` is injective. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_11" 173
  (total_function_inhabitants := [ρ])]
theorem holDivRet_inj {α ε ρ : Type} [Nonempty ρ] (x y : ρ) :
    (holDivTreeRet x : HolDivItree α ε ρ) = holDivTreeRet y ↔ x = y :=
  (holDivItree_11 (α := α) (ε := ε) (ρ := ρ)).1 x y

/-- HOL `Vis_11` (`itreeScript.sml:191-201`): `Vis` is injective in the event
    and continuation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_11" 191
  (total_function_inhabitants := [ρ])]
theorem holDivVis_inj {α ε ρ : Type} [Nonempty ρ] (x : ε)
    (f : α → HolDivItree α ε ρ) (y : ε)
    (g : α → HolDivItree α ε ρ) :
    (holDivVis x f : HolDivItree α ε ρ) = holDivVis y g ↔ x = y ∧ f = g :=
  (holDivItree_11 (α := α) (ε := ε) (ρ := ρ)).2 x f y g

/-- HOL `itree_distinct` (`itreeScript.sml:222`): the three constructors are
    pairwise distinct. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_distinct" 222
  (total_function_inhabitants := [ρ])]
theorem holDivItree_distinct {α ε ρ : Type} [Nonempty ρ] :
    (∀ x : ρ, (holDivTreeRet x : HolDivItree α ε ρ) ≠ holDivDiv) ∧
    (∀ (x : ρ) (g : α → HolDivItree α ε ρ) (e : ε),
      (holDivTreeRet x : HolDivItree α ε ρ) ≠ holDivVis e g) ∧
    ∀ (g : α → HolDivItree α ε ρ) (e : ε),
      (holDivDiv : HolDivItree α ε ρ) ≠ holDivVis e g := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h
    have hrep := congrArg (fun t : HolDivItree α ε ρ => t.rep []) h
    simp only [holDivRet_rep_nil, holDivDiv_rep_nil] at hrep
    cases hrep
  · intro x g e h
    have hrep := congrArg (fun t : HolDivItree α ε ρ => t.rep []) h
    simp only [holDivRet_rep_nil, holDivVis_rep_nil] at hrep
    cases hrep
  · intro g e h
    have hrep := congrArg (fun t : HolDivItree α ε ρ => t.rep []) h
    simp only [holDivDiv_rep_nil, holDivVis_rep_nil] at hrep
    cases hrep

/-- HOL `itree_all_distinct` (`itreeScript.sml:208`, `[local]`): the three
    constructors form a distinct list. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_all_distinct" 208
  (total_function_inhabitants := [ρ])]
theorem holDivItree_all_distinct {α ε ρ : Type} [Nonempty ρ]
    (x : ρ) (e : ε) (g : α → HolDivItree α ε ρ) :
    List.Nodup [holDivTreeRet x, holDivDiv, holDivVis e g] := by
  rw [List.nodup_cons]
  refine ⟨?_, ?_⟩
  · intro hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with h1 | h2
    · exact (holDivItree_distinct.1 x) h1
    · exact (holDivItree_distinct.2.1 x g e) h2
  rw [List.nodup_cons]
  refine ⟨?_, by simp⟩
  intro hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  exact (holDivItree_distinct.2.2 g e) hmem

private theorem holDivPathOk_cons_eq {α ε ρ : Type} [Nonempty ρ]
    {t : HolDivItree α ε ρ} {a : α} {e : ε}
    (hroot : t.rep [] = .event e) :
    ∀ path : List α,
      holDivPathOk (a :: path) t.rep ↔
        holDivPathOk path (fun p => t.rep (a :: p)) := by
  intro path
  constructor
  · intro h xs y ys heq
    have h' := h (a :: xs) y ys (by simp only [List.cons_append, heq])
    exact h'
  · intro h xs y ys heq
    cases xs with
    | nil =>
        simp only [List.nil_append] at heq
        injection heq with hay hrest
        subst hay
        subst hrest
        rw [hroot]
        exact ⟨event_not_stuck e, fun z => event_not_ret e z⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with haz hrest
        subst haz
        subst hrest
        exact h zs y ys rfl

theorem holDivTail_ok {α ε ρ : Type} [Nonempty ρ]
    (t : HolDivItree α ε ρ) (a : α) (e : ε)
    (hroot : t.rep [] = .event e) :
    HolDivItreeRepOk (fun p => t.rep (a :: p)) := by
  intro p hp
  have hbad : ¬ holDivPathOk (a :: p) t.rep := by
    intro h
    exact hp ((holDivPathOk_cons_eq hroot p).mp h)
  exact t.ok (a :: p) hbad

def holDivTail {α ε ρ : Type} [Nonempty ρ] (t : HolDivItree α ε ρ)
    (a : α) (e : ε) (hroot : t.rep [] = .event e) :
    HolDivItree α ε ρ where
  rep := fun p => t.rep (a :: p)
  ok := holDivTail_ok t a e hroot

/-- HOL `itree_cases` (`itreeScript.sml:262-277`): every tree is a `Ret`, a
    `Div` or a `Vis`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_cases" 262
  (total_function_inhabitants := [ρ])]
theorem holDivItree_cases {α ε ρ : Type} [Nonempty ρ] (t : HolDivItree α ε ρ) :
    (∃ x : ρ, t = holDivTreeRet x) ∨ t = holDivDiv ∨
      ∃ (a : ε) (g : α → HolDivItree α ε ρ), t = holDivVis a g := by
  cases hrep : t.rep [] with
  | ret x =>
      left
      refine ⟨x, holDivItree_ext_rep ?_⟩
      funext path
      cases path with
      | nil => exact hrep
      | cons y rest =>
          have hbad : ¬ holDivPathOk (y :: rest) t.rep := by
            intro hok
            have h := hok [] y rest rfl
            rw [hrep] at h
            exact h.2 x rfl
          have hok := t.ok (y :: rest) hbad
          rw [holDivRet_rep_cons]
          exact hok
  | stuck =>
      right
      left
      refine holDivItree_ext_rep ?_
      funext path
      cases path with
      | nil => exact hrep
      | cons y rest =>
          have hbad : ¬ holDivPathOk (y :: rest) t.rep := by
            intro hok
            have h := hok [] y rest rfl
            rw [hrep] at h
            exact h.1 rfl
          have hok := t.ok (y :: rest) hbad
          rw [holDivDiv_rep_cons]
          exact hok
  | event a =>
      right
      right
      refine ⟨a, fun b => holDivTail t b a hrep, holDivItree_ext_rep ?_⟩
      funext path
      cases path with
      | nil => exact hrep
      | cons b rest => rfl

/-- HOL `rep_exists` (`itreeScript.sml:229`, `[local]`): a valid
    representative is a `Ret_rep`, `Div_rep`, or a `Vis_rep` with valid
    continuations. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "rep_exists" 229
  (total_function_inhabitants := [ρ])]
theorem holDivItree_rep_exists {α ε ρ : Type} [Nonempty ρ]
    (f : List α → HolDivItreeEl ε ρ) (hf : HolDivItreeRepOk f) :
    (∃ x : ρ, f = holDivRetRep (α := α) (ε := ε) x) ∨
    f = holDivDivRep (α := α) (ε := ε) (ρ := ρ) ∨
    ∃ (a : ε) (g : α → List α → HolDivItreeEl ε ρ),
      f = holDivVisRep a g ∧ ∀ v : α, HolDivItreeRepOk (g v) := by
  let tree : HolDivItree α ε ρ := ⟨f, hf⟩
  rcases holDivItree_cases tree with ⟨x, hx⟩ | hdiv | ⟨a, g, ha⟩
  · left
    refine ⟨x, ?_⟩
    have hrep := congrArg HolDivItree.rep hx
    simpa [tree, holDivTreeRet] using hrep
  · right
    left
    have hrep := congrArg HolDivItree.rep hdiv
    simpa [tree, holDivDiv] using hrep
  · right
    right
    refine ⟨a, fun v => (g v).rep, ?_, fun v => (g v).ok⟩
    have hrep := congrArg HolDivItree.rep ha
    simpa [tree, holDivVis] using hrep

/-- HOL `itree_CASE` (`itreeScript.sml:282-288`): case analysis at the root
    observation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 282
  (total_function_inhabitants := [ρ])]
noncomputable def holDivCase {α ε ρ β : Type} [Nonempty ρ]
    (t : HolDivItree α ε ρ) (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) : β :=
  match h : t.rep [] with
  | .ret r => fRet r
  | .stuck => fDiv
  | .event e => fVis e (fun a => holDivTail t a e h)

private theorem holDivCase_ret {α ε ρ β : Type} [Nonempty ρ] (r : ρ)
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) :
    holDivCase (holDivTreeRet r) fRet fDiv fVis = fRet r := by
  simp only [holDivCase, holDivRet_rep_nil]

private theorem holDivCase_div {α ε ρ β : Type} [Nonempty ρ]
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) :
    holDivCase (holDivDiv (α := α) (ε := ε) (ρ := ρ)) fRet fDiv fVis = fDiv := by
  simp only [holDivCase, holDivDiv_rep_nil]

private theorem holDivCase_vis {α ε ρ β : Type} [Nonempty ρ] (a : ε)
    (g : α → HolDivItree α ε ρ) (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) :
    holDivCase (holDivVis a g) fRet fDiv fVis = fVis a g := by
  simp only [holDivCase, holDivVis_rep_nil]
  apply congrArg (fVis a)
  funext b
  apply holDivItree_ext_rep
  funext path
  rfl

/-- HOL `itree_CASE` (`itreeScript.sml:290-312`): the three case equations. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 290
  (total_function_inhabitants := [ρ])]
theorem holDivCase_ret_div_vis {α ε ρ β : Type} [Nonempty ρ] (r : ρ)
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β)
    (a : ε) (g : α → HolDivItree α ε ρ) :
    holDivCase (holDivTreeRet r) fRet fDiv fVis = fRet r ∧
      holDivCase (holDivDiv (α := α) (ε := ε) (ρ := ρ)) fRet fDiv fVis = fDiv ∧
      holDivCase (holDivVis a g) fRet fDiv fVis = fVis a g :=
  ⟨holDivCase_ret r fRet fDiv fVis, holDivCase_div fRet fDiv fVis,
    holDivCase_vis a g fRet fDiv fVis⟩

/-- HOL `itree_CASE_eq` (`itreeScript.sml:314-322`): case result equals `v`
    exactly for the matching constructor branch. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_eq" 314
  (total_function_inhabitants := [ρ])]
theorem holDivCase_eq {α ε ρ β : Type} [Nonempty ρ] (t : HolDivItree α ε ρ)
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) (v : β) :
    holDivCase t fRet fDiv fVis = v ↔
      (∃ r : ρ, t = holDivTreeRet r ∧ fRet r = v) ∨
      (t = holDivDiv ∧ fDiv = v) ∨
      ∃ (a : ε) (g : α → HolDivItree α ε ρ),
        t = holDivVis a g ∧ fVis a g = v := by
  rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨a, g, rfl⟩
  · rw [holDivCase_ret]
    constructor
    · intro h
      exact Or.inl ⟨r, rfl, h⟩
    · rintro (⟨r', hr, hv⟩ | ⟨hd, _⟩ | ⟨a', g', ha, _⟩)
      · obtain rfl := (holDivRet_inj r r').mp hr
        exact hv
      · exact absurd hd (holDivItree_distinct.1 r)
      · exact absurd ha (holDivItree_distinct.2.1 r g' a')
  · rw [holDivCase_div]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨hd, hv⟩ | ⟨a', g', ha, _⟩)
      · exact absurd hr.symm (holDivItree_distinct.1 r')
      · exact hv
      · exact absurd ha (holDivItree_distinct.2.2 g' a')
  · rw [holDivCase_vis]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨a, g, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨hd, _⟩ | ⟨a', g', ha, hv⟩)
      · exact absurd hr.symm (holDivItree_distinct.2.1 r' g a)
      · exact absurd hd.symm (holDivItree_distinct.2.2 g a)
      · obtain ⟨rfl, rfl⟩ := (holDivVis_inj a g a' g').mp ha
        exact hv

/-- HOL `itree_next` (`itreeScript.sml:337-341`): corecursion observation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_next" 338]
inductive HolDivItreeNext (α ε ρ seed : Type) where
  | ret (r : ρ)
  | div
  | vis (e : ε) (g : α → seed)

instance holDivItreeNonempty {α ε ρ : Type} [Nonempty ρ] :
    Nonempty (HolDivItree α ε ρ) :=
  ⟨holDivDiv⟩

/-- HOL `itree_bisimulation` (`itreeScript.sml:520-538`): equality is the
    greatest bisimulation. HOL's vacuous unused existential binder `b : δ` is
    omitted here; `δ` is an independent type variable that occurs nowhere else
    in the statement, and HOL types are nonempty, so the existential over an
    unused inhabited type can be dropped. The four clauses and all remaining
    binders are unchanged.
    Proof length: HOL 11 lines; Lean about 4x (41 proof lines), because the
    path-length strong induction and rep-equality comparison are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_bisimulation" 520
  (total_function_inhabitants := [ρ])]
theorem holDivBisimulation {α ε ρ : Type} [Nonempty ρ]
    (t1 t2 : HolDivItree α ε ρ) :
    t1 = t2 ↔ ∃ R : HolDivItree α ε ρ → HolDivItree α ε ρ → Prop,
      R t1 t2 ∧
      (∀ x t, R (holDivTreeRet x) t → t = holDivTreeRet x) ∧
      (∀ t, R holDivDiv t → t = holDivDiv) ∧
      (∀ a f t, R (holDivVis a f) t →
        ∃ g, t = holDivVis a g ∧ ∀ s, R (f s) (g s)) := by
  constructor
  · intro h
    subst h
    refine ⟨fun x y => x = y, rfl, ?_, ?_, ?_⟩
    · intro x t hxt
      exact hxt.symm
    · intro t ht
      exact ht.symm
    · intro a f t hat
      exact ⟨f, hat.symm, fun s => rfl⟩
  · rintro ⟨R, hR, h1, h2, h3⟩
    have key : ∀ (n : Nat) (u v : HolDivItree α ε ρ) (path : List α),
        path.length = n → R u v → u.rep path = v.rep path := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro u v path hlen hRuv
        rcases holDivItree_cases u with ⟨x, rfl⟩ | rfl | ⟨a, f, rfl⟩
        · have hv := h1 x v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest => rfl
        · have hv := h2 v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest => rfl
        · obtain ⟨g, hv, hrel⟩ := h3 a f v hRuv
          subst hv
          cases path with
          | nil => rfl
          | cons y rest =>
              have hlt : rest.length < n := by
                rw [← hlen]
                simp
              show (f y).rep rest = (g y).rep rest
              exact ih rest.length hlt (f y) (g y) rest rfl (hrel y)
    apply holDivItree_ext_rep
    funext path
    exact key path.length t1 t2 path rfl hR

/-- HOL `itree_el` (`itreeScript.sml:469-474`): the observable element at a
    path, with bad paths yielding `Return ARB` via `holArb`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_el_def" 469
  (total_function_inhabitants := [ρ])]
noncomputable def holDivEl {α ε ρ : Type} [Nonempty ρ] (t : HolDivItree α ε ρ) :
    List α → HolDivItreeEl ε ρ
  | [] => holDivCase t (fun r => .ret r) .stuck (fun e _ => .event e)
  | a :: ns => holDivCase t (fun _ => .ret (holArb ρ)) (.ret (holArb ρ))
      (fun _ g => holDivEl (g a) ns)

private theorem holDivEl_eq_rep {α ε ρ : Type} [Nonempty ρ]
    (t : HolDivItree α ε ρ) (path : List α) :
    holDivEl t path = t.rep path := by
  induction path generalizing t with
  | nil =>
      rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
      · simp [holDivEl, holDivCase]
      · simp [holDivEl, holDivCase]
      · simp [holDivEl, holDivCase]
  | cons a ns ih =>
      rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
      · simp [holDivEl, holDivCase]
      · simp [holDivEl, holDivCase]
      · simp only [holDivEl]
        rw [holDivCase_vis]
        rw [ih (g a), holDivVis_rep_cons]

private theorem holDivTail_holDivVis {α ε ρ : Type} [Nonempty ρ] (e : ε)
    (g : α → HolDivItree α ε ρ) (a : α)
    (h : (holDivVis e g).rep [] = .event e) :
    holDivTail (holDivVis e g) a e h = g a := by
  apply holDivItree_ext_rep
  funext path
  rfl

/-- HOL `itree_el_def` (`itreeScript.sml:476-485`): the six constructor
    equations for `itree_el`. Proof length: HOL 1 line; Lean 8 proof lines plus
    the 3-line private holDivTail_holDivVis helper (about 11x), because the six
    constructor cases are separated and the last rewrites the tail. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_el_def" 476
  (total_function_inhabitants := [β, ε, θ, μ])]
theorem holDivEl_def {α β γ δ ε ζ η θ ι κ κ' μ : Type}
    [Nonempty β] [Nonempty ε] [Nonempty θ] [Nonempty μ]
    (r : β) (e : η) (g : ι → HolDivItree ι η θ) (a : ι) (ns : List ι) :
    holDivEl (holDivTreeRet r : HolDivItree γ α β) [] = .ret r ∧
    holDivEl (holDivDiv : HolDivItree ζ δ ε) [] = .stuck ∧
    holDivEl (holDivVis e g : HolDivItree ι η θ) [] = .event e ∧
    holDivEl (holDivTreeRet r : HolDivItree ι κ β) (a :: ns) =
      .ret (holArb β) ∧
    holDivEl (holDivDiv : HolDivItree ι κ' μ) (a :: ns) =
      .ret (holArb μ) ∧
    holDivEl (holDivVis e g) (a :: ns) = holDivEl (g a) ns := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [holDivEl, holDivCase]
  · simp [holDivEl, holDivCase]
  · simp [holDivEl, holDivCase]
  · simp [holDivEl, holDivCase]
  · simp [holDivEl, holDivCase]
  · simp [holDivEl, holDivCase]
    exact congrArg (fun t => holDivEl t ns) (holDivTail_holDivVis e g a _)

/-- HOL `itree_el_eqv` (`itreeScript.sml:487-518`): two trees are equal iff
    their `itree_el` observations agree at every path. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_el_eqv" 487
  (total_function_inhabitants := [ρ])]
theorem holDivEl_eqv {α ε ρ : Type} [Nonempty ρ]
    (t1 t2 : HolDivItree α ε ρ) :
    t1 = t2 ↔ ∀ path : List α, holDivEl t1 path = holDivEl t2 path := by
  constructor
  · rintro rfl path
    rfl
  · intro h
    apply holDivItree_ext_rep
    funext path
    rw [← holDivEl_eq_rep t1 path, ← holDivEl_eq_rep t2 path]
    exact h path

/-- HOL `itree_CASE_elim` (`itreeScript.sml:324-333`): eliminating a case
    result into a predicate. Proof length: HOL 2 lines; Lean 27 proof lines
    (about 13x), because each constructor branch eliminates the other two
    disjuncts by injectivity and distinctness explicitly. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_elim" 324
  (total_function_inhabitants := [δ])]
theorem holDivCase_elim {α β γ δ : Type} [Nonempty δ]
    (f : α → Prop) (t : HolDivItree β γ δ) (ret : δ → α) (div : α)
    (vis : γ → (β → HolDivItree β γ δ) → α) :
    f (holDivCase t ret div vis) ↔
      (∃ r : δ, t = holDivTreeRet r ∧ f (ret r)) ∨
      (t = holDivDiv ∧ f div) ∨
      ∃ (a : γ) (g : β → HolDivItree β γ δ),
        t = holDivVis a g ∧ f (vis a g) := by
  rcases holDivItree_cases t with ⟨r, rfl⟩ | rfl | ⟨a, g, rfl⟩
  · rw [holDivCase_ret]
    constructor
    · intro h
      exact Or.inl ⟨r, rfl, h⟩
    · rintro (⟨r', hr, h⟩ | ⟨hd, _⟩ | ⟨a', g', ha, _⟩)
      · obtain rfl := (holDivRet_inj r r').mp hr
        exact h
      · exact absurd hd (holDivItree_distinct.1 r)
      · exact absurd ha (holDivItree_distinct.2.1 r g' a')
  · rw [holDivCase_div]
    constructor
    · intro h
      exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨hd, h⟩ | ⟨a', g', ha, _⟩)
      · exact absurd hr.symm (holDivItree_distinct.1 r')
      · exact h
      · exact absurd ha (holDivItree_distinct.2.2 g' a')
  · rw [holDivCase_vis]
    constructor
    · intro h
      exact Or.inr (Or.inr ⟨a, g, rfl, h⟩)
    · rintro (⟨r', hr, _⟩ | ⟨hd, _⟩ | ⟨a', g', ha, h⟩)
      · exact absurd hr.symm (holDivItree_distinct.2.1 r' g a)
      · exact absurd hd.symm (holDivItree_distinct.2.2 g a)
      · obtain ⟨rfl, rfl⟩ := (holDivVis_inj a g a' g').mp ha
        exact h

/-- HOL `itree_CASE_cong` (`itreeScript.sml:543-553`): congruence of the case
    principle. Proof length: HOL 2 lines; Lean 9 proof lines (about 4.5x),
    because each constructor branch is explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_cong" 543
  (total_function_inhabitants := [ρ])]
theorem holDivCase_cong {α ε ρ β : Type} [Nonempty ρ]
    (M M' : HolDivItree α ε ρ) (ret : ρ → β) (div : β)
    (vis : ε → (α → HolDivItree α ε ρ) → β)
    (ret' : ρ → β) (div' : β)
    (vis' : ε → (α → HolDivItree α ε ρ) → β)
    (h : M = M' ∧ (∀ x, M' = holDivTreeRet x → ret x = ret' x) ∧
      (M' = holDivDiv → div = div') ∧
      (∀ a g, M' = holDivVis a g → vis a g = vis' a g)) :
    holDivCase M ret div vis = holDivCase M' ret' div' vis' := by
  rcases h with ⟨hMM, hRet, hDiv, hVis⟩
  subst M
  rcases holDivItree_cases M' with ⟨r, rfl⟩ | rfl | ⟨a, g, rfl⟩
  · rw [holDivCase_ret, holDivCase_ret]
    exact hRet r rfl
  · rw [holDivCase_div, holDivCase_div]
    exact hDiv rfl
  · rw [holDivCase_vis, holDivCase_vis]
    exact hVis a g rfl

/-- HOL `itree_unfold_path` (`itreeScript.sml:343-354`): the rep of the
    non-error corecursion at a path, and bad paths yield `Return ARB`, rendered
    by `holArb`. -/
noncomputable def holDivUnfoldPath {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed) :
    seed → List α → HolDivItreeEl ε ρ
  | seed, [] =>
      match f seed with
      | .ret r => .ret r
      | .div => .stuck
      | .vis e _ => .event e
  | seed, a :: rest =>
      match f seed with
      | .ret _ => .ret (holArb ρ)
      | .div => .ret (holArb ρ)
      | .vis _ g => holDivUnfoldPath f (g a) rest

/-- HOL `itree_unfold_path_def` (`itreeScript.sml:343-354`): the two path
    equations for the non-error corecursion, with `Return ARB` on bad paths. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_path_def" 343
  (total_function_inhabitants := [ρ])]
theorem holDivUnfoldPath_def {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed) (seed : seed)
    (rest : List α) (n : α) :
    (holDivUnfoldPath f seed [] =
      match f seed with
      | .ret r => HolDivItreeEl.ret r
      | .div => HolDivItreeEl.stuck
      | .vis e _ => HolDivItreeEl.event e) ∧
    (holDivUnfoldPath f seed (n :: rest) =
      match f seed with
      | .ret _ => HolDivItreeEl.ret (holArb ρ)
      | .div => HolDivItreeEl.ret (holArb ρ)
      | .vis _ g => holDivUnfoldPath f (g n) rest) := by
  constructor
  · rfl
  · rfl

private theorem holDivPathOk_vis_cons_iff {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed)
    {s : seed} {e : ε} {g : α → seed}
    (hf : f s = .vis e g) (a : α) (rest : List α) :
    holDivPathOk (a :: rest) (holDivUnfoldPath f s) ↔
      holDivPathOk rest (holDivUnfoldPath f (g a)) := by
  constructor
  · intro h xs yy ys heq
    have h' := h (a :: xs) yy ys (by simp only [List.cons_append, heq])
    simpa [holDivUnfoldPath, hf] using h'
  · intro h xs yy ys heq
    cases xs with
    | nil =>
        simp only [List.nil_append] at heq
        injection heq with hay hrest
        subst hay
        subst hrest
        have hroot : holDivUnfoldPath f s [] = .event e := by
          simp [holDivUnfoldPath, hf]
        rw [hroot]
        exact ⟨event_not_stuck e, fun z => event_not_ret e z⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with haz hrest
        subst haz
        subst hrest
        have hz' := h zs yy ys rfl
        simpa [holDivUnfoldPath, hf] using hz'

theorem holDivUnfoldPath_ok {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed) (seed : seed) :
    HolDivItreeRepOk (holDivUnfoldPath f seed) := by
  intro path
  induction path generalizing seed with
  | nil =>
      intro hbad
      exact False.elim (hbad (holDivPathOk_nil _))
  | cons a rest ih =>
      intro hbad
      cases hf : f seed with
      | ret r => simp [holDivUnfoldPath, hf]
      | div => simp [holDivUnfoldPath, hf]
      | vis e g =>
          have hbadRest : ¬ holDivPathOk rest
              (holDivUnfoldPath f (g a)) := by
            intro hok
            exact hbad ((holDivPathOk_vis_cons_iff f hf a rest).mpr hok)
          have hrec := ih (g a) hbadRest
          simpa [holDivUnfoldPath, hf] using hrec

/-- HOL `itree_rep_abs_itree_unfold_path` (`itreeScript.sml:360`, `[local]`):
    the corecursion representative agrees with `itree_unfold_path`. Proof
    length: HOL 9 lines; Lean 2 proof lines plus the 17-line untagged
    `holDivUnfoldPath_ok` helper (19 lines total, about 2.1x), because the
    invariant is proved separately on every path (disclosed here and in the
    manifest). -/
@[hol "HOL/src/coalgebras/itreeScript.sml"
  "itree_rep_abs_itree_unfold_path" 360
  (total_function_inhabitants := [ρ])]
theorem holDivItree_rep_abs_itree_unfold_path {α ε ρ seed : Type}
    [Nonempty ρ] (f : seed → HolDivItreeNext α ε ρ seed) (s : seed) :
    ((holDivItreeAbs (holDivUnfoldPath f s) : HolDivItree α ε ρ)).rep =
      holDivUnfoldPath f s := by
  unfold holDivItreeAbs
  rw [dite_eq_left (holDivUnfoldPath_ok f s)]

/-- HOL `itree_unfold` (`itreeScript.sml:356-358`): the non-error
    corecursion. -/
noncomputable def holDivUnfold {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed) (seed : seed) :
    HolDivItree α ε ρ :=
  { rep := holDivUnfoldPath f seed
    ok := holDivUnfoldPath_ok f seed }

open Classical in
/-- HOL `itree_unfold` (`itreeScript.sml:374-395`): the non-error corecursion
    one-step equation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold" 374
  (total_function_inhabitants := [ρ])]
theorem holDivUnfold_eq {α ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext α ε ρ seed) (seed : seed) :
    holDivUnfold f seed =
      match f seed with
      | .ret r => holDivTreeRet r
      | .div => holDivDiv
      | .vis e g => holDivVis e (fun a => holDivUnfold f (g a)) := by
  apply holDivItree_ext_rep
  funext path
  cases path with
  | nil =>
      cases hf : f seed with
      | ret r => simp [holDivUnfold, holDivUnfoldPath, hf]
      | div => simp [holDivUnfold, holDivUnfoldPath, hf]
      | vis e g => simp [holDivUnfold, holDivUnfoldPath, hf]
  | cons a rest =>
      cases hf : f seed with
      | ret r => simp [holDivUnfold, holDivUnfoldPath, hf]
      | div => simp [holDivUnfold, holDivUnfoldPath, hf]
      | vis e g => simp [holDivUnfold, holDivUnfoldPath, hf]

/-- The step function inlined in HOL `iflat_def` (`itreeScript.sml:596-609`). -/
noncomputable def holIflatStep {α ε ρ : Type} [Nonempty ρ] :
    HolDivItree α ε (HolDivItree α ε ρ) ⊕ HolDivItree α ε ρ →
      HolDivItreeNext α ε ρ
        (HolDivItree α ε (HolDivItree α ε ρ) ⊕ HolDivItree α ε ρ)
  | .inl t =>
      holDivCase t
        (fun r : HolDivItree α ε ρ =>
          holDivCase r (fun r0 => .ret r0) .div
            (fun e f => .vis e (fun i => .inr (f i))))
        .div
        (fun e f => .vis e (fun i => .inl (f i)))
  | .inr t =>
      holDivCase t (fun r => .ret r) .div
        (fun e f => .vis e (fun i => .inr (f i)))

/-- HOL `iflat_def` (`itreeScript.sml:596-609`): flattening of an interaction
    tree of interaction trees. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_def" 596
  (total_function_inhabitants := [ρ])]
noncomputable def holIflat {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) : HolDivItree α ε ρ :=
  holDivUnfold (holIflatStep (α := α) (ε := ε) (ρ := ρ)) (.inl itr)

/-- Right-summand unfolding used by `holIflat_ret`; it performs HOL's inline
    bisimulation (92 proof lines). -/
private theorem holDivUnfold_inr {α ε ρ : Type} [Nonempty ρ]
    (t : HolDivItree α ε ρ) :
    holDivUnfold (holIflatStep (α := α) (ε := ε) (ρ := ρ)) (.inr t) = t := by
  let step : HolDivItree α ε (HolDivItree α ε ρ) ⊕ HolDivItree α ε ρ →
      HolDivItreeNext α ε ρ
        (HolDivItree α ε (HolDivItree α ε ρ) ⊕ HolDivItree α ε ρ) :=
    holIflatStep (α := α) (ε := ε) (ρ := ρ)
  change holDivUnfold step (.inr t) = t
  rw [holDivBisimulation]
  refine ⟨fun x y => x = holDivUnfold step (.inr y),
    rfl, ?_, ?_, ?_⟩
  · intro x t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨a, g, rfl⟩
    · have hu : holDivUnfold step
          (.inr (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r)) =
          holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
      have hxr := (holDivRet_inj x r).mp hR
      subst hxr
      rfl
    · have hu : holDivUnfold step
          (.inr (holDivDiv (α := α) (ε := ε) (ρ := ρ))) =
          holDivDiv (α := α) (ε := ε) (ρ := ρ) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
      exact absurd hR (holDivItree_distinct.1 x)
    · have hu : holDivUnfold step (.inr (holDivVis a g)) =
          holDivVis a (fun i => holDivUnfold step (.inr (g i))) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
        apply congrArg (holDivVis (α := α) (ε := ε) (ρ := ρ) a)
        funext i
        exact congrArg (fun t => holDivUnfold step (.inr t))
          (holDivTail_holDivVis a g i _)
      rw [hu] at hR
      exact absurd hR (holDivItree_distinct.2.1 x
        (fun i => holDivUnfold step (.inr (g i))) a)
  · intro t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨a, g, rfl⟩
    · have hu : holDivUnfold step
          (.inr (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r)) =
          holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
      exact absurd hR.symm (holDivItree_distinct.1 r)
    · have hu : holDivUnfold step
          (.inr (holDivDiv (α := α) (ε := ε) (ρ := ρ))) =
          holDivDiv (α := α) (ε := ε) (ρ := ρ) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
    · have hu : holDivUnfold step (.inr (holDivVis a g)) =
          holDivVis a (fun i => holDivUnfold step (.inr (g i))) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
        apply congrArg (holDivVis (α := α) (ε := ε) (ρ := ρ) a)
        funext i
        exact congrArg (fun t => holDivUnfold step (.inr t))
          (holDivTail_holDivVis a g i _)
      rw [hu] at hR
      exact absurd hR (holDivItree_distinct.2.2
        (fun i => holDivUnfold step (.inr (g i))) a)
  · intro a f t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨b, g, rfl⟩
    · have hu : holDivUnfold step
          (.inr (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r)) =
          holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
      exact absurd hR.symm (holDivItree_distinct.2.1 r f a)
    · have hu : holDivUnfold step
          (.inr (holDivDiv (α := α) (ε := ε) (ρ := ρ))) =
          holDivDiv (α := α) (ε := ε) (ρ := ρ) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
      rw [hu] at hR
      exact absurd hR.symm (holDivItree_distinct.2.2 f a)
    · have hu : holDivUnfold step (.inr (holDivVis b g)) =
          holDivVis b (fun i => holDivUnfold step (.inr (g i))) := by
        rw [holDivUnfold_eq]
        simp [step, holIflatStep, holDivCase]
        apply congrArg (holDivVis (α := α) (ε := ε) (ρ := ρ) b)
        funext i
        exact congrArg (fun t => holDivUnfold step (.inr t))
          (holDivTail_holDivVis b g i _)
      rw [hu] at hR
      obtain ⟨rfl, hf⟩ := (holDivVis_inj a f b
        (fun i => holDivUnfold step (.inr (g i)))).mp hR
      refine ⟨g, rfl, fun s => ?_⟩
      exact congrFun hf s

/-- HOL `iflat_div` (`itreeScript.sml:611-615`). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_div" 611
  (total_function_inhabitants := [ρ])]
theorem holIflat_div {α ε ρ : Type} [Nonempty ρ] :
    holIflat (α := α) (ε := ε) (ρ := ρ)
        (holDivDiv (α := α) (ε := ε) (ρ := HolDivItree α ε ρ)) =
      holDivDiv (α := α) (ε := ε) (ρ := ρ) := by
  rw [holIflat, holDivUnfold_eq]
  simp [holIflatStep, holDivCase]

/-- HOL `iflat_ret` (`itreeScript.sml:617-629`). Proof length: HOL 9 lines
    (about 10 with the inline bisimulation expanded); Lean 12 proof lines plus
    the 92-line private holDivUnfold_inr helper, which performs that inline
    bisimulation (104 lines, about 11x). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_ret" 617
  (total_function_inhabitants := [ρ])]
theorem holIflat_ret {α ε ρ : Type} [Nonempty ρ]
    (r : HolDivItree α ε ρ) :
    holIflat (α := α) (ε := ε) (ρ := ρ)
      (holDivTreeRet (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r) = r := by
  rcases holDivItree_cases r with ⟨r0, rfl⟩ | rfl | ⟨e, g, rfl⟩
  · rw [holIflat, holDivUnfold_eq]
    simp [holIflatStep, holDivCase]
  · rw [holIflat, holDivUnfold_eq]
    simp [holIflatStep, holDivCase]
  · rw [holIflat, holDivUnfold_eq]
    simp [holIflatStep, holDivCase]
    apply congrArg (holDivVis (α := α) (ε := ε) (ρ := ρ) e)
    funext a
    exact (congrArg (fun t => holDivUnfold
        (holIflatStep (α := α) (ε := ε) (ρ := ρ)) (.inr t))
        (holDivTail_holDivVis e g a _)).trans (holDivUnfold_inr (g a))


/-- HOL `iflat_vis` (`itreeScript.sml:631-635`). Proof length: HOL 1 line;
    Lean 7 proof lines (about 7x), because holDivCase and the tail rewrite are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_vis" 631
  (total_function_inhabitants := [ρ])]
theorem holIflat_vis {α ε ρ : Type} [Nonempty ρ] (ov : ε)
    (f : α → HolDivItree α ε (HolDivItree α ε ρ)) :
    holIflat (α := α) (ε := ε) (ρ := ρ)
        (holDivVis (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) ov f) =
      holDivVis (α := α) (ε := ε) (ρ := ρ) ov
        (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (f a)) := by
  rw [holIflat, holDivUnfold_eq]
  simp [holIflatStep, holDivCase]
  apply congrArg (holDivVis (α := α) (ε := ε) (ρ := ρ) ov)
  funext a
  exact congrArg (fun t => holDivUnfold
    (holIflatStep (α := α) (ε := ε) (ρ := ρ)) (.inl t))
    (holDivTail_holDivVis ov f a _)

/-- HOL `imap_def` (`itreeScript.sml:656-662`): functorial map on return
    values. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_def" 656
  (total_function_inhabitants := [δ, γ])]
noncomputable def holImap {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (g : δ → γ) (itr : HolDivItree α ε δ) : HolDivItree α ε γ :=
  holDivUnfold
    (fun x : HolDivItree α ε δ =>
      holDivCase x (fun r => .ret (g r)) .div (fun e f => .vis e f)) itr

/-- HOL `imap_ret` (`itreeScript.sml:664-668`). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_ret" 664
  (total_function_inhabitants := [δ, γ])]
theorem holImap_ret {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (g : δ → γ) (rv : δ) :
    holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g
        (holDivTreeRet (α := α) (ε := ε) (ρ := δ) rv) =
      holDivTreeRet (α := α) (ε := ε) (ρ := γ) (g rv) := by
  rw [holImap, holDivUnfold_eq]
  simp [holDivCase]

/-- HOL `imap_div` (`itreeScript.sml:670-674`). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_div" 670
  (total_function_inhabitants := [δ, γ])]
theorem holImap_div {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (g : δ → γ) :
    holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g
        (holDivDiv (α := α) (ε := ε) (ρ := δ)) =
      holDivDiv (α := α) (ε := ε) (ρ := γ) := by
  rw [holImap, holDivUnfold_eq]
  simp [holDivCase]

/-- HOL `imap_vis` (`itreeScript.sml:676-680`). Proof length: HOL 1 line;
    Lean 3 proof lines (about 3x), because the case reduction and equality are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_vis" 676
  (total_function_inhabitants := [δ, γ])]
theorem holImap_vis {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (f : δ → γ) (ov : ε) (g : α → HolDivItree α ε δ) :
    holImap (α := α) (ε := ε) (δ := δ) (γ := γ) f
        (holDivVis (α := α) (ε := ε) (ρ := δ) ov g) =
      holDivVis (α := α) (ε := ε) (ρ := γ) ov
        (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) f (g a)) := by
  rw [holImap, holDivUnfold_eq]
  simp only [holDivCase]
  rfl

/-- HOL `ibind_def` (`itreeScript.sml:721-723`): bind for the Div-carrying
    interaction tree. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_def" 721
  (total_function_inhabitants := [δ, γ])]
noncomputable def holIbind {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (itr : HolDivItree α ε δ) (f : δ → HolDivItree α ε γ) :
    HolDivItree α ε γ :=
  holIflat (α := α) (ε := ε) (ρ := γ)
    (holImap (α := α) (ε := ε) (δ := δ) (γ := HolDivItree α ε γ) f itr)

/-- HOL `ibind_left_id` (`itreeScript.sml:725-729`). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_left_id" 725
  (total_function_inhabitants := [δ, γ])]
theorem holIbind_left_id {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (itr : δ) (f : δ → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
        (holDivTreeRet (α := α) (ε := ε) (ρ := δ) itr) f = f itr := by
  rw [holIbind, holImap_ret, holIflat_ret]


/-- HOL `iflat_eq_ret` (`itreeScript.sml:637-641`): flattening equals a return
    exactly when the input is a return of that return. Proof length: HOL 1 line;
    Lean about 60x (60 proof lines) because the constructor cases and
    distinctness at both carriers are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_eq_ret" 637
  (total_function_inhabitants := [ρ])]
theorem holIflat_eq_ret {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) (rv : ρ) :
    (holIflat (α := α) (ε := ε) (ρ := ρ) itr =
        holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv ↔
      itr = holDivTreeRet (α := α) (ε := ε) (ρ := HolDivItree α ε ρ)
        (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)) ∧
    (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv =
        holIflat (α := α) (ε := ε) (ρ := ρ) itr ↔
      itr = holDivTreeRet (α := α) (ε := ε) (ρ := HolDivItree α ε ρ)
        (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)) := by
  rcases holDivItree_cases itr with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
  · rw [holIflat_ret]
    constructor
    · constructor
      · intro h
        exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)).mpr h
      · intro h
        exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)).mp h
    · constructor
      · intro h
        exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)).mpr h.symm
      · intro h
        exact ((holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)).mp h).symm
  · rw [holIflat_div]
    constructor
    · constructor
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 rv)
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).1
            (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv))
    · constructor
      · intro h
        exact absurd h
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 rv)
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).1
            (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv))
  · rw [holIflat_vis]
    constructor
    · constructor
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 rv
            (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) e)
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.1
            (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv) g e)
    · constructor
      · intro h
        exact absurd h
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 rv
            (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) e)
      · intro h
        exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.1
            (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv) g e)

/-- HOL `iflat_eq_vis` (`itreeScript.sml:643-648`): flattening equals a
    visible node for a visible input or a return of that visible node. Proof
    length: HOL 1 line; Lean about 47x (47 proof lines) because the constructor
    cases, injectivity and distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_eq_vis" 643
  (total_function_inhabitants := [ρ])]
theorem holIflat_eq_vis {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) (ov : ε)
    (f : α → HolDivItree α ε ρ) :
    holIflat (α := α) (ε := ε) (ρ := ρ) itr =
        holDivVis (α := α) (ε := ε) (ρ := ρ) ov f ↔
      (∃ g : α → HolDivItree α ε (HolDivItree α ε ρ),
        itr = holDivVis (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ) ov g ∧
        (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) = f) ∨
      itr = holDivTreeRet (α := α) (ε := ε) (ρ := HolDivItree α ε ρ)
        (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) := by
  rcases holDivItree_cases itr with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
  · rw [holIflat_ret]
    constructor
    · intro h
      right
      exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
        (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)).mpr h
    · rintro (⟨g', hg, _⟩ | hret)
      · exact absurd hg
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.1 r g' ov)
      · exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)).mp hret
  · rw [holIflat_div]
    constructor
    · intro h
      exact absurd h
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.2 f ov)
    · rintro (⟨g', hg, _⟩ | hret)
      · exact absurd hg
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.2 g' ov)
      · exact absurd hret.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).1
            (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f))
  · rw [holIflat_vis]
    constructor
    · intro h
      obtain ⟨he, hf⟩ := (holDivVis_inj (α := α) (ε := ε) (ρ := ρ) e
        (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) ov f).mp h
      left
      refine ⟨g, ?_, hf⟩
      rw [he]
    · rintro (⟨g', hg, hf⟩ | hret)
      · obtain ⟨he, hgeq⟩ := (holDivVis_inj (α := α) (ε := ε)
          (ρ := HolDivItree α ε ρ) e g ov g').mp hg
        subst e
        subst g'
        exact (holDivVis_inj (α := α) (ε := ε) (ρ := ρ) ov
          (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) ov f).mpr
          ⟨rfl, hf⟩
      · exact absurd hret.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.1
            (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) g e)

/-- HOL `iflat_eq_div` (`itreeScript.sml:650-654`): flattening diverges exactly
    for divergence or a return of divergence. Proof length: HOL 1 line; Lean
    about 30x (30 proof lines) because the constructor cases and distinctness
    are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iflat_eq_div" 650
  (total_function_inhabitants := [ρ])]
theorem holIflat_eq_div {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) :
    holIflat (α := α) (ε := ε) (ρ := ρ) itr =
        holDivDiv (α := α) (ε := ε) (ρ := ρ) ↔
      itr = holDivDiv (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) ∨
      itr = holDivTreeRet (α := α) (ε := ε) (ρ := HolDivItree α ε ρ)
        (holDivDiv (α := α) (ε := ε) (ρ := ρ)) := by
  rcases holDivItree_cases itr with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
  · rw [holIflat_ret]
    constructor
    · intro h
      right
      exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
        (holDivDiv (α := α) (ε := ε) (ρ := ρ))).mpr h
    · rintro (h | h)
      · exact absurd h
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).1 r)
      · exact (holDivRet_inj (α := α) (ε := ε) (ρ := HolDivItree α ε ρ) r
          (holDivDiv (α := α) (ε := ε) (ρ := ρ))).mp h
  · rw [holIflat_div]
    simp
  · rw [holIflat_vis]
    constructor
    · intro h
      exact absurd h.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.2
          (fun a => holIflat (α := α) (ε := ε) (ρ := ρ) (g a)) e)
    · rintro (h | h)
      · exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.2 g e)
      · exact absurd h.symm
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)).2.1
            (holDivDiv (α := α) (ε := ε) (ρ := ρ)) g e)

/-- HOL `imap_eq_ret` (`itreeScript.sml:682-686`): a mapped tree is a return
    exactly for a returned input. Proof length: HOL 1 line; Lean about 27x
    (27 proof lines) because the constructor cases and distinctness are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_eq_ret" 682
  (total_function_inhabitants := [δ, γ])]
theorem holImap_eq_ret {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (r : γ) (g : δ → γ) (itr : HolDivItree α ε δ) :
    holDivTreeRet (α := α) (ε := ε) (ρ := γ) r =
        holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g itr ↔
      ∃ x : δ, itr = holDivTreeRet (α := α) (ε := ε) (ρ := δ) x ∧
        g x = r := by
  rcases holDivItree_cases itr with ⟨x, rfl⟩ | rfl | ⟨e, f, rfl⟩
  · rw [holImap_ret]
    constructor
    · intro h
      refine ⟨x, rfl, ?_⟩
      exact ((holDivRet_inj (α := α) (ε := ε) (ρ := γ) r (g x)).mp h).symm
    · rintro ⟨x', hx, hg⟩
      obtain rfl := (holDivRet_inj (α := α) (ε := ε) (ρ := δ) x x').mp hx
      exact (holDivRet_inj (α := α) (ε := ε) (ρ := γ) r (g x)).mpr hg.symm
  · rw [holImap_div]
    constructor
    · intro h
      exact absurd h
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 r)
    · rintro ⟨x', hx, _⟩
      exact absurd hx.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).1 x')
  · rw [holImap_vis]
    constructor
    · intro h
      exact absurd h
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 r
          (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (f a)) e)
    · rintro ⟨x', hx, _⟩
      exact absurd hx.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).2.1 x' f e)

/-- HOL `imap_eq_vis` (`itreeScript.sml:688-692`): a mapped tree is visible
    exactly for a visible input with the mapped continuation. Proof length:
    HOL 1 line; Lean about 33x (33 proof lines) because the constructor cases,
    injectivity and distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_eq_vis" 688
  (total_function_inhabitants := [δ, γ])]
theorem holImap_eq_vis {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (rv : ε) (f : α → HolDivItree α ε γ) (g : δ → γ)
    (itr : HolDivItree α ε δ) :
    holDivVis (α := α) (ε := ε) (ρ := γ) rv f =
        holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g itr ↔
      ∃ h : α → HolDivItree α ε δ,
        itr = holDivVis (α := α) (ε := ε) (ρ := δ) rv h ∧
        (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (h a)) = f := by
  rcases holDivItree_cases itr with ⟨x, rfl⟩ | rfl | ⟨e, h, rfl⟩
  · rw [holImap_ret]
    constructor
    · intro heq
      exact absurd heq.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 (g x) f rv)
    · rintro ⟨h', hx, _⟩
      exact absurd hx
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).2.1 x h' rv)
  · rw [holImap_div]
    constructor
    · intro heq
      exact absurd heq.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2 f rv)
    · rintro ⟨h', hx, _⟩
      exact absurd hx
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).2.2 h' rv)
  · rw [holImap_vis]
    constructor
    · intro heq
      obtain ⟨hrv, hf⟩ := (holDivVis_inj (α := α) (ε := ε) (ρ := γ) rv f e
        (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (h a))).mp heq
      refine ⟨h, ?_, hf.symm⟩
      rw [hrv]
    · rintro ⟨h', hvis, hf⟩
      obtain ⟨hev, hgh⟩ := (holDivVis_inj (α := α) (ε := ε)
        (ρ := δ) e h rv h').mp hvis
      subst e
      subst h'
      exact (holDivVis_inj (α := α) (ε := ε) (ρ := γ) rv f rv
        (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (h a))).mpr
        ⟨rfl, hf.symm⟩

/-- HOL `imap_eq_div` (`itreeScript.sml:694-698`): a mapped tree diverges iff
    the input diverges. Proof length: HOL 1 line; Lean about 38x (38 proof
    lines) because the constructor cases and distinctness at both carriers are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_eq_div" 694
  (total_function_inhabitants := [δ, γ])]
theorem holImap_eq_div {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (g : δ → γ) (itr : HolDivItree α ε δ) :
    (holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g itr =
        holDivDiv (α := α) (ε := ε) (ρ := γ) ↔
      itr = holDivDiv (α := α) (ε := ε) (ρ := δ)) ∧
    (holDivDiv (α := α) (ε := ε) (ρ := γ) =
        holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g itr ↔
      itr = holDivDiv (α := α) (ε := ε) (ρ := δ)) := by
  rcases holDivItree_cases itr with ⟨x, rfl⟩ | rfl | ⟨e, h, rfl⟩
  · rw [holImap_ret]
    constructor
    · constructor
      · intro heq
        exact absurd heq
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 (g x))
      · intro heq
        exact absurd heq
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).1 x)
    · constructor
      · intro heq
        exact absurd heq.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 (g x))
      · intro heq
        exact absurd heq
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).1 x)
  · rw [holImap_div]
    simp
  · rw [holImap_vis]
    constructor
    · constructor
      · intro heq
        exact absurd heq.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2
            (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (h a)) e)
      · intro heq
        exact absurd heq.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).2.2 h e)
    · constructor
      · intro heq
        exact absurd heq
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2
            (fun a => holImap (α := α) (ε := ε) (δ := δ) (γ := γ) g (h a)) e)
      · intro heq
        exact absurd heq.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := δ)).2.2 h e)

/-- HOL `imap_id` (`itreeScript.sml:700-706`): mapping the identity is the
    identity on trees. Proof length: HOL 3 lines; Lean about 15x (44 proof
    lines) because the bisimulation clauses are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_id" 700
  (total_function_inhabitants := [γ])]
theorem holImap_id {α ε γ : Type} [Nonempty γ]
    (itr : HolDivItree α ε γ) :
    holImap (α := α) (ε := ε) (δ := γ) (γ := γ) (fun x => x) itr = itr := by
  rw [holDivBisimulation]
  refine ⟨fun x y => x = holImap (α := α) (ε := ε) (δ := γ) (γ := γ)
      (fun z => z) y, rfl, ?_, ?_, ?_⟩
  · intro x t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holImap_ret] at hR
      have hxr := (holDivRet_inj (α := α) (ε := ε) (ρ := γ) x r).mp hR
      subst hxr
      rfl
    · rw [holImap_div] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 x)
    · rw [holImap_vis] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 x
          (fun a => holImap (α := α) (ε := ε) (δ := γ) (γ := γ)
            (fun z => z) (g a)) e)
  · intro t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holImap_ret] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 r)
    · rfl
    · rw [holImap_vis] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2
          (fun a => holImap (α := α) (ε := ε) (δ := γ) (γ := γ)
            (fun z => z) (g a)) e)
  · intro a f t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holImap_ret] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 r f a)
    · rw [holImap_div] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2 f a)
    · rw [holImap_vis] at hR
      obtain ⟨hea, hf⟩ := (holDivVis_inj (α := α) (ε := ε) (ρ := γ)
        a f e (fun s => holImap (α := α) (ε := ε) (δ := γ) (γ := γ)
          (fun z => z) (g s))).mp hR
      refine ⟨g, ?_, fun s => ?_⟩
      · rw [← hea]
      · exact congrFun hf s

/-- HOL `imap_composition` (`itreeScript.sml:708-717`): mapping a composition
    is the composition of the maps. Proof length: HOL 6 lines; Lean about 13x
    (76 proof lines) because the bisimulation relation is checked case by case
    over the seed tree. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "imap_composition" 708
  (total_function_inhabitants := [δ, ε, γ])]
theorem holImap_composition {α β γ δ ε : Type}
    [Nonempty δ] [Nonempty ε] [Nonempty γ]
    (f : ε → γ) (g : δ → ε) (itr : HolDivItree α β δ) :
    holImap (α := α) (ε := β) (δ := δ) (γ := γ) (fun x => f (g x)) itr =
      holImap (α := α) (ε := β) (δ := ε) (γ := γ) f
        (holImap (α := α) (ε := β) (δ := δ) (γ := ε) g itr) := by
  let fg : δ → γ := fun x => f (g x)
  rw [holDivBisimulation]
  refine ⟨fun x y => ∃ u : HolDivItree α β δ,
      x = holImap (α := α) (ε := β) (δ := δ) (γ := γ) fg u ∧
      y = holImap (α := α) (ε := β) (δ := ε) (γ := γ) f
            (holImap (α := α) (ε := β) (δ := δ) (γ := ε) g u),
    ⟨itr, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t' hR
    rcases hR with ⟨u, hx, ht⟩
    rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
    · rw [holImap_ret] at hx ht
      have hxr := (holDivRet_inj (α := α) (ε := β) (ρ := γ)
        x (fg r)).mp hx
      subst hxr
      change t' = holDivTreeRet (f (g r))
      rw [ht, holImap_ret]
    · rw [holImap_div] at hx
      exact absurd hx
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).1 x)
    · rw [holImap_vis] at hx
      exact absurd hx
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).2.1 x
          (fun a => holImap (α := α) (ε := β) (δ := δ) (γ := γ) fg (h a))
          e)
  · intro t' hR
    rcases hR with ⟨u, hx, ht⟩
    rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
    · rw [holImap_ret] at hx
      exact absurd hx.symm
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).1 (fg r))
    · rw [holImap_div, holImap_div] at ht
      exact ht
    · rw [holImap_vis] at hx
      exact absurd hx
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).2.2
          (fun a => holImap (α := α) (ε := β) (δ := δ) (γ := γ) fg (h a))
          e)
  · intro a f' t' hR
    rcases hR with ⟨u, hx, ht⟩
    rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
    · rw [holImap_ret] at hx
      exact absurd hx.symm
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).2.1
          (fg r) f' a)
    · rw [holImap_div] at hx
      exact absurd hx.symm
        ((holDivItree_distinct (α := α) (ε := β) (ρ := γ)).2.2 f' a)
    · rw [holImap_vis] at hx
      obtain ⟨hea, hf⟩ := (holDivVis_inj (α := α) (ε := β) (ρ := γ)
        a f' e (fun s => holImap (α := α) (ε := β) (δ := δ) (γ := γ) fg
          (h s))).mp hx
      subst e
      rw [holImap_vis, holImap_vis] at ht
      refine ⟨fun s => holImap (α := α) (ε := β) (δ := ε) (γ := γ) f
          (holImap (α := α) (ε := β) (δ := δ) (γ := ε) g (h s)), ht, ?_⟩
      intro s
      refine ⟨h s, ?_, rfl⟩
      exact congrFun hf s

private theorem holIbind_div_eq {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (f : δ → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
        (holDivDiv (α := α) (ε := ε) (ρ := δ)) f =
      holDivDiv (α := α) (ε := ε) (ρ := γ) := by
  rw [holIbind, holImap_div, holIflat_div]

private theorem holIbind_vis_eq {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (ov : ε) (h : α → HolDivItree α ε δ)
    (f : δ → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
        (holDivVis (α := α) (ε := ε) (ρ := δ) ov h) f =
      holDivVis (α := α) (ε := ε) (ρ := γ) ov
        (fun a => holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) (h a) f) := by
  rw [holIbind, holImap_vis, holIflat_vis]
  rfl

/-- HOL `ibind_eq_ret` (`itreeScript.sml:740-744`): bind yields a return
    exactly for a returned input mapped to that return. Proof length: HOL 1
    line; Lean about 14x (14 proof lines) because the iflat/imap rewrites and
    both equality orientations are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_eq_ret" 740
  (total_function_inhabitants := [δ, γ])]
theorem holIbind_eq_ret {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (itr : HolDivItree α ε δ) (f : δ → HolDivItree α ε γ) (v : γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) itr f =
        holDivTreeRet (α := α) (ε := ε) (ρ := γ) v ↔
      ∃ v' : δ, itr = holDivTreeRet (α := α) (ε := ε) (ρ := δ) v' ∧
        f v' = holDivTreeRet (α := α) (ε := ε) (ρ := γ) v := by
  rw [holIbind,
    (holIflat_eq_ret (α := α) (ε := ε) (ρ := γ)
      (holImap (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ) f itr) v).1]
  constructor
  · intro h
    exact (holImap_eq_ret (α := α) (ε := ε) (δ := δ)
      (γ := HolDivItree α ε γ)
      (holDivTreeRet (α := α) (ε := ε) (ρ := γ) v) f itr).mp h.symm
  · intro h
    exact ((holImap_eq_ret (α := α) (ε := ε) (δ := δ)
      (γ := HolDivItree α ε γ)
      (holDivTreeRet (α := α) (ε := ε) (ρ := γ) v) f itr).mpr h).symm

/-- HOL `ibind_eq_div` (`itreeScript.sml:746-750`): bind diverges for a
    divergent input or a returned input mapped to divergence. Proof length:
    HOL 1 line; Lean about 20x (20 proof lines) because the iflat/imap
    rewrites and disjunction orientation are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_eq_div" 746
  (total_function_inhabitants := [δ, γ])]
theorem holIbind_eq_div {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (itr : HolDivItree α ε δ) (f : δ → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) itr f =
        holDivDiv (α := α) (ε := ε) (ρ := γ) ↔
      itr = holDivDiv (α := α) (ε := ε) (ρ := δ) ∨
        ∃ x : δ, itr = holDivTreeRet (α := α) (ε := ε) (ρ := δ) x ∧
          f x = holDivDiv (α := α) (ε := ε) (ρ := γ) := by
  rw [holIbind, holIflat_eq_div]
  constructor
  · rintro (h | h)
    · left
      exact ((holImap_eq_div (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ) f itr).1).mp h
    · right
      exact (holImap_eq_ret (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ)
        (holDivDiv (α := α) (ε := ε) (ρ := γ)) f itr).mp h.symm
  · rintro (h | ⟨x, hx, hf⟩)
    · left
      exact ((holImap_eq_div (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ) f itr).1).mpr h
    · right
      exact ((holImap_eq_ret (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ)
        (holDivDiv (α := α) (ε := ε) (ρ := γ)) f itr).mpr
        ⟨x, hx, hf⟩).symm

/-- HOL `ibind_eq_vis` (`itreeScript.sml:752-757`): bind yields a visible node
    for a visible input or a returned input mapped to that visible node. Proof
    length: HOL 1 line; Lean about 27x (27 proof lines) because the iflat/imap
    rewrites, composition and disjunction orientation are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_eq_vis" 752
  (total_function_inhabitants := [δ, γ])]
theorem holIbind_eq_vis {α ε δ γ : Type} [Nonempty δ] [Nonempty γ]
    (itr : HolDivItree α ε δ) (f : δ → HolDivItree α ε γ)
    (rv : ε) (g : α → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) itr f =
        holDivVis (α := α) (ε := ε) (ρ := γ) rv g ↔
      (∃ h : α → HolDivItree α ε δ,
        itr = holDivVis (α := α) (ε := ε) (ρ := δ) rv h ∧
        (fun a => holIflat (α := α) (ε := ε) (ρ := γ)
            (holImap (α := α) (ε := ε) (δ := δ)
              (γ := HolDivItree α ε γ) f (h a))) = g) ∨
      ∃ x : δ, itr = holDivTreeRet (α := α) (ε := ε) (ρ := δ) x ∧
        f x = holDivVis (α := α) (ε := ε) (ρ := γ) rv g := by
  rw [holIbind, holIflat_eq_vis]
  constructor
  · rintro (⟨h', hvis', hf'⟩ | hret)
    · left
      obtain ⟨h, hvis, hfh⟩ :=
        (holImap_eq_vis (α := α) (ε := ε) (δ := δ)
          (γ := HolDivItree α ε γ) rv h' f itr).mp hvis'.symm
      refine ⟨h, hvis, ?_⟩
      have hf'' : (fun a => holIflat (α := α) (ε := ε) (ρ := γ)
          (holImap (α := α) (ε := ε) (δ := δ)
            (γ := HolDivItree α ε γ) f (h a))) = g := by
        rw [← hfh] at hf'
        simpa using hf'
      exact hf''
    · right
      exact (holImap_eq_ret (α := α) (ε := ε) (δ := δ)
        (γ := HolDivItree α ε γ)
        (holDivVis (α := α) (ε := ε) (ρ := γ) rv g) f itr).mp hret.symm
  · rintro (⟨h, hvis, hf⟩ | ⟨x, hx, hfx⟩)
    · left
      refine ⟨fun a => holImap (α := α) (ε := ε) (δ := δ)
          (γ := HolDivItree α ε γ) f (h a), ?_, ?_⟩
      · rw [hvis, holImap_vis]
      · exact hf
    · right
      rw [hx, holImap_ret, hfx]

/-- HOL `ibind_right_id` (`itreeScript.sml:731-738`): binding with the return
    constructor is the identity. Proof length: HOL 4 lines; Lean about 11x
    (45 proof lines) because the bisimulation clauses and constructor cases are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_right_id" 731
  (total_function_inhabitants := [γ])]
theorem holIbind_right_id {α ε γ : Type} [Nonempty γ]
    (itr : HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := γ) (γ := γ) itr
        (fun x => holDivTreeRet (α := α) (ε := ε) (ρ := γ) x) = itr := by
  rw [holDivBisimulation]
  refine ⟨fun x y => x = holIbind (α := α) (ε := ε) (δ := γ) (γ := γ) y
      (fun z => holDivTreeRet (α := α) (ε := ε) (ρ := γ) z),
    rfl, ?_, ?_, ?_⟩
  · intro x t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holIbind_left_id] at hR
      have hxr := (holDivRet_inj (α := α) (ε := ε) (ρ := γ) x r).mp hR
      subst hxr
      rfl
    · rw [holIbind_div_eq] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 x)
    · rw [holIbind_vis_eq] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 x
          (fun a => holIbind (α := α) (ε := ε) (δ := γ) (γ := γ) (g a)
            (fun z => holDivTreeRet (α := α) (ε := ε) (ρ := γ) z)) e)
  · intro t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holIbind_left_id] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 r)
    · rfl
    · rw [holIbind_vis_eq] at hR
      exact absurd hR
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2
          (fun a => holIbind (α := α) (ε := ε) (δ := γ) (γ := γ) (g a)
            (fun z => holDivTreeRet (α := α) (ε := ε) (ρ := γ) z)) e)
  · intro a f t' hR
    rcases holDivItree_cases t' with ⟨r, rfl⟩ | rfl | ⟨e, g, rfl⟩
    · rw [holIbind_left_id] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 r f a)
    · rw [holIbind_div_eq] at hR
      exact absurd hR.symm
        ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2 f a)
    · rw [holIbind_vis_eq] at hR
      obtain ⟨hea, hf⟩ := (holDivVis_inj (α := α) (ε := ε) (ρ := γ) a f e
        (fun s => holIbind (α := α) (ε := ε) (δ := γ) (γ := γ) (g s)
          (fun z => holDivTreeRet (α := α) (ε := ε) (ρ := γ) z))).mp hR
      refine ⟨g, ?_, fun s => ?_⟩
      · rw [← hea]
      · exact congrFun hf s

/-- HOL `ibind_assoc` (`itreeScript.sml:759-769`): associativity of bind.
    Proof length: HOL 7 lines; Lean about 10x (67 proof lines) because the
    bisimulation relation and constructor cases are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ibind_assoc" 759
  (total_function_inhabitants := [δ, η, γ])]
theorem holIbind_assoc {α ε δ η γ : Type}
    [Nonempty δ] [Nonempty η] [Nonempty γ]
    (itr : HolDivItree α ε δ) (f : δ → HolDivItree α ε η)
    (g : η → HolDivItree α ε γ) :
    holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) itr
        (fun x => holIbind (α := α) (ε := ε) (δ := η) (γ := γ) (f x) g) =
      holIbind (α := α) (ε := ε) (δ := η) (γ := γ)
        (holIbind (α := α) (ε := ε) (δ := δ) (γ := η) itr f) g := by
  let F : δ → HolDivItree α ε γ := fun x =>
    holIbind (α := α) (ε := ε) (δ := η) (γ := γ) (f x) g
  change holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) itr F =
    holIbind (α := α) (ε := ε) (δ := η) (γ := γ)
      (holIbind (α := α) (ε := ε) (δ := δ) (γ := η) itr f) g
  rw [holDivBisimulation]
  refine ⟨fun x y => (∃ u : HolDivItree α ε δ,
      x = holIbind (α := α) (ε := ε) (δ := δ) (γ := γ) u F ∧
      y = holIbind (α := α) (ε := ε) (δ := η) (γ := γ)
        (holIbind (α := α) (ε := ε) (δ := δ) (γ := η) u f) g) ∨
      x = y,
    Or.inl ⟨itr, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x t' hR
    rcases hR with ⟨u, hx, ht⟩ | hxy
    · rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
      · rw [holIbind_left_id] at hx ht
        change t' = F r at ht
        rw [← hx] at ht
        exact ht
      · rw [holIbind_div_eq] at hx
        exact absurd hx
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).1 x)
      · rw [holIbind_vis_eq] at hx
        exact absurd hx
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.1 x
            (fun a => holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
              (h a) F) e)
    · exact hxy.symm
  · intro t' hR
    rcases hR with ⟨u, hx, ht⟩ | hxy
    · rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
      · rw [holIbind_left_id] at hx ht
        change t' = F r at ht
        rw [← hx] at ht
        exact ht
      · rw [holIbind_div_eq] at ht
        rw [holIbind_div_eq] at ht
        exact ht
      · rw [holIbind_vis_eq] at hx
        exact absurd hx
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2
            (fun a => holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
              (h a) F) e)
    · exact hxy.symm
  · intro a f' t' hR
    rcases hR with ⟨u, hx, ht⟩ | hxy
    · rcases holDivItree_cases u with ⟨r, rfl⟩ | rfl | ⟨e, h, rfl⟩
      · rw [holIbind_left_id] at hx ht
        change t' = F r at ht
        rw [← hx] at ht
        exact ⟨f', ht, fun s => Or.inr rfl⟩
      · rw [holIbind_div_eq] at hx
        exact absurd hx.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := γ)).2.2 f' a)
      · rw [holIbind_vis_eq] at hx
        obtain ⟨hea, hf⟩ := (holDivVis_inj (α := α) (ε := ε) (ρ := γ) a f'
          e (fun s => holIbind (α := α) (ε := ε) (δ := δ) (γ := γ)
            (h s) F)).mp hx
        subst f'
        rw [holIbind_vis_eq, holIbind_vis_eq] at ht
        refine ⟨fun s => holIbind (α := α) (ε := ε) (δ := η) (γ := γ)
            (holIbind (α := α) (ε := ε) (δ := δ) (γ := η) (h s) f) g,
          ?_, fun s => Or.inl ⟨h s, rfl, rfl⟩⟩
        rw [hea]
        exact ht
    · exact ⟨f', hxy.symm, fun s => Or.inr rfl⟩

/-- HOL `iset` (`itreeScript.sml:771-776`, `Inductive iset`): `e` occurs in a
    returned leaf of a tree. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset" 771
  (total_function_inhabitants := [ρ])]
inductive holDivISet {α ε ρ : Type} [Nonempty ρ] :
    HolDivItree α ε ρ → ρ → Prop where
  | ret (e : ρ) : holDivISet (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) e
  | vis {e : ρ} {f : α → HolDivItree α ε ρ} {i : α} {ov : ε} :
      holDivISet (f i) e →
        holDivISet (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) e

/-- HOL `iset_rules` (`itreeScript.sml:771-776`): the two constructors of
    `iset`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_rules" 771
  (total_function_inhabitants := [ρ])]
theorem holDivISet_rules {α ε ρ : Type} [Nonempty ρ] :
    (∀ e : ρ, holDivISet (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) e) ∧
      (∀ (e : ρ) (f : α → HolDivItree α ε ρ) (i : α) (ov : ε),
        holDivISet (f i) e → holDivISet (holDivVis ov f) e) :=
  ⟨fun e => holDivISet.ret e, fun _ _ _ _ h => holDivISet.vis h⟩

/-- HOL `iset_ind` (`itreeScript.sml:771-776`): induction principle for
    `iset`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_ind" 771
  (total_function_inhabitants := [ρ])]
theorem holDivISet_ind {α ε ρ : Type} [Nonempty ρ]
    (iset' : HolDivItree α ε ρ → ρ → Prop)
    (h : (∀ e : ρ, iset' (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) e) ∧
      (∀ (e : ρ) (f : α → HolDivItree α ε ρ) (i : α) (ov : ε),
        iset' (f i) e → iset' (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) e)) :
    ∀ (a0 : HolDivItree α ε ρ) (a1 : ρ), holDivISet a0 a1 → iset' a0 a1 := by
  intro a0 a1 hat
  induction hat with
  | ret e => exact h.1 e
  | vis hf ih => exact h.2 _ _ _ _ ih

/-- HOL `iset_cases` (`itreeScript.sml:771-776`): the case characterization of
    `iset`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_cases" 771
  (total_function_inhabitants := [ρ])]
theorem holDivISet_cases {α ε ρ : Type} [Nonempty ρ]
    (a0 : HolDivItree α ε ρ) (a1 : ρ) :
    holDivISet a0 a1 ↔
      a0 = holDivTreeRet (α := α) (ε := ε) (ρ := ρ) a1 ∨
      ∃ (f : α → HolDivItree α ε ρ) (i : α) (ov : ε),
        a0 = holDivVis (α := α) (ε := ε) (ρ := ρ) ov f ∧
          holDivISet (f i) a1 := by
  constructor
  · intro h
    cases h with
    | ret e => exact Or.inl rfl
    | vis hf => exact Or.inr ⟨_, _, _, rfl, hf⟩
  · rintro (rfl | ⟨f, i, ov, rfl, hf⟩)
    · exact holDivISet.ret a1
    · exact holDivISet.vis hf

/-- HOL `iset_thm` (`itreeScript.sml:778-784`): the constructor equations for
    `iset`. Proof length: HOL 1 line; Lean 34 proof lines (about 34x), because
    each constructor case and equality orientation is explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_thm" 778
  (total_function_inhabitants := [ρ])]
theorem holDivISet_thm {α ε α' ε' α'' ε'' ρ : Type} [Nonempty ρ]
    (e e' : ρ) (ov : ε'') (f : α'' → HolDivItree α'' ε'' ρ) :
    (holDivISet (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) e' ↔
        e = e') ∧
    (holDivISet (α := α') (ε := ε') (ρ := ρ) holDivDiv e ↔ False) ∧
    (holDivISet (α := α'') (ε := ε'') (ρ := ρ)
          (holDivVis ov f) e ↔
      ∃ i : α'', holDivISet (f i) e) := by
  constructor
  · rw [holDivISet_cases]
    constructor
    · rintro (h | ⟨g, j, ov', hvis, _⟩)
      · exact (holDivRet_inj e e').mp h
      · exact absurd hvis
          ((holDivItree_distinct (α := α) (ε := ε)
            (ρ := ρ)).2.1 e g ov')
    · intro h
      exact Or.inl ((holDivRet_inj e e').mpr h)
  · constructor
    · rw [holDivISet_cases]
      constructor
      · rintro (h | ⟨g, j, ov', hvis, _⟩)
        · exact absurd h.symm
            ((holDivItree_distinct (α := α') (ε := ε')
              (ρ := ρ)).1 e)
        · exact absurd hvis
            ((holDivItree_distinct (α := α') (ε := ε')
              (ρ := ρ)).2.2 g ov')
      · intro h
        exact False.elim h
    · rw [holDivISet_cases]
      constructor
      · rintro (h | ⟨g, j, ov', hvis, hf⟩)
        · exact absurd h.symm
            ((holDivItree_distinct (α := α'') (ε := ε'')
              (ρ := ρ)).2.1 e f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          rw [hfg]
          exact ⟨j, hf⟩
      · rintro ⟨i, hi⟩
        refine Or.inr ⟨f, i, ov, rfl, ?_⟩
        exact hi

/-- HOL `itree_unfold_err_path` (`itreeScript.sml:399-415`): the rep of the
    error-aware corecursion at a path; bad paths yield `Return ARB`, rendered
    by `holArb`. -/
noncomputable def holDivUnfoldErrPath {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed) :
    ((ε → β → Bool) × (ε → α → ρ) × (ε → ρ)) → seed →
      List (α ⊕ β) → HolDivItreeEl ε ρ
  | (_, _, _), seed, [] =>
      match f seed with
      | .ret r => .ret r
      | .div => .stuck
      | .vis e _ => .event e
  | (rel, errF, err0), seed, n :: rest =>
      match f seed with
      | .ret _ => .ret (holArb ρ)
      | .div => .ret (holArb ρ)
      | .vis e g =>
          match n with
          | .inl x =>
              match rest with
              | [] => .ret (errF e x)
              | _ :: _ => .ret (holArb ρ)
          | .inr y =>
              if rel e y then
                holDivUnfoldErrPath f (rel, errF, err0) (g y) rest
              else
                match rest with
                | [] => .ret (err0 e)
                | _ :: _ => .ret (holArb ρ)

open Classical in
/-- HOL `itree_unfold_err_path` (`itreeScript.sml:399-415`): the error-aware
    corecursion rep at a path. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err_path_def" 399
  (total_function_inhabitants := [ρ])]
theorem holDivUnfoldErrPath_def {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    (seed : seed) (rest : List (α ⊕ β)) (n : α ⊕ β) :
    (holDivUnfoldErrPath f (rel, errF, err0) seed [] =
      match f seed with
      | .ret r => HolDivItreeEl.ret r
      | .div => HolDivItreeEl.stuck
      | .vis e _ => HolDivItreeEl.event e) ∧
    (holDivUnfoldErrPath f (rel, errF, err0) seed (n :: rest) =
      match f seed with
      | .ret _ => HolDivItreeEl.ret (holArb ρ)
      | .div => HolDivItreeEl.ret (holArb ρ)
      | .vis e g =>
          match n with
          | .inl x => if rest = [] then HolDivItreeEl.ret (errF e x)
              else HolDivItreeEl.ret (holArb ρ)
          | .inr y =>
              if rel e y then
                holDivUnfoldErrPath f (rel, errF, err0) (g y) rest
              else if rest = [] then HolDivItreeEl.ret (err0 e)
              else HolDivItreeEl.ret (holArb ρ)) := by
  classical
  constructor
  · rfl
  · cases rest with
    | nil =>
        cases n with
        | inl x =>
            cases hf : f seed with
            | ret r => simp [holDivUnfoldErrPath, hf]
            | div => simp [holDivUnfoldErrPath, hf]
            | vis e g => simp [holDivUnfoldErrPath, hf]
        | inr y =>
            cases hf : f seed with
            | ret r => simp [holDivUnfoldErrPath, hf]
            | div => simp [holDivUnfoldErrPath, hf]
            | vis e g =>
                cases hrel : rel e y with
                | true => simp [holDivUnfoldErrPath, hf, hrel]
                | false => simp [holDivUnfoldErrPath, hf, hrel]
    | cons z zs =>
        cases n with
        | inl x =>
            cases hf : f seed with
            | ret r => simp [holDivUnfoldErrPath, hf]
            | div => simp [holDivUnfoldErrPath, hf]
            | vis e g => simp [holDivUnfoldErrPath, hf]
        | inr y =>
            cases hf : f seed with
            | ret r => simp [holDivUnfoldErrPath, hf]
            | div => simp [holDivUnfoldErrPath, hf]
            | vis e g =>
                cases hrel : rel e y with
                | true => simp [holDivUnfoldErrPath, hf, hrel]
                | false => simp [holDivUnfoldErrPath, hf, hrel]

private theorem holDivPathOk_single_vis {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {s : seed} {e : ε} {g : β → seed}
    (hf : f s = .vis e g) (n : α ⊕ β) :
    holDivPathOk [n] (holDivUnfoldErrPath f (rel, errF, err0) s) := by
  intro xs y ys heq
  cases xs with
  | nil =>
      simp only [List.nil_append] at heq
      injection heq with hny hys
      subst hny
      subst hys
      have hroot : holDivUnfoldErrPath f (rel, errF, err0) s [] = .event e := by
        simp [holDivUnfoldErrPath, hf]
      rw [hroot]
      exact ⟨event_not_stuck e, fun z => event_not_ret e z⟩
  | cons _ _ => simp at heq

private theorem holDivPathOk_inr_cons_iff {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {s : seed} {e : ε} {g : β → seed}
    (hf : f s = .vis e g) {y : β} (hrel : rel e y = true)
    (rest : List (α ⊕ β)) :
    holDivPathOk (.inr y :: rest)
        (holDivUnfoldErrPath f (rel, errF, err0) s) ↔
      holDivPathOk rest
        (holDivUnfoldErrPath f (rel, errF, err0) (g y)) := by
  constructor
  · intro h xs yy ys heq
    have h' := h (.inr y :: xs) yy ys
      (by simp only [List.cons_append, heq])
    simpa [holDivUnfoldErrPath, hf, hrel] using h'
  · intro h xs yy ys heq
    cases xs with
    | nil =>
        simp only [List.nil_append] at heq
        injection heq with hyy hrest
        subst hyy
        subst hrest
        have hroot : holDivUnfoldErrPath f (rel, errF, err0) s [] =
            .event e := by
          simp [holDivUnfoldErrPath, hf]
        rw [hroot]
        exact ⟨event_not_stuck e, fun z => event_not_ret e z⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with hz hrest
        subst hz
        subst hrest
        have hz' := h zs yy ys rfl
        simpa [holDivUnfoldErrPath, hf, hrel] using hz'

theorem holDivUnfoldErrPath_ok {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    (seed : seed) :
    HolDivItreeRepOk (holDivUnfoldErrPath f (rel, errF, err0) seed) := by
  intro path
  induction path generalizing seed with
  | nil =>
      intro hbad
      exact False.elim (hbad (holDivPathOk_nil _))
  | cons n rest ih =>
      intro hbad
      cases hf : f seed with
      | ret r =>
          simp only [holDivUnfoldErrPath, hf]
      | div =>
          simp only [holDivUnfoldErrPath, hf]
      | vis e g =>
          cases n with
          | inl x =>
              cases rest with
              | nil =>
                  exact False.elim (hbad
                    (holDivPathOk_single_vis f rel errF err0 hf (.inl x)))
              | cons z zs =>
                  simp only [holDivUnfoldErrPath, hf]
          | inr y =>
              cases hrel : rel e y with
              | true =>
                  have hbadRest : ¬ holDivPathOk rest
                      (holDivUnfoldErrPath f (rel, errF, err0) (g y)) := by
                    intro hok
                    exact hbad
                      ((holDivPathOk_inr_cons_iff f rel errF err0 hf hrel
                        rest).mpr hok)
                  have hrec := ih (g y) hbadRest
                  simpa [holDivUnfoldErrPath, hf, hrel] using hrec
              | false =>
                  cases rest with
                  | nil =>
                      exact False.elim (hbad
                        (holDivPathOk_single_vis f rel errF err0 hf (.inr y)))
                  | cons z zs =>
                      simp [holDivUnfoldErrPath, hf, hrel]

/-- HOL `itree_rep_abs_itree_unfold_err_path` (`itreeScript.sml:422`,
    `[local]`): the error-aware corecursion representative agrees with
    `itree_unfold_err_path`. Proof length: HOL 12 lines; Lean 3 proof lines
    plus the 39-line untagged `holDivUnfoldErrPath_ok` helper (42 lines total,
    about 3.5x), because the path and error cases are explicit (disclosed here
    and in the manifest). -/
@[hol "HOL/src/coalgebras/itreeScript.sml"
  "itree_rep_abs_itree_unfold_err_path" 422
  (total_function_inhabitants := [ρ])]
theorem holDivItree_rep_abs_itree_unfold_err_path
    {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (err : (ε → β → Bool) × (ε → α → ρ) × (ε → ρ)) (s : seed) :
    ((holDivItreeAbs (holDivUnfoldErrPath f err s) :
      HolDivItree (α ⊕ β) ε ρ)).rep =
      holDivUnfoldErrPath f err s := by
  rcases err with ⟨rel, errF, err0⟩
  unfold holDivItreeAbs
  rw [dite_eq_left (holDivUnfoldErrPath_ok f rel errF err0 s)]

/-- HOL `itree_unfold_err` (`itreeScript.sml:417-420`): the error-aware
    corecursion. -/
noncomputable def holDivUnfoldErr {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed) :
    ((ε → β → Bool) × (ε → α → ρ) × (ε → ρ)) → seed →
      HolDivItree (α ⊕ β) ε ρ
  | (rel, errF, err0), seed =>
      { rep := holDivUnfoldErrPath f (rel, errF, err0) seed
        ok := holDivUnfoldErrPath_ok f rel errF err0 seed }

open Classical in
/-- HOL `itree_unfold_err` (`itreeScript.sml:440-464`): the error-aware
    corecursion one-step equation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err" 440
  (total_function_inhabitants := [ρ])]
theorem holDivUnfoldErr_eq {α β ε ρ seed : Type} [Nonempty ρ]
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    (seed : seed) :
    holDivUnfoldErr f (rel, errF, err0) seed =
      match f seed with
      | .ret r => holDivTreeRet r
      | .div => holDivDiv
      | .vis e g =>
          holDivVis e (fun a =>
            match a with
            | .inl x => holDivTreeRet (errF e x)
            | .inr y =>
                if rel e y then
                  holDivUnfoldErr f (rel, errF, err0) (g y)
                else holDivTreeRet (err0 e)) := by
  apply holDivItree_ext_rep
  funext path
  cases path with
  | nil =>
      cases hf : f seed with
      | ret r =>
          simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, holDivRet_rep_nil]
      | div =>
          simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, holDivDiv_rep_nil]
      | vis e g =>
          simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, holDivVis_rep_nil]
  | cons a rest =>
      cases hf : f seed with
      | ret r =>
          simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, holDivRet_rep_cons]
      | div =>
          simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, holDivDiv_rep_cons]
      | vis e g =>
          cases a with
          | inl x =>
              cases rest with
              | nil =>
                  simp [holDivUnfoldErr, holDivUnfoldErrPath, hf]
              | cons z zs =>
                  simp [holDivUnfoldErr, holDivUnfoldErrPath, hf,
                    holDivRet_rep_cons]
          | inr y =>
              cases hrel : rel e y with
              | true =>
                  cases rest with
                  | nil =>
                      simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, hrel]
                  | cons z zs =>
                      simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, hrel]
              | false =>
                  cases rest with
                  | nil =>
                      simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, hrel,
                        holDivRet_rep_nil]
                  | cons z zs =>
                      simp [holDivUnfoldErr, holDivUnfoldErrPath, hf, hrel,
                        holDivRet_rep_cons]

/-- HOL `ifinite` (`itreeScript.sml:786-793`, `Inductive ifinite`): a tree has
    finitely many reachable nodes. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ifinite" 786
  (total_function_inhabitants := [ρ])]
inductive holDivIFinite {α ε ρ : Type} [Nonempty ρ] :
    HolDivItree α ε ρ → Prop where
  | ret (e : ρ) : holDivIFinite (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)
  | div : holDivIFinite (holDivDiv (α := α) (ε := ε) (ρ := ρ))
  | vis {f : α → HolDivItree α ε ρ} {ov : ε} :
      (∀ iv : α, holDivIFinite (f iv)) →
        holDivIFinite (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)

/-- HOL `ifinite_rules` (`itreeScript.sml:786-793`): the three constructors of
    `ifinite`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ifinite_rules" 786
  (total_function_inhabitants := [ρ])]
theorem holDivIFinite_rules {α ε ρ : Type} [Nonempty ρ] :
    (∀ e : ρ, holDivIFinite (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)) ∧
      holDivIFinite (α := α) (ε := ε) (ρ := ρ) holDivDiv ∧
      ∀ (f : α → HolDivItree α ε ρ) (ov : ε),
        (∀ iv : α, holDivIFinite (f iv)) →
          holDivIFinite (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) :=
  ⟨fun e => holDivIFinite.ret e, holDivIFinite.div,
    fun _ _ h => holDivIFinite.vis h⟩

/-- HOL `ifinite_ind` (`itreeScript.sml:786-793`): induction principle for
    `ifinite`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ifinite_ind" 786
  (total_function_inhabitants := [ρ])]
theorem holDivIFinite_ind {α ε ρ : Type} [Nonempty ρ]
    (ifinite' : HolDivItree α ε ρ → Prop)
    (h : (∀ e : ρ, ifinite' (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)) ∧
      ifinite' (holDivDiv (α := α) (ε := ε) (ρ := ρ)) ∧
      (∀ (f : α → HolDivItree α ε ρ) (ov : ε),
        (∀ iv : α, ifinite' (f iv)) →
          ifinite' (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f))) :
    ∀ (a0 : HolDivItree α ε ρ), holDivIFinite a0 → ifinite' a0 := by
  intro a0 ha
  induction ha with
  | ret e => exact h.1 e
  | div => exact h.2.1
  | vis hf ih => exact h.2.2 _ _ ih

/-- HOL `ifinite_cases` (`itreeScript.sml:786-793`): the case
    characterization of `ifinite`. Proof length: HOL generated case principle
    (1 line); Lean 10 proof lines (about 10x), because the three constructor
    cases and disjunction order are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ifinite_cases" 786
  (total_function_inhabitants := [ρ])]
theorem holDivIFinite_cases {α ε ρ : Type} [Nonempty ρ]
    (a0 : HolDivItree α ε ρ) :
    holDivIFinite a0 ↔
      (∃ e : ρ, a0 = holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) ∨
      a0 = holDivDiv (α := α) (ε := ε) (ρ := ρ) ∨
      ∃ (f : α → HolDivItree α ε ρ) (ov : ε),
        a0 = holDivVis (α := α) (ε := ε) (ρ := ρ) ov f ∧
          ∀ iv : α, holDivIFinite (f iv) := by
  constructor
  · intro h
    cases h with
    | ret e => exact Or.inl ⟨e, rfl⟩
    | div => exact Or.inr (Or.inl rfl)
    | vis hf => exact Or.inr (Or.inr ⟨_, _, rfl, hf⟩)
  · rintro (⟨e, rfl⟩ | rfl | ⟨f, ov, rfl, hf⟩)
    · exact holDivIFinite.ret e
    · exact holDivIFinite.div
    · exact holDivIFinite.vis hf

/-- HOL `itruncate` (`itreeScript.sml:795-800`): truncate a tree to depth
    `n`. -/
noncomputable def holItruncate {α ε ρ : Type} [Nonempty ρ] :
    Nat → HolDivItree α ε ρ → HolDivItree α ε ρ
  | 0, _ => holDivDiv (α := α) (ε := ε) (ρ := ρ)
  | Nat.succ n, t =>
      holDivCase t
        (fun rv => holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv)
        (holDivDiv (α := α) (ε := ε) (ρ := ρ))
        (fun ov f => holDivVis (α := α) (ε := ε) (ρ := ρ) ov
          (fun x => holItruncate n (f x)))

/-- HOL `itruncate_def` (`itreeScript.sml:795-800`): the defining equations
    of `itruncate`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itruncate_def" 795
  (total_function_inhabitants := [ρ])]
theorem holItruncate_def {α ε ρ : Type} [Nonempty ρ] :
    (∀ itr : HolDivItree α ε ρ,
      holItruncate 0 itr = holDivDiv (α := α) (ε := ε) (ρ := ρ)) ∧
    (∀ v2 : Nat,
      holItruncate (Nat.succ v2) (holDivDiv (α := α) (ε := ε) (ρ := ρ)) =
        holDivDiv (α := α) (ε := ε) (ρ := ρ)) ∧
    (∀ (v3 : Nat) (rv : ρ),
      holItruncate (Nat.succ v3)
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv) =
        holDivTreeRet (α := α) (ε := ε) (ρ := ρ) rv) ∧
    ∀ (v4 : Nat) (ov : ε) (f : α → HolDivItree α ε ρ),
      holItruncate (Nat.succ v4)
          (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) =
        holDivVis (α := α) (ε := ε) (ρ := ρ) ov
          (fun x => holItruncate (Nat.succ v4 - 1) (f x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro itr
    rfl
  · intro v2
    simp only [holItruncate, holDivCase_div]
  · intro v3 rv
    simp only [holItruncate, holDivCase_ret]
  · intro v4 ov f
    simp only [holItruncate, holDivCase_vis, Nat.succ_sub_one]

/-- HOL `itruncate_ret` (`itreeScript.sml:802-808`): truncating to a return
    yields that return exactly for a return and nonzero depth.
    Proof-length note: HOL's proof is 3 lines; this port is about 11x that
    with the shared private `holDivCase_ret`, `holDivCase_div` and
    `holDivCase_vis` helpers counted (25 own lines), because the constructor
    cases and distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itruncate_ret" 802
  (total_function_inhabitants := [ρ])]
theorem holItruncate_ret {α ε ρ : Type} [Nonempty ρ]
    (n : Nat) (itr : HolDivItree α ε ρ) (r : ρ) :
    holItruncate n itr = holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r ↔
      itr = holDivTreeRet (α := α) (ε := ε) (ρ := ρ) r ∧ n ≠ 0 := by
  constructor
  · intro h
    cases n with
    | zero =>
        rw [holItruncate] at h
        exact absurd h
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 r).symm
    | succ m =>
        rcases holDivItree_cases itr with ⟨rv, rfl⟩ | rfl | ⟨ov, f, rfl⟩
        · simp only [holItruncate, holDivCase_ret] at h
          exact ⟨h, Nat.succ_ne_zero m⟩
        · simp only [holItruncate, holDivCase_div] at h
          exact absurd h.symm
            ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 r)
        · simp only [holItruncate, holDivCase_vis] at h
          exact absurd h.symm
            ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 r
              (fun x => holItruncate m (f x)) ov)
  · rintro ⟨h, hn⟩
    subst h
    cases n with
    | zero => exact absurd rfl hn
    | succ m =>
        rw [holItruncate]
        simp only [holDivCase_ret]

/-- HOL `itruncate_implies_ifinite` (`itreeScript.sml:810-815`): a tree that
    is unchanged by truncation is finite.
    Proof-length note: HOL's proof is 2 lines; this port is about 12.5x that
    with the shared private `holDivCase_vis` helper counted (19 own lines),
    because the depth cases and constructor cases are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itruncate_implies_ifinite" 810
  (total_function_inhabitants := [ρ])]
theorem holItruncate_implies_ifinite {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε ρ) (n : Nat) :
    holItruncate n itr = itr → holDivIFinite itr := by
  revert itr
  induction n with
  | zero =>
      intro itr h
      rw [holItruncate] at h
      have hdiv : itr = holDivDiv (α := α) (ε := ε) (ρ := ρ) := h.symm
      rw [hdiv]
      exact holDivIFinite.div
  | succ m ih =>
      intro itr h
      rcases holDivItree_cases itr with ⟨rv, rfl⟩ | rfl | ⟨ov, f, rfl⟩
      · exact holDivIFinite.ret rv
      · exact holDivIFinite.div
      · simp only [holItruncate, holDivCase_vis] at h
        obtain ⟨_, hf⟩ :=
          (holDivVis_inj (α := α) (ε := ε) (ρ := ρ) ov
            (fun x => holItruncate m (f x)) ov f).mp h
        refine holDivIFinite.vis fun iv => ih (f iv) ?_
        exact congrFun hf iv

/-- HOL `iset_truncate` (`itreeScript.sml:817-822`): every visited element
    survives some truncation.
    Proof-length note: HOL's proof is 2 lines; this port is about 10x that
    with the shared private `holDivCase_ret` and `holDivCase_vis` helpers
    counted (13 own lines), because the constructor cases and witness
    construction are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_truncate" 817
  (total_function_inhabitants := [ρ])]
theorem holDivISet_truncate {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε ρ) (elem : ρ) :
    holDivISet itr elem →
      ∃ n : Nat, holDivISet (holItruncate n itr) elem := by
  intro h
  induction h with
  | ret e =>
      refine ⟨1, ?_⟩
      rw [holItruncate]
      simp only [holDivCase_ret]
      exact holDivISet.ret e
  | vis hf ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨Nat.succ n, ?_⟩
      rw [holItruncate]
      simp only [holDivCase_vis]
      exact holDivISet.vis hn

/-- HOL `iset_flat_1` (`itreeScript.sml:824-828`): a returned element of a
    flattened tree comes from a returned inner tree. Proof length: HOL 1 line;
    Lean 33 proof lines (about 33x), because the generalized induction
    predicate, the flattening case split and the tree constructors are
    explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_flat_1" 824
  (total_function_inhabitants := [ρ])]
theorem holDivISet_flat_1 {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) (e : ρ) :
    holDivISet (holIflat itr) e →
      ∃ t0 : HolDivItree α ε ρ, holDivISet itr t0 ∧ holDivISet t0 e := by
  intro h
  have hmain : ∀ (a : HolDivItree α ε ρ) (e : ρ),
      holDivISet a e →
        ∀ itr : HolDivItree α ε (HolDivItree α ε ρ),
          holIflat itr = a →
            ∃ t0 : HolDivItree α ε ρ, holDivISet itr t0 ∧ holDivISet t0 e := by
    intro a e h
    induction h with
    | ret e =>
        intro itr ha
        have hitr : itr = holDivTreeRet (α := α) (ε := ε)
            (ρ := HolDivItree α ε ρ)
            (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) :=
          (holIflat_eq_ret (α := α) (ε := ε) (ρ := ρ) itr e).1.mp ha
        refine ⟨holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e, ?_, ?_⟩
        · rw [hitr]
          exact holDivISet.ret _
        · exact holDivISet.ret e
    | @vis e f i ov hf ih =>
        intro itr ha
        rcases (holIflat_eq_vis (α := α) (ε := ε) (ρ := ρ) itr ov f).mp ha with
          ⟨g, hg, hgf⟩ | hg
        · have hgi : holIflat (α := α) (ε := ε) (ρ := ρ) (g i) = f i :=
            congrFun hgf i
          obtain ⟨t0, ht0a, ht0e⟩ := ih (g i) hgi
          refine ⟨t0, ?_, ht0e⟩
          rw [hg]
          exact holDivISet.vis (ov := ov) (i := i) ht0a
        · refine ⟨holDivVis (α := α) (ε := ε) (ρ := ρ) ov f, ?_, ?_⟩
          · rw [hg]
            exact holDivISet.ret _
          · exact holDivISet.vis (ov := ov) (i := i) hf
  exact hmain (holIflat itr) e h itr rfl

/-- HOL `iset_flat_2` (`itreeScript.sml:830-834`): a returned element of the
    flattened tree comes from a returned inner tree and its returned element.
    Proof length: HOL 1 line; Lean 11 proof lines (about 11x), because the
    induction hypothesis and flattening equations are used explicitly. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_flat_2" 830
  (total_function_inhabitants := [ρ])]
theorem holDivISet_flat_2 {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ))
    (t0 : HolDivItree α ε ρ) (e : ρ) :
    holDivISet itr t0 ∧ holDivISet t0 e →
      holDivISet (holIflat itr) e := by
  rintro ⟨h1, h2⟩
  revert h2
  induction h1 with
  | ret r =>
      intro h2
      rw [holIflat_ret]
      exact h2
  | @vis r f i ov hf ih =>
      intro h2
      rw [holIflat_vis]
      exact holDivISet.vis (ov := ov) (i := i) (ih h2)

/-- HOL `iset_flat` (`itreeScript.sml:836-840`): the returned elements of the
    flattened tree are exactly those reached through an inner tree. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_flat" 836
  (total_function_inhabitants := [ρ])]
theorem holDivISet_flat {α ε ρ : Type} [Nonempty ρ]
    (itr : HolDivItree α ε (HolDivItree α ε ρ)) (e : ρ) :
    holDivISet (holIflat itr) e ↔
      ∃ t0 : HolDivItree α ε ρ, holDivISet itr t0 ∧ holDivISet t0 e := by
  constructor
  · exact holDivISet_flat_1 itr e
  · rintro ⟨t0, ht0⟩
    exact holDivISet_flat_2 itr t0 e ht0

/-- HOL `iset_map_1` (`itreeScript.sml:842-846`): a mapped returned element
    comes from a returned element of the input tree. Proof length: HOL 1 line;
    Lean 27 proof lines (about 27x), because the generalized induction
    predicate, map constructor cases and preimage selection are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_map_1" 842
  (total_function_inhabitants := [γ, δ])]
theorem holDivISet_map_1 {α ε γ δ : Type} [Nonempty γ] [Nonempty δ]
    (itr : HolDivItree α ε γ) (x : δ) (f : γ → δ) :
    holDivISet (holImap (α := α) (ε := ε) (δ := γ) (γ := δ) f itr) x →
      ∃ y : γ, x = f y ∧ holDivISet itr y := by
  intro h
  have hmain : ∀ (a : HolDivItree α ε δ) (x : δ),
      holDivISet a x →
        ∀ itr : HolDivItree α ε γ,
          a = holImap (α := α) (ε := ε) (δ := γ) (γ := δ) f itr →
            ∃ y : γ, x = f y ∧ holDivISet itr y := by
    intro a x h
    induction h with
    | ret r =>
        intro itr ha
        obtain ⟨y, hy, hfy⟩ :=
          (holImap_eq_ret (α := α) (ε := ε) (δ := γ) (γ := δ)
            r f itr).mp ha
        refine ⟨y, hfy.symm, ?_⟩
        rw [hy]
        exact holDivISet.ret y
    | @vis r g i ov hf ih =>
        intro itr ha
        obtain ⟨hpre, hh, hhg⟩ :=
          (holImap_eq_vis (α := α) (ε := ε) (δ := γ) (γ := δ)
            ov g f itr).mp ha
        obtain ⟨y, hx, hy⟩ := ih (hpre i) (congrFun hhg i).symm
        refine ⟨y, hx, ?_⟩
        rw [hh]
        exact holDivISet.vis (ov := ov) (i := i) hy
  exact hmain (holImap (α := α) (ε := ε) (δ := γ) (γ := δ) f itr)
    x h itr rfl

/-- HOL `iset_map_2` (`itreeScript.sml:848-852`): mapping the tree maps every
    returned element. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_map_2" 848
  (total_function_inhabitants := [γ, δ])]
theorem holDivISet_map_2 {α ε γ δ : Type} [Nonempty γ] [Nonempty δ]
    (itr : HolDivItree α ε γ) (y : γ) (f : γ → δ) :
    holDivISet itr y →
      holDivISet (holImap (α := α) (ε := ε) (δ := γ) (γ := δ) f itr) (f y) := by
  intro h
  induction h with
  | ret r =>
      rw [holImap_ret]
      exact holDivISet.ret (f r)
  | @vis r g i ov hf ih =>
      rw [holImap_vis]
      exact holDivISet.vis (ov := ov) (i := i) ih

/-- HOL `iset_map` (`itreeScript.sml:854-858`): the returned element set of a
    mapped tree is the image of the original returned element set. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_map" 854
  (total_function_inhabitants := [δ, α])]
theorem holDivISet_map {α β γ δ : Type} [Nonempty δ] [Nonempty α]
    (f : δ → α) (itr : HolDivItree β γ δ) :
    holDivISet (holImap (α := β) (ε := γ) (δ := δ) (γ := α) f itr) =
      (fun x : α => ∃ y : δ, x = f y ∧ holDivISet itr y) := by
  funext x
  apply propext
  constructor
  · intro hx
    exact holDivISet_map_1 itr x f hx
  · rintro ⟨y, rfl, hy⟩
    exact holDivISet_map_2 itr y f hy

/-- HOL `at_path` (`itreeScript.sml:860-865`, `Inductive at_path`): a path of
    event/action steps reaches a returned element. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path" 860
  (total_function_inhabitants := [ρ])]
inductive holDivAtPath {α ε ρ : Type} [Nonempty ρ] :
    HolDivItree α ε ρ → List (ε × α) → ρ → Prop where
  | ret (e : ρ) :
      holDivAtPath (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) [] e
  | vis {e : ρ} {f : α → HolDivItree α ε ρ} {i : α} {ov : ε}
      {p : List (ε × α)} :
      holDivAtPath (f i) p e →
        holDivAtPath (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)
          ((ov, i) :: p) e

/-- HOL `at_path_rules` (`itreeScript.sml:860-865`): the two constructors of
    `at_path`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path_rules" 860
  (total_function_inhabitants := [ρ])]
theorem holDivAtPath_rules {α ε ρ : Type} [Nonempty ρ] :
    (∀ e : ρ,
      holDivAtPath (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) [] e) ∧
      ∀ (e : ρ) (f : α → HolDivItree α ε ρ) (i : α) (ov : ε)
        (p : List (ε × α)),
        holDivAtPath (f i) p e →
          holDivAtPath (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)
            ((ov, i) :: p) e :=
  ⟨fun e => holDivAtPath.ret e, fun _ _ _ _ _ h => holDivAtPath.vis h⟩

/-- HOL `at_path_ind` (`itreeScript.sml:860-865`): induction principle for
    `at_path`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path_ind" 860
  (total_function_inhabitants := [ρ])]
theorem holDivAtPath_ind {α ε ρ : Type} [Nonempty ρ]
    (at_path' : HolDivItree α ε ρ → List (ε × α) → ρ → Prop)
    (h : (∀ e : ρ,
      at_path' (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) [] e) ∧
      (∀ (e : ρ) (f : α → HolDivItree α ε ρ) (i : α) (ov : ε)
        (p : List (ε × α)),
        at_path' (f i) p e →
          at_path' (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)
            ((ov, i) :: p) e)) :
    ∀ (a0 : HolDivItree α ε ρ) (a1 : List (ε × α)) (a2 : ρ),
      holDivAtPath a0 a1 a2 → at_path' a0 a1 a2 := by
  intro a0 a1 a2 ha
  induction ha with
  | ret e => exact h.1 e
  | @vis e f i ov p hf ih => exact h.2 e f i ov p ih

/-- HOL `at_path_cases` (`itreeScript.sml:860-865`): the case
    characterization of `at_path`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path_cases" 860
  (total_function_inhabitants := [ρ])]
theorem holDivAtPath_cases {α ε ρ : Type} [Nonempty ρ]
    (a0 : HolDivItree α ε ρ) (a1 : List (ε × α)) (a2 : ρ) :
    holDivAtPath a0 a1 a2 ↔
      (a0 = holDivTreeRet (α := α) (ε := ε) (ρ := ρ) a2 ∧ a1 = []) ∨
      ∃ (f : α → HolDivItree α ε ρ) (i : α) (ov : ε)
        (p : List (ε × α)),
        a0 = holDivVis (α := α) (ε := ε) (ρ := ρ) ov f ∧
          a1 = (ov, i) :: p ∧ holDivAtPath (f i) p a2 := by
  constructor
  · intro h
    cases h with
    | ret e => exact Or.inl ⟨rfl, rfl⟩
    | vis hf => exact Or.inr ⟨_, _, _, _, rfl, rfl, hf⟩
  · rintro (⟨rfl, rfl⟩ | ⟨f, i, ov, p, rfl, rfl, hf⟩)
    · exact holDivAtPath.ret a2
    · exact holDivAtPath.vis hf

/-- HOL `at_path_thm` (`itreeScript.sml:867-873`): the constructor equations
    for `at_path`. Proof length: HOL 1 line; Lean 34 proof lines (about 34x),
    because the three conjuncts, constructor cases, injectivity and
    distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path_thm" 867
  (total_function_inhabitants := [ρ])]
theorem holDivAtPath_thm {α ε ρ : Type} [Nonempty ρ]
    (p : List (ε × α)) (e : ρ) (a : ρ) (ov : ε)
    (f : α → HolDivItree α ε ρ) :
    (holDivAtPath (α := α) (ε := ε) (ρ := ρ) holDivDiv p e ↔ False) ∧
    (holDivAtPath (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e) p a ↔
        p = [] ∧ a = e) ∧
    (holDivAtPath (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) p e ↔
      ∃ (i : α) (l : List (ε × α)),
        p = (ov, i) :: l ∧ holDivAtPath (f i) l e) := by
  constructor
  · constructor
    · intro h
      rcases (holDivAtPath_cases holDivDiv p e).mp h with
        ⟨hdiv, _⟩ | ⟨g, j, ov', l, hvis, _, _⟩
      · exact absurd hdiv.symm
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).1 e)
      · exact absurd hvis
          ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.2 g ov')
    · intro h
      exact False.elim h
  · constructor
    · constructor
      · intro h
        rcases (holDivAtPath_cases (holDivTreeRet e) p a).mp h with
          ⟨hret, hp⟩ | ⟨g, i, ov', l, hvis, _, _⟩
        · have hea : e = a := (holDivRet_inj e a).mp hret
          exact ⟨hp, hea.symm⟩
        · exact absurd hvis
            ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 e g ov')
      · rintro ⟨rfl, rfl⟩
        exact holDivAtPath.ret _
    · constructor
      · intro h
        rcases (holDivAtPath_cases (holDivVis ov f) p e).mp h with
          ⟨hret, _⟩ | ⟨g, i, ov', l, hvis, hp, hpath⟩
        · exact absurd hret.symm
            ((holDivItree_distinct (α := α) (ε := ε) (ρ := ρ)).2.1 e f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          subst g
          subst ov'
          exact ⟨i, l, hp, hpath⟩
      · rintro ⟨i, l, rfl, hpath⟩
        exact holDivAtPath.vis hpath

/-- HOL `at_path_implies_iset` (`itreeScript.sml:875-879`): reaching a
    returned element along a path implies that the tree returns it. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "at_path_implies_iset" 875
  (total_function_inhabitants := [ρ])]
theorem holDivAtPath_implies_iset {α ε ρ : Type} [Nonempty ρ]
    (itree : HolDivItree α ε ρ) (p : List (ε × α)) (e : ρ) :
    holDivAtPath itree p e → holDivISet itree e := by
  intro h
  induction h with
  | ret e => exact holDivISet.ret e
  | @vis e f i ov p hf ih =>
      exact holDivISet.vis (ov := ov) (i := i) ih

/-- HOL `iset_iff_exists_path` (`itreeScript.sml:881-886`): a returned
    element is reached by the tree exactly when some path reaches it. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iset_iff_exists_path" 881
  (total_function_inhabitants := [ρ])]
theorem holDivISet_iff_exists_path {α ε ρ : Type} [Nonempty ρ]
    (itree : HolDivItree α ε ρ) (e : ρ) :
    holDivISet itree e ↔ ∃ p : List (ε × α), holDivAtPath itree p e := by
  constructor
  · intro h
    induction h with
    | ret e => exact ⟨[], holDivAtPath.ret e⟩
    | @vis e f i ov hf ih =>
        obtain ⟨p, hp⟩ := ih
        exact ⟨(ov, i) :: p, holDivAtPath.vis hp⟩
  · rintro ⟨p, hp⟩
    exact holDivAtPath_implies_iset itree p e hp

/-- Flapjack infrastructure: the monotone rule functional whose greatest fixed
    point renders HOL's `CoInductive ievery` (`itreeScript.sml:888-895`). -/
def holIEveryFunctional {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool) :
    Set (HolDivItree α ε ρ) →o Set (HolDivItree α ε ρ) where
  toFun S :=
    {t | t = holDivDiv ∨
      (∃ e : ρ, t = holDivTreeRet e ∧ P e = true) ∨
      ∃ (f : α → HolDivItree α ε ρ) (ov : ε),
        t = holDivVis ov f ∧ ∀ iv : α, f iv ∈ S}
  monotone' R S hRS := by
    intro t ht
    rcases ht with h | ⟨e, he, hp⟩ | ⟨f, ov, hvis, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e, he, hp⟩)
    · exact Or.inr (Or.inr ⟨f, ov, hvis, fun iv => hRS (hrec iv)⟩)

/-- Flapjack infrastructure: the greatest fixed point of the `ievery` rule
    functional. -/
def HolDivIEverySet {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool) :
    Set (HolDivItree α ε ρ) :=
  (holIEveryFunctional P).gfp

/-- HOL `ievery` (`itreeScript.sml:888-895`, `CoInductive ievery`): every
    returned element satisfies `P`. The Bool-valued HOL relation is rendered as
    a Prop, as the greatest fixed point of its monotone rule functional. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery" 888
  (total_function_inhabitants := [ρ])]
def holDivIEvery {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool)
    (t : HolDivItree α ε ρ) : Prop :=
  t ∈ HolDivIEverySet P

/-- HOL `ievery_coind` (`itreeScript.sml:888-895`): coinduction principle for
    `ievery`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery_coind" 888
  (total_function_inhabitants := [ρ])]
theorem holDivIEvery_coind {α ε ρ : Type} [Nonempty ρ]
    (P : ρ → Bool) (ievery' : HolDivItree α ε ρ → Prop)
    (h : ∀ a0 : HolDivItree α ε ρ, ievery' a0 →
      a0 = holDivDiv ∨
      (∃ e : ρ, a0 = holDivTreeRet e ∧ P e = true) ∨
      ∃ (f : α → HolDivItree α ε ρ) (ov : ε),
        a0 = holDivVis ov f ∧ ∀ iv : α, ievery' (f iv)) :
    ∀ a0 : HolDivItree α ε ρ, ievery' a0 → holDivIEvery P a0 := by
  intro a0 ha0
  have hsub : {t | ievery' t} ≤ holIEveryFunctional P {t | ievery' t} := by
    intro t ht
    rcases h t ht with hdiv | ⟨e, hret, hp⟩ | ⟨f, ov, hvis, hrec⟩
    · exact Or.inl hdiv
    · exact Or.inr (Or.inl ⟨e, hret, hp⟩)
    · exact Or.inr (Or.inr ⟨f, ov, hvis, fun iv => hrec iv⟩)
  exact OrderHom.le_gfp (f := holIEveryFunctional P) hsub ha0

/-- HOL `ievery_cases` (`itreeScript.sml:888-895`): the case characterization
    of `ievery`. Proof length: HOL generated case principle (1 line); Lean 15
    proof lines (about 15x), because the greatest-fixed-point unfolding and
    both directions are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery_cases" 888
  (total_function_inhabitants := [ρ])]
theorem holDivIEvery_cases {α ε ρ : Type} [Nonempty ρ]
    (P : ρ → Bool) (a0 : HolDivItree α ε ρ) :
    holDivIEvery P a0 ↔
      a0 = holDivDiv ∨
      (∃ e : ρ, a0 = holDivTreeRet e ∧ P e = true) ∨
      ∃ (f : α → HolDivItree α ε ρ) (ov : ε),
        a0 = holDivVis ov f ∧ ∀ iv : α, holDivIEvery P (f iv) := by
  constructor
  · intro h
    unfold holDivIEvery HolDivIEverySet at h
    rw [← OrderHom.map_gfp] at h
    rcases h with hdiv | ⟨e, hret, hp⟩ | ⟨f, ov, hvis, hrec⟩
    · exact Or.inl hdiv
    · exact Or.inr (Or.inl ⟨e, hret, hp⟩)
    · exact Or.inr (Or.inr ⟨f, ov, hvis, fun iv => hrec iv⟩)
  · intro h
    unfold holDivIEvery HolDivIEverySet
    rw [← OrderHom.map_gfp]
    rcases h with hdiv | ⟨e, hret, hp⟩ | ⟨f, ov, hvis, hrec⟩
    · exact Or.inl hdiv
    · exact Or.inr (Or.inl ⟨e, hret, hp⟩)
    · exact Or.inr (Or.inr ⟨f, ov, hvis, fun iv => hrec iv⟩)

/-- HOL `ievery_rules` (`itreeScript.sml:888-895`): the three rules of
    `ievery`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery_rules" 888
  (total_function_inhabitants := [ρ])]
theorem holDivIEvery_rules {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool) :
    holDivIEvery (α := α) (ε := ε) (ρ := ρ) P
        (holDivDiv (α := α) (ε := ε) (ρ := ρ)) ∧
      (∀ e : ρ, P e = true →
        holDivIEvery (α := α) (ε := ε) (ρ := ρ) P
          (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)) ∧
      ∀ (f : α → HolDivItree α ε ρ) (ov : ε),
        (∀ iv : α, holDivIEvery (α := α) (ε := ε) (ρ := ρ) P (f iv)) →
          holDivIEvery (α := α) (ε := ε) (ρ := ρ) P
            (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (holDivIEvery_cases P holDivDiv).mpr (Or.inl rfl)
  · intro e hp
    exact (holDivIEvery_cases P (holDivTreeRet e)).mpr
      (Or.inr (Or.inl ⟨e, rfl, hp⟩))
  · intro f ov h
    exact (holDivIEvery_cases P (holDivVis ov f)).mpr
      (Or.inr (Or.inr ⟨f, ov, rfl, h⟩))

/-- HOL `ievery_thm` (`itreeScript.sml:897-903`): the constructor equations
    for `ievery`. Proof length: HOL 1 line; Lean 36 proof lines (about 36x),
    because the three conjuncts, constructor cases, injectivity and
    distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery_thm" 897
  (total_function_inhabitants := [ρ])]
theorem holDivIEvery_thm {ρ β γ δ ε ζ η : Type} [Nonempty ρ]
    (P : ρ → Bool) (e : ρ) (ov : η) (f : ζ → HolDivItree ζ η ρ) :
    (holDivIEvery (α := β) (ε := γ) (ρ := ρ) P
        (holDivDiv (α := β) (ε := γ) (ρ := ρ)) ↔ True) ∧
    (holDivIEvery (α := δ) (ε := ε) (ρ := ρ) P
        (holDivTreeRet (α := δ) (ε := ε) (ρ := ρ) e) ↔ P e = true) ∧
    (holDivIEvery (α := ζ) (ε := η) (ρ := ρ) P
        (holDivVis (α := ζ) (ε := η) (ρ := ρ) ov f) ↔
      ∀ iv : ζ, holDivIEvery (α := ζ) (ε := η) (ρ := ρ) P (f iv)) := by
  constructor
  · constructor
    · intro h
      trivial
    · intro _
      exact (holDivIEvery_cases P holDivDiv).mpr (Or.inl rfl)
  · constructor
    · constructor
      · intro h
        rcases (holDivIEvery_cases P (holDivTreeRet e)).mp h with
          hdiv | ⟨e', he, hp⟩ | ⟨g, ov', hvis, _⟩
        · exact absurd hdiv
            ((holDivItree_distinct (α := δ) (ε := ε) (ρ := ρ)).1 e)
        · have hee : e = e' := (holDivRet_inj e e').mp he
          subst e'
          exact hp
        · exact absurd hvis
            ((holDivItree_distinct (α := δ) (ε := ε) (ρ := ρ)).2.1 e g ov')
      · intro hp
        exact (holDivIEvery_cases P (holDivTreeRet e)).mpr
          (Or.inr (Or.inl ⟨e, rfl, hp⟩))
    · constructor
      · intro h
        rcases (holDivIEvery_cases P (holDivVis ov f)).mp h with
          hdiv | ⟨e', he, _⟩ | ⟨g, ov', hvis, hrec⟩
        · exact absurd hdiv.symm
            ((holDivItree_distinct (α := ζ) (ε := η) (ρ := ρ)).2.2 f ov)
        · exact absurd he.symm
            ((holDivItree_distinct (α := ζ) (ε := η) (ρ := ρ)).2.1 e' f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          subst g
          subst ov'
          exact hrec
      · intro hrec
        exact (holDivIEvery_cases P (holDivVis ov f)).mpr
          (Or.inr (Or.inr ⟨f, ov, rfl, hrec⟩))

/-- HOL `iexists` (`itreeScript.sml:905-910`, `Inductive iexists`): some
    returned element satisfies `P`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists" 905
  (total_function_inhabitants := [ρ])]
inductive holDivIExists {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool) :
    HolDivItree α ε ρ → Prop where
  | ret {e : ρ} (hp : P e = true) :
      holDivIExists P (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)
  | vis {f : α → HolDivItree α ε ρ} {ov : ε} {iv : α}
      (hiv : holDivIExists P (f iv)) :
      holDivIExists P (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f)

/-- HOL `iexists_rules` (`itreeScript.sml:905-910`): the two constructors of
    `iexists`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists_rules" 905
  (total_function_inhabitants := [ρ])]
theorem holDivIExists_rules {α ε ρ : Type} [Nonempty ρ] (P : ρ → Bool) :
    (∀ e : ρ, P e = true →
      holDivIExists (α := α) (ε := ε) (ρ := ρ) P
        (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)) ∧
      ∀ (f : α → HolDivItree α ε ρ) (ov : ε),
        (∃ iv : α, holDivIExists (α := α) (ε := ε) (ρ := ρ) P (f iv)) →
          holDivIExists (α := α) (ε := ε) (ρ := ρ) P
            (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f) :=
  ⟨fun _ hp => holDivIExists.ret hp,
    fun _ _ ⟨iv, hiv⟩ => holDivIExists.vis (iv := iv) hiv⟩

/-- HOL `iexists_ind` (`itreeScript.sml:905-910`): induction principle for
    `iexists`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists_ind" 905
  (total_function_inhabitants := [ρ])]
theorem holDivIExists_ind {α ε ρ : Type} [Nonempty ρ]
    (P : ρ → Bool) (iexists' : HolDivItree α ε ρ → Prop)
    (h : (∀ e : ρ, P e = true →
      iexists' (holDivTreeRet (α := α) (ε := ε) (ρ := ρ) e)) ∧
      (∀ (f : α → HolDivItree α ε ρ) (ov : ε),
        (∃ iv : α, iexists' (f iv)) →
          iexists' (holDivVis (α := α) (ε := ε) (ρ := ρ) ov f))) :
    ∀ a0 : HolDivItree α ε ρ, holDivIExists P a0 → iexists' a0 := by
  intro a0 ha
  induction ha with
  | @ret e hp => exact h.1 e hp
  | @vis f ov iv hiv ih => exact h.2 f ov ⟨iv, ih⟩

/-- HOL `iexists_cases` (`itreeScript.sml:905-910`): the case
    characterization of `iexists`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists_cases" 905
  (total_function_inhabitants := [ρ])]
theorem holDivIExists_cases {α ε ρ : Type} [Nonempty ρ]
    (P : ρ → Bool) (a0 : HolDivItree α ε ρ) :
    holDivIExists P a0 ↔
      (∃ e : ρ, a0 = holDivTreeRet e ∧ P e = true) ∨
      ∃ (f : α → HolDivItree α ε ρ) (ov : ε),
        a0 = holDivVis ov f ∧ ∃ iv : α, holDivIExists P (f iv) := by
  constructor
  · intro h
    cases h with
    | @ret e hp => exact Or.inl ⟨e, rfl, hp⟩
    | @vis f ov iv hiv =>
        exact Or.inr ⟨f, ov, rfl, iv, hiv⟩
  · rintro (⟨e, rfl, hp⟩ | ⟨f, ov, rfl, iv, hiv⟩)
    · exact holDivIExists.ret hp
    · exact holDivIExists.vis (iv := iv) hiv

/-- HOL `iexists_thm` (`itreeScript.sml:912-918`): the constructor equations
    for `iexists`. Proof length: HOL 1 line; Lean 37 proof lines (about 37x),
    because the three conjuncts, constructor cases, injectivity and
    distinctness are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists_thm" 912
  (total_function_inhabitants := [ρ])]
theorem holDivIExists_thm {ρ β γ δ ε ζ η : Type} [Nonempty ρ]
    (P : ρ → Bool) (e : ρ) (ov : η) (f : ζ → HolDivItree ζ η ρ) :
    (holDivIExists (α := β) (ε := γ) (ρ := ρ) P
        (holDivDiv (α := β) (ε := γ) (ρ := ρ)) ↔ False) ∧
    (holDivIExists (α := δ) (ε := ε) (ρ := ρ) P
        (holDivTreeRet (α := δ) (ε := ε) (ρ := ρ) e) ↔ P e = true) ∧
    (holDivIExists (α := ζ) (ε := η) (ρ := ρ) P
        (holDivVis (α := ζ) (ε := η) (ρ := ρ) ov f) ↔
      ∃ iv : ζ, holDivIExists (α := ζ) (ε := η) (ρ := ρ) P (f iv)) := by
  constructor
  · constructor
    · intro h
      rcases (holDivIExists_cases P holDivDiv).mp h with
        ⟨e, hdiv, _⟩ | ⟨g, ov', hvis, _, _⟩
      · exact absurd hdiv.symm
          ((holDivItree_distinct (α := β) (ε := γ) (ρ := ρ)).1 e)
      · exact absurd hvis
          ((holDivItree_distinct (α := β) (ε := γ) (ρ := ρ)).2.2 g ov')
    · intro h
      exact False.elim h
  · constructor
    · constructor
      · intro h
        rcases (holDivIExists_cases P (holDivTreeRet e)).mp h with
          ⟨e', he, hp⟩ | ⟨g, ov', hvis, _, _⟩
        · have hee : e = e' := (holDivRet_inj e e').mp he
          subst e'
          exact hp
        · exact absurd hvis
            ((holDivItree_distinct (α := δ) (ε := ε) (ρ := ρ)).2.1 e g ov')
      · intro hp
        exact (holDivIExists_cases P (holDivTreeRet e)).mpr
          (Or.inl ⟨e, rfl, hp⟩)
    · constructor
      · intro h
        rcases (holDivIExists_cases P (holDivVis ov f)).mp h with
          ⟨e', he, _⟩ | ⟨g, ov', hvis, iv, hiv⟩
        · exact absurd he.symm
            ((holDivItree_distinct (α := ζ) (ε := η) (ρ := ρ)).2.1 e' f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          subst g
          subst ov'
          exact ⟨iv, hiv⟩
      · rintro ⟨iv, hiv⟩
        exact (holDivIExists_cases P (holDivVis ov f)).mpr
          (Or.inr ⟨f, ov, rfl, iv, hiv⟩)

/-- HOL `not_ievery_exists` (`itreeScript.sml:920-927`): not every element
    satisfies `P` exactly when some element satisfies the negation. Proof
    length: HOL 4 lines; Lean 48 proof lines (about 12x), because the
    coinduction companion and constructor cases are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "not_ievery_exists" 920
  (total_function_inhabitants := [α])]
theorem holDivNotIEveryIExists {α β γ : Type} [Nonempty α]
    (P : α → Bool) (itr : HolDivItree β γ α) :
    ¬ holDivIEvery (α := β) (ε := γ) (ρ := α) P itr ↔
      holDivIExists (α := β) (ε := γ) (ρ := α)
        (fun x : α => !(P x)) itr := by
  constructor
  · intro hnotI
    by_contra hnotEx
    have hievery : holDivIEvery (α := β) (ε := γ) (ρ := α) P itr := by
      refine holDivIEvery_coind (α := β) (ε := γ) (ρ := α)
        (P := P)
        (ievery' := fun t : HolDivItree β γ α =>
          ¬ holDivIExists (α := β) (ε := γ) (ρ := α)
            (fun x : α => !(P x)) t) ?_ itr hnotEx
      intro a0 ha0
      rcases holDivItree_cases a0 with ⟨e, rfl⟩ | rfl | ⟨ov, f, rfl⟩
      · by_cases hp : P e = true
        · exact Or.inr (Or.inl ⟨e, rfl, hp⟩)
        · have hq : (fun x : α => !(P x)) e = true := by
            cases hpe : P e with
            | false => simp_all
            | true => simp_all
          exact absurd (holDivIExists.ret (α := β) (ε := γ) (ρ := α)
            (P := fun x : α => !(P x)) hq) ha0
      · exact Or.inl rfl
      · refine Or.inr (Or.inr ⟨f, ov, rfl, fun iv hiv => ha0 ?_⟩)
        exact holDivIExists.vis (ov := ov) (iv := iv) hiv
    exact hnotI hievery
  · intro hEx
    induction hEx with
    | @ret e hq =>
        intro hI
        have hpfalse : P e ≠ true := by
          intro hp
          rw [hp] at hq
          simp at hq
        rcases (holDivIEvery_cases P (holDivTreeRet e)).mp hI with
          hdiv | ⟨e', he, hp⟩ | ⟨g, ov', hvis, _⟩
        · exact absurd hdiv (holDivItree_distinct.1 e)
        · have hee : e = e' := (holDivRet_inj e e').mp he
          subst e'
          exact hpfalse hp
        · exact absurd hvis (holDivItree_distinct.2.1 e g ov')
    | @vis f ov iv hiv ih =>
        intro hI
        rcases (holDivIEvery_cases P (holDivVis ov f)).mp hI with
          hdiv | ⟨e', he, _⟩ | ⟨g, ov', hvis, hrec⟩
        · exact absurd hdiv.symm (holDivItree_distinct.2.2 f ov)
        · exact absurd he.symm (holDivItree_distinct.2.1 e' f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          subst g
          subst ov'
          exact ih (hrec iv)

/-- HOL `ievery_set` (`itreeScript.sml:929-936`): `ievery P` holds exactly
    when every returned element satisfies `P`. Proof length: HOL 4 lines; Lean
    33 proof lines (about 8.25x), because the induction and coinduction
    constructor cases are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "ievery_set" 929
  (total_function_inhabitants := [γ])]
theorem holDivIEvery_set {α β γ : Type} [Nonempty γ]
    (itr : HolDivItree α β γ) (P : γ → Bool) :
    holDivIEvery (α := α) (ε := β) (ρ := γ) P itr ↔
      ∀ rv : γ, holDivISet itr rv → P rv = true := by
  constructor
  · intro hI rv hset
    revert hI
    induction hset with
    | ret e =>
        intro hI
        rcases (holDivIEvery_cases P (holDivTreeRet e)).mp hI with
          hdiv | ⟨e', he, hp⟩ | ⟨g, ov, hvis, _⟩
        · exact absurd hdiv (holDivItree_distinct.1 e)
        · have hee : e = e' := (holDivRet_inj e e').mp he
          subst e'
          exact hp
        · exact absurd hvis (holDivItree_distinct.2.1 e g ov)
    | @vis e f i ov hf ih =>
        intro hI
        rcases (holDivIEvery_cases P (holDivVis ov f)).mp hI with
          hdiv | ⟨e', he, _⟩ | ⟨g, ov', hvis, hrec⟩
        · exact absurd hdiv.symm (holDivItree_distinct.2.2 f ov)
        · exact absurd he.symm (holDivItree_distinct.2.1 e' f ov)
        · obtain ⟨_, hfg⟩ := (holDivVis_inj ov f ov' g).mp hvis
          subst g
          subst ov'
          exact ih (hrec i)
  · intro hpred
    refine holDivIEvery_coind (α := α) (ε := β) (ρ := γ)
      (P := P) (ievery' := fun t : HolDivItree α β γ =>
        ∀ rv : γ, holDivISet t rv → P rv = true) ?_ itr hpred
    intro a0 hset
    rcases holDivItree_cases a0 with ⟨e, rfl⟩ | rfl | ⟨ov, f, rfl⟩
    · exact Or.inr (Or.inl ⟨e, rfl, hset e (holDivISet.ret e)⟩)
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨f, ov, rfl, fun iv rv hsub => hset rv ?_⟩)
      exact holDivISet.vis (ov := ov) (i := iv) hsub

/-- HOL `iexists_set` (`itreeScript.sml:938-939`): some returned element
    satisfies `P` exactly when the tree returns such an element. Proof length:
    HOL 1 derived line; Lean 16 proof lines (about 16x), because the two
    inductions over the relation and membership are explicit. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "iexists_set" 938
  (total_function_inhabitants := [α])]
theorem holDivIExists_set {α β γ : Type} [Nonempty α]
    (P : α → Bool) (itr : HolDivItree β γ α) :
    holDivIExists (α := β) (ε := γ) (ρ := α) P itr ↔
      ∃ x : α, holDivISet itr x ∧ P x = true := by
  constructor
  · intro h
    induction h with
    | @ret e hp => exact ⟨e, holDivISet.ret e, hp⟩
    | @vis f ov iv hiv ih =>
        obtain ⟨x, hset, hp⟩ := ih
        exact ⟨x, holDivISet.vis (ov := ov) (i := iv) hset, hp⟩
  · rintro ⟨x, hset, hp⟩
    revert hp
    induction hset with
    | ret e =>
        intro hp
        exact holDivIExists.ret hp
    | @vis e f i ov hf ih =>
        intro hp
        exact holDivIExists.vis (ov := ov) (iv := i) (ih hp)

end Flapjack
