module

public import Flapjack.HolRef
public import Flapjack.HolArb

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

theorem holDivRetRep_ok {α ε ρ : Type} [Nonempty ρ] (x : ρ) :
    HolDivItreeRepOk (holDivRetRep (α := α) (ε := ε) x) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons _ _ => rfl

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

theorem holDivVisRep_ok {α ε ρ : Type} [Nonempty ρ] (e : ε)
    {g : α → List α → HolDivItreeEl ε ρ}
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
  ok := holDivVisRep_ok e (fun a => (g a).ok)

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
inductive HolDivItreeNext (α ε ρ seed : Type) where
  | ret (r : ρ)
  | div
  | vis (e : ε) (g : α → seed)

/-- Flapjack bisimulation principle for `HolDivItree`, used by the untau
    proofs. HOL's `itree_bisimulation` (`itreeScript.sml:520-538`) has the same
    clauses plus a vacuous unused existential binder `b : δ`, omitted here. -/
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

end Flapjack
