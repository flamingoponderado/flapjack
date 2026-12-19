module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL `itreeScript` (the Div-carrying, Tau-free interaction tree)

Carrier rendering of HOL `HOL/src/coalgebras/itreeScript.sml`'s `itree`, a
`new_type_definition` over `itree_rep = 'a list -> (ε, ρ) itree_el` restricted
by `path_ok` and `itree_rep_ok`.  `HolDivItree` stores that same path function
together with its invariants.  HOL writes `Return ARB` on bad paths; the Lean
rendering uses the internal `HolDivItreeEl.invalid` sentinel there, and `good`
records that the sentinel never leaks onto a `path_ok` path.  This is the same
path-function carrier construction as `Flapjack/Misc/Itree.lean`.
-/

namespace Flapjack

/-- HOL `itree_el` (`itreeScript.sml:39-41`): visible event, return, or stuck
    (root divergence).  `invalid` is the internal bad-path sentinel representing
    HOL's `Return ARB` on paths violating `path_ok`. -/
inductive HolDivItreeEl (ε ρ : Type) where
  | event (e : ε)
  | ret (r : ρ)
  | stuck
  | invalid

/-- HOL `path_ok` (`itreeScript.sml:46-52`): before every element of the path
    the observation must be an event (not stuck or a return; the `invalid`
    return sentinel is excluded too). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "path_ok_def" 46]
def holDivPathOk {α ε ρ : Type} (path : List α)
    (f : List α → HolDivItreeEl ε ρ) : Prop :=
  ∀ xs y ys, path = xs ++ y :: ys →
    f xs ≠ .stuck ∧ (∀ z, f xs ≠ .ret z) ∧ f xs ≠ .invalid

/-- HOL `itree_rep_ok` (`itreeScript.sml:54-58`): every bad path leads to the
    unspecified return (represented in Lean by `.invalid`). -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_rep_ok_def" 54]
def HolDivItreeRepOk {α ε ρ : Type}
    (f : List α → HolDivItreeEl ε ρ) : Prop :=
  ∀ path, ¬ holDivPathOk path f → f path = .invalid

/-- The bad-path sentinel never appears on a `path_ok` path. -/
def HolDivItreeGood {α ε ρ : Type}
    (f : List α → HolDivItreeEl ε ρ) : Prop :=
  ∀ path, holDivPathOk path f → f path ≠ .invalid

/-- HOL `itree` (`itreeScript.sml:66-72`, `new_type_definition`): a path
    function with the rep and good-path invariants. -/
structure HolDivItree (α ε ρ : Type) where
  rep : List α → HolDivItreeEl ε ρ
  ok : HolDivItreeRepOk rep
  good : HolDivItreeGood rep

theorem holDivItree_ext_rep {α ε ρ : Type} {t u : HolDivItree α ε ρ}
    (h : t.rep = u.rep) : t = u := by
  cases t with
  | mk rep ok good =>
    cases u with
    | mk rep' ok' good' =>
      exact (HolDivItree.mk.injEq rep ok good rep' ok' good').mpr
        (by simpa using h)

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

private theorem event_not_invalid {ε ρ : Type} (e : ε) :
    (HolDivItreeEl.event e : HolDivItreeEl ε ρ) ≠ .invalid := by
  intro h
  cases h

private theorem stuck_not_event {ε ρ : Type} (e : ε) :
    (HolDivItreeEl.stuck : HolDivItreeEl ε ρ) ≠ .event e := by
  intro h
  cases h

private theorem invalid_not_event {ε ρ : Type} (e : ε) :
    (HolDivItreeEl.invalid : HolDivItreeEl ε ρ) ≠ .event e := by
  intro h
  cases h

private theorem ret_not_event {ε ρ : Type} (r : ρ) (e : ε) :
    (HolDivItreeEl.ret r : HolDivItreeEl ε ρ) ≠ .event e := by
  intro h
  cases h

/-- HOL `Ret_rep` (`itreeScript.sml:102-105`): root `Return x`, bad paths to
    the `.invalid` sentinel. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_rep_def" 102]
def holDivRetRep {α ε ρ : Type} (x : ρ) : List α → HolDivItreeEl ε ρ
  | [] => .ret x
  | _ :: _ => .invalid

/-- HOL `Div_rep` (`itreeScript.sml:107-110`): root `Stuck`, bad paths to
    the `.invalid` sentinel. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Div_rep_def" 107]
def holDivDivRep {α ε ρ : Type} : List α → HolDivItreeEl ε ρ
  | [] => .stuck
  | _ :: _ => .invalid

/-- HOL `Vis_rep` (`itreeScript.sml:112-117`): root `Event e`, continuation
    `g a` at `a :: rest`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_rep_def" 112]
def holDivVisRep {α ε ρ : Type} (e : ε)
    (g : α → List α → HolDivItreeEl ε ρ) :
    List α → HolDivItreeEl ε ρ
  | [] => .event e
  | a :: rest => g a rest

theorem holDivRetRep_ok {α ε ρ : Type} (x : ρ) :
    HolDivItreeRepOk (holDivRetRep (α := α) (ε := ε) x) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons _ _ => rfl

theorem holDivRetRep_good {α ε ρ : Type} (x : ρ) :
    HolDivItreeGood (holDivRetRep (α := α) (ε := ε) x) := by
  intro path hok hcontra
  cases path with
  | nil =>
      have h : (HolDivItreeEl.ret x : HolDivItreeEl ε ρ) = .invalid := hcontra
      cases h
  | cons y rest =>
      have h := hok [] y rest rfl
      exact (h.2.1 x) rfl

theorem holDivDivRep_ok {α ε ρ : Type} :
    HolDivItreeRepOk (holDivDivRep (α := α) (ε := ε) (ρ := ρ)) := by
  intro path hbad
  cases path with
  | nil => exact False.elim (hbad (holDivPathOk_nil _))
  | cons _ _ => rfl

theorem holDivDivRep_good {α ε ρ : Type} :
    HolDivItreeGood (holDivDivRep (α := α) (ε := ε) (ρ := ρ)) := by
  intro path hok hcontra
  cases path with
  | nil =>
      have h : (HolDivItreeEl.stuck : HolDivItreeEl ε ρ) = .invalid := hcontra
      cases h
  | cons y rest =>
      have h := hok [] y rest rfl
      exact (h.1) rfl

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
        exact ⟨event_not_stuck e, fun z => event_not_ret e z,
          event_not_invalid e⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with haz hrest
        subst haz
        subst hrest
        have hz := h zs y ys rfl
        simpa only [holDivVisRep] using hz

theorem holDivVisRep_ok {α ε ρ : Type} (e : ε)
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

theorem holDivVisRep_good {α ε ρ : Type} (e : ε)
    {g : α → List α → HolDivItreeEl ε ρ}
    (hg : ∀ a, HolDivItreeGood (g a)) :
    HolDivItreeGood (holDivVisRep e g) := by
  intro path hok
  cases path with
  | nil =>
      change (HolDivItreeEl.event e : HolDivItreeEl ε ρ) ≠ .invalid
      intro h
      cases h
  | cons a rest =>
      have hokRest : holDivPathOk rest (g a) :=
        (holDivPathOk_vis_cons e g a rest).mp hok
      have h := hg a rest hokRest
      simpa only [holDivVisRep] using h

/-- HOL `Ret` (`itreeScript.sml:119-121`): the return constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_def" 119]
def holDivTreeRet {α ε ρ : Type} (x : ρ) : HolDivItree α ε ρ where
  rep := holDivRetRep x
  ok := holDivRetRep_ok x
  good := holDivRetRep_good x

/-- HOL `Div` (`itreeScript.sml:123-125`): the silent-divergence constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Div_def" 123]
def holDivDiv {α ε ρ : Type} : HolDivItree α ε ρ where
  rep := holDivDivRep
  ok := holDivDivRep_ok
  good := holDivDivRep_good

/-- HOL `Vis` (`itreeScript.sml:127-129`): the visible-event constructor. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_def" 127]
def holDivVis {α ε ρ : Type} (e : ε)
    (g : α → HolDivItree α ε ρ) : HolDivItree α ε ρ where
  rep := holDivVisRep e (fun a => (g a).rep)
  ok := holDivVisRep_ok e (fun a => (g a).ok)
  good := holDivVisRep_good e (fun a => (g a).good)

@[simp] theorem holDivRet_rep_nil {α ε ρ : Type} (x : ρ) :
    (holDivTreeRet (α := α) (ε := ε) x).rep [] = .ret x := rfl

@[simp] theorem holDivRet_rep_cons {α ε ρ : Type} (x : ρ) (a : α)
    (rest : List α) :
    (holDivTreeRet (α := α) (ε := ε) x).rep (a :: rest) = .invalid := rfl

@[simp] theorem holDivDiv_rep_nil {α ε ρ : Type} :
    (holDivDiv (α := α) (ε := ε) (ρ := ρ)).rep [] = .stuck := rfl

@[simp] theorem holDivDiv_rep_cons {α ε ρ : Type} (a : α) (rest : List α) :
    (holDivDiv (α := α) (ε := ε) (ρ := ρ)).rep (a :: rest) = .invalid := rfl

@[simp] theorem holDivVis_rep_nil {α ε ρ : Type} (e : ε)
    (g : α → HolDivItree α ε ρ) :
    (holDivVis e g).rep [] = .event e := rfl

@[simp] theorem holDivVis_rep_cons {α ε ρ : Type} (e : ε)
    (g : α → HolDivItree α ε ρ) (a : α) (rest : List α) :
    (holDivVis e g).rep (a :: rest) = (g a).rep rest := rfl

/-- HOL `itree_11` (`itreeScript.sml:203`): `Ret` and `Vis` are injective. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_11"]
theorem holDivItree_11 {α ε ρ : Type} :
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
@[hol "HOL/src/coalgebras/itreeScript.sml" "Ret_11" 173]
theorem holDivRet_inj {α ε ρ : Type} (x y : ρ) :
    (holDivTreeRet x : HolDivItree α ε ρ) = holDivTreeRet y ↔ x = y :=
  (holDivItree_11 (α := α) (ε := ε) (ρ := ρ)).1 x y

/-- HOL `Vis_11` (`itreeScript.sml:191-201`): `Vis` is injective in the event
    and continuation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "Vis_11" 191]
theorem holDivVis_inj {α ε ρ : Type} (x : ε)
    (f : α → HolDivItree α ε ρ) (y : ε)
    (g : α → HolDivItree α ε ρ) :
    (holDivVis x f : HolDivItree α ε ρ) = holDivVis y g ↔ x = y ∧ f = g :=
  (holDivItree_11 (α := α) (ε := ε) (ρ := ρ)).2 x f y g

/-- HOL `itree_distinct` (`itreeScript.sml:222`): the three constructors are
    pairwise distinct. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_distinct" 222]
theorem holDivItree_distinct {α ε ρ : Type} :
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

private theorem holDivPathOk_cons_eq {α ε ρ : Type}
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
        exact ⟨event_not_stuck e, fun z => event_not_ret e z,
          event_not_invalid e⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with haz hrest
        subst haz
        subst hrest
        exact h zs y ys rfl

theorem holDivTail_ok {α ε ρ : Type} (t : HolDivItree α ε ρ)
    (a : α) (e : ε) (hroot : t.rep [] = .event e) :
    HolDivItreeRepOk (fun p => t.rep (a :: p)) := by
  intro p hp
  have hbad : ¬ holDivPathOk (a :: p) t.rep := by
    intro h
    exact hp ((holDivPathOk_cons_eq hroot p).mp h)
  exact t.ok (a :: p) hbad

theorem holDivTail_good {α ε ρ : Type} (t : HolDivItree α ε ρ)
    (a : α) (e : ε) (hroot : t.rep [] = .event e) :
    HolDivItreeGood (fun p => t.rep (a :: p)) := by
  intro p hp
  exact t.good (a :: p) ((holDivPathOk_cons_eq hroot p).mpr hp)

def holDivTail {α ε ρ : Type} (t : HolDivItree α ε ρ)
    (a : α) (e : ε) (hroot : t.rep [] = .event e) :
    HolDivItree α ε ρ where
  rep := fun p => t.rep (a :: p)
  ok := holDivTail_ok t a e hroot
  good := holDivTail_good t a e hroot

/-- HOL `itree_cases` (`itreeScript.sml:262-277`): every tree is a `Ret`, a
    `Div` or a `Vis`. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_cases" 262]
theorem holDivItree_cases {α ε ρ : Type} (t : HolDivItree α ε ρ) :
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
            exact h.2.1 x rfl
          exact t.ok (y :: rest) hbad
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
          exact t.ok (y :: rest) hbad
  | event a =>
      right
      right
      refine ⟨a, fun b => holDivTail t b a hrep, holDivItree_ext_rep ?_⟩
      funext path
      cases path with
      | nil => exact hrep
      | cons b rest => rfl
  | invalid =>
      have hgood := t.good [] (holDivPathOk_nil t.rep)
      rw [hrep] at hgood
      exact False.elim (hgood rfl)

/-- HOL `itree_CASE` (`itreeScript.sml:282-288`): case analysis at the root
    observation.  The unreachable `.invalid` branch is given `fDiv` so the
    definition is total on the carrier; `itree_cases` proves it cannot occur. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 282]
noncomputable def holDivCase {α ε ρ β : Type} (t : HolDivItree α ε ρ)
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) : β :=
  match h : t.rep [] with
  | .ret r => fRet r
  | .stuck => fDiv
  | .event e => fVis e (fun a => holDivTail t a e h)
  | .invalid => fDiv

private theorem holDivCase_ret {α ε ρ β : Type} (r : ρ)
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) :
    holDivCase (holDivTreeRet r) fRet fDiv fVis = fRet r := by
  simp only [holDivCase, holDivRet_rep_nil]

private theorem holDivCase_div {α ε ρ β : Type}
    (fRet : ρ → β) (fDiv : β)
    (fVis : ε → (α → HolDivItree α ε ρ) → β) :
    holDivCase (holDivDiv (α := α) (ε := ε) (ρ := ρ)) fRet fDiv fVis = fDiv := by
  simp only [holDivCase, holDivDiv_rep_nil]

private theorem holDivCase_vis {α ε ρ β : Type} (a : ε)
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
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE" 290]
theorem holDivCase_ret_div_vis {α ε ρ β : Type} (r : ρ)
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
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_CASE_eq" 314]
theorem holDivCase_eq {α ε ρ β : Type} (t : HolDivItree α ε ρ)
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

/-- HOL `itree_unfold_err_path` (`itreeScript.sml:399-415`): the rep of the
    error-aware corecursion at a path; bad paths yield the `.invalid`
    sentinel standing for HOL's `Return ARB`. -/
def holDivUnfoldErrPath {α β ε ρ seed : Type}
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
      | .ret _ => .invalid
      | .div => .invalid
      | .vis e g =>
          match n with
          | .inl x =>
              match rest with
              | [] => .ret (errF e x)
              | _ :: _ => .invalid
          | .inr y =>
              if rel e y then
                holDivUnfoldErrPath f (rel, errF, err0) (g y) rest
              else
                match rest with
                | [] => .ret (err0 e)
                | _ :: _ => .invalid

open Classical in
/-- HOL `itree_unfold_err_path` (`itreeScript.sml:399-415`): the error-aware
    corecursion rep at a path. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err_path_def" 399]
theorem holDivUnfoldErrPath_def {α β ε ρ seed : Type}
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
      | .ret _ => HolDivItreeEl.invalid
      | .div => HolDivItreeEl.invalid
      | .vis e g =>
          match n with
          | .inl x => if rest = [] then HolDivItreeEl.ret (errF e x)
              else HolDivItreeEl.invalid
          | .inr y =>
              if rel e y then
                holDivUnfoldErrPath f (rel, errF, err0) (g y) rest
              else if rest = [] then HolDivItreeEl.ret (err0 e)
              else HolDivItreeEl.invalid) := by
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

private theorem holDivPathOk_single_vis {α β ε ρ seed : Type}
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
      exact ⟨event_not_stuck e, fun z => event_not_ret e z,
        event_not_invalid e⟩
  | cons _ _ => simp at heq

private theorem not_holDivPathOk_cons_root_ret {α β ε ρ seed : Type}
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {f : seed → HolDivItreeNext β ε ρ seed}
    {s : seed} {r : ρ} (hf : f s = .ret r)
    (n : α ⊕ β) (rest : List (α ⊕ β)) :
    ¬ holDivPathOk (n :: rest)
      (holDivUnfoldErrPath f (rel, errF, err0) s) := by
  intro hok
  have h := hok [] n rest rfl
  have hroot : holDivUnfoldErrPath f (rel, errF, err0) s [] = .ret r := by
    simp [holDivUnfoldErrPath, hf]
  rw [hroot] at h
  exact h.2.1 r rfl

private theorem not_holDivPathOk_cons_root_div {α β ε ρ seed : Type}
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {f : seed → HolDivItreeNext β ε ρ seed} {s : seed}
    (hf : f s = .div) (n : α ⊕ β) (rest : List (α ⊕ β)) :
    ¬ holDivPathOk (n :: rest)
      (holDivUnfoldErrPath f (rel, errF, err0) s) := by
  intro hok
  have h := hok [] n rest rfl
  have hroot : holDivUnfoldErrPath f (rel, errF, err0) s [] = .stuck := by
    simp [holDivUnfoldErrPath, hf]
  rw [hroot] at h
  exact h.1 rfl

private theorem not_holDivPathOk_inl_cons_nonempty {α β ε ρ seed : Type}
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {f : seed → HolDivItreeNext β ε ρ seed} {s : seed}
    {e : ε} {g : β → seed} (hf : f s = .vis e g)
    (x : α) (z : α ⊕ β) (zs : List (α ⊕ β)) :
    ¬ holDivPathOk (.inl x :: z :: zs)
      (holDivUnfoldErrPath f (rel, errF, err0) s) := by
  intro hok
  have h := hok [.inl x] z zs rfl
  have hp : holDivUnfoldErrPath f (rel, errF, err0) s [.inl x] =
      .ret (errF e x) := by
    simp [holDivUnfoldErrPath, hf]
  rw [hp] at h
  exact h.2.1 (errF e x) rfl

private theorem not_holDivPathOk_inr_cons_nonrel {α β ε ρ seed : Type}
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    {f : seed → HolDivItreeNext β ε ρ seed} {s : seed}
    {e : ε} {g : β → seed} (hf : f s = .vis e g)
    {y : β} (hrel : rel e y = false) (z : α ⊕ β)
    (zs : List (α ⊕ β)) :
    ¬ holDivPathOk (.inr y :: z :: zs)
      (holDivUnfoldErrPath f (rel, errF, err0) s) := by
  intro hok
  have h := hok [.inr y] z zs rfl
  have hp : holDivUnfoldErrPath f (rel, errF, err0) s [.inr y] =
      .ret (err0 e) := by
    simp [holDivUnfoldErrPath, hf, hrel]
  rw [hp] at h
  exact h.2.1 (err0 e) rfl

private theorem holDivPathOk_inr_cons_iff {α β ε ρ seed : Type}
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
        exact ⟨event_not_stuck e, fun z => event_not_ret e z,
          event_not_invalid e⟩
    | cons z zs =>
        simp only [List.cons_append] at heq
        injection heq with hz hrest
        subst hz
        subst hrest
        have hz' := h zs yy ys rfl
        simpa [holDivUnfoldErrPath, hf, hrel] using hz'

theorem holDivUnfoldErrPath_ok {α β ε ρ seed : Type}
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

theorem holDivUnfoldErrPath_good {α β ε ρ seed : Type}
    (f : seed → HolDivItreeNext β ε ρ seed)
    (rel : ε → β → Bool) (errF : ε → α → ρ) (err0 : ε → ρ)
    (seed : seed) :
    HolDivItreeGood (holDivUnfoldErrPath f (rel, errF, err0) seed) := by
  intro path
  induction path generalizing seed with
  | nil =>
      intro _hok
      cases hf : f seed with
      | ret r => simp [holDivUnfoldErrPath, hf]
      | div => simp [holDivUnfoldErrPath, hf]
      | vis e g => simp [holDivUnfoldErrPath, hf]
  | cons n rest ih =>
      intro hok
      cases hf : f seed with
      | ret r =>
          exact False.elim (not_holDivPathOk_cons_root_ret rel errF err0 hf n rest hok)
      | div =>
          exact False.elim (not_holDivPathOk_cons_root_div rel errF err0 hf n rest hok)
      | vis e g =>
          cases n with
          | inl x =>
              cases rest with
              | nil =>
                  simp [holDivUnfoldErrPath, hf]
              | cons z zs =>
                  exact False.elim
                    (not_holDivPathOk_inl_cons_nonempty rel errF err0 hf x z zs hok)
          | inr y =>
              cases hrel : rel e y with
              | true =>
                  have hokRest : holDivPathOk rest
                      (holDivUnfoldErrPath f (rel, errF, err0) (g y)) :=
                    (holDivPathOk_inr_cons_iff f rel errF err0 hf hrel rest).mp hok
                  have hne := ih (g y) hokRest
                  simpa [holDivUnfoldErrPath, hf, hrel] using hne
              | false =>
                  cases rest with
                  | nil =>
                      simp [holDivUnfoldErrPath, hf, hrel]
                  | cons z zs =>
                      exact False.elim
                        (not_holDivPathOk_inr_cons_nonrel rel errF err0 hf
                          hrel z zs hok)

/-- HOL `itree_unfold_err` (`itreeScript.sml:417-420`): the error-aware
    corecursion. -/
def holDivUnfoldErr {α β ε ρ seed : Type}
    (f : seed → HolDivItreeNext β ε ρ seed) :
    ((ε → β → Bool) × (ε → α → ρ) × (ε → ρ)) → seed →
      HolDivItree (α ⊕ β) ε ρ
  | (rel, errF, err0), seed =>
      { rep := holDivUnfoldErrPath f (rel, errF, err0) seed
        ok := holDivUnfoldErrPath_ok f rel errF err0 seed
        good := holDivUnfoldErrPath_good f rel errF err0 seed }

open Classical in
/-- HOL `itree_unfold_err` (`itreeScript.sml:440-464`): the error-aware
    corecursion one-step equation. -/
@[hol "HOL/src/coalgebras/itreeScript.sml" "itree_unfold_err" 440]
theorem holDivUnfoldErr_eq {α β ε ρ seed : Type}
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
