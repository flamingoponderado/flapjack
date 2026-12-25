module

public import Flapjack.AltSemantics.BigStep
public import Flapjack.AltSemantics.SmallStep
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `determScript`: determinism of the relational big-step and small-step semantics

Counterpart of `cakeml/semantics/alt_semantics/proofs/determScript.sml`.
HOL's boolean relations and closures are rendered as `Prop`-valued relations,
`TC` as `Relation.TransGen` and `RTC` as `Relation.ReflTransGen`.
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- Flapjack helper: the operation-class relation is functional. -/
private theorem bigStepOpClass_unique {op : Op} {c1 c2 : OpClass}
    (h1 : BigStepOpClass op c1) (h2 : BigStepOpClass op c2) : c1 = c2 := by
  cases h1
  all_goals cases h2
  close_cases => simp_all

/-- HOL `Rerr_to_decl_step_result_def` (`determScript.sml:150-153`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "Rerr_to_decl_step_result_def" 150]
def rerrToDeclStepResult {σ : Type} : ErrorResult Value → DeclStepResult σ
  | .raise v => .draise v
  | .abort v => .dabort v

private theorem bigStepEvaluateDet {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
      (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ∀ (r2 : State σ × Result Value Value),
        BigStepEvaluate ck env s e r2 → r1 = r2 := by
  intro ck env s e r1 h
  apply BigStepEvaluate.rec
    (motive_1 := fun ck env s e r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluate ck env s e r2 → r = r2)
    (motive_2 := fun ck env s es r _ =>
      ∀ r2 : State σ × Result (List Value) Value,
        BigStepEvaluateList ck env s es r2 → r = r2)
    (motive_3 := fun ck env s v pes err_v r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluateMatch ck env s v pes err_v r2 → r = r2)
  all_goals first
    | assumption
    | (
        intros
        rename_i h2
        cases h2
        close_cases => grind [bigStepOpClass_unique])

private theorem bigStepEvaluateListDet {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (es : List AstHOL.Exp)
      (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ∀ (r2 : State σ × Result (List Value) Value),
        BigStepEvaluateList ck env s es r2 → r1 = r2 := by
  intro ck env s es r1 h
  apply BigStepEvaluateList.rec
    (motive_1 := fun ck env s e r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluate ck env s e r2 → r = r2)
    (motive_2 := fun ck env s es r _ =>
      ∀ r2 : State σ × Result (List Value) Value,
        BigStepEvaluateList ck env s es r2 → r = r2)
    (motive_3 := fun ck env s v pes err_v r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluateMatch ck env s v pes err_v r2 → r = r2)
  all_goals first
    | assumption
    | (
        intros
        rename_i h2
        cases h2
        close_cases => grind [bigStepOpClass_unique])

private theorem bigStepEvaluateMatchDet {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ∀ (r2 : State σ × Result Value Value),
        BigStepEvaluateMatch ck env s v pes err_v r2 → r1 = r2 := by
  intro ck env s v pes err_v r1 h
  apply BigStepEvaluateMatch.rec
    (motive_1 := fun ck env s e r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluate ck env s e r2 → r = r2)
    (motive_2 := fun ck env s es r _ =>
      ∀ r2 : State σ × Result (List Value) Value,
        BigStepEvaluateList ck env s es r2 → r = r2)
    (motive_3 := fun ck env s v pes err_v r _ =>
      ∀ r2 : State σ × Result Value Value,
        BigStepEvaluateMatch ck env s v pes err_v r2 → r = r2)
  all_goals first
    | assumption
    | (
        intros
        rename_i h2
        cases h2
        close_cases => grind [bigStepOpClass_unique])

/-- HOL `big_exp_determ` (`determScript.sml:15-43`).
    Proof-length note: HOL's proof is 14 lines; this port is about 4.1x that
    with the private `bigStepEvaluateDet`, `bigStepEvaluateListDet`,
    `bigStepEvaluateMatchDet` and `bigStepOpClass_unique` helpers counted
    (1 own line), because the three mutual determinism proofs share the
    operation-class uniqueness helper. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml" "big_exp_determ" 15]
theorem bigExpDeterm {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
        (r1 : State σ × Result Value Value),
      BigStepEvaluate ck env s e r1 →
      ∀ (r2 : State σ × Result Value Value),
        BigStepEvaluate ck env s e r2 → r1 = r2) ∧
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (es : List AstHOL.Exp)
        (r1 : State σ × Result (List Value) Value),
      BigStepEvaluateList ck env s es r1 →
      ∀ (r2 : State σ × Result (List Value) Value),
        BigStepEvaluateList ck env s es r2 → r1 = r2) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (r1 : State σ × Result Value Value),
      BigStepEvaluateMatch ck env s v pes err_v r1 →
      ∀ (r2 : State σ × Result Value Value),
        BigStepEvaluateMatch ck env s v pes err_v r2 → r1 = r2 :=
  ⟨bigStepEvaluateDet, bigStepEvaluateListDet, bigStepEvaluateMatchDet⟩

private theorem bigStepEvaluateDecDet {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (d : Dec)
      (r1 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env s d r1 →
      ∀ (r2 : State σ × Result (SemEnv Value) Value),
        BigStepEvaluateDec ck env s d r2 → r1 = r2 := by
  intro ck env s d r1 h
  apply BigStepEvaluateDec.rec
    (motive_1 := fun env s d r (_ : BigStepEvaluateDec ck env s d r) =>
      ∀ r2 : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec ck env s d r2 → r = r2)
    (motive_2 := fun env s ds r (_ : BigStepEvaluateDecs ck env s ds r) =>
      ∀ r2 : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs ck env s ds r2 → r = r2)
  all_goals first
    | assumption
    | (
        intros
        rename_i h2
        cases h2
        close_cases =>
          grind [bigStepOpClass_unique, bigStepEvaluateDet,
            bigStepEvaluateListDet, bigStepEvaluateMatchDet])

private theorem bigStepEvaluateDecsDet {σ : Type} :
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (ds : List Dec)
      (r1 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env s ds r1 →
      ∀ (r2 : State σ × Result (SemEnv Value) Value),
        BigStepEvaluateDecs ck env s ds r2 → r1 = r2 := by
  intro ck env s ds r1 h
  apply BigStepEvaluateDecs.rec
    (motive_1 := fun env s d r (_ : BigStepEvaluateDec ck env s d r) =>
      ∀ r2 : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec ck env s d r2 → r = r2)
    (motive_2 := fun env s ds r (_ : BigStepEvaluateDecs ck env s ds r) =>
      ∀ r2 : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs ck env s ds r2 → r = r2)
  all_goals first
    | assumption
    | (
        intros
        rename_i h2
        cases h2
        close_cases =>
          grind [bigStepOpClass_unique, bigStepEvaluateDet,
            bigStepEvaluateListDet, bigStepEvaluateMatchDet])

/-- HOL `decs_determ` (`determScript.sml:45-67`).
    Proof-length note: HOL's proof is 8 lines; this port is about 11.5x that
    with the private `bigStepEvaluateDecDet`, `bigStepEvaluateDecsDet`,
    `bigStepEvaluateDet`, `bigStepEvaluateListDet`,
    `bigStepEvaluateMatchDet` and `bigStepOpClass_unique` helpers counted
    (1 own line), because the declaration determinism proofs reuse the
    expression determinism and operation-class helpers. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml" "decs_determ" 45]
theorem decsDeterm {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (d : Dec)
        (r1 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env s d r1 →
      ∀ (r2 : State σ × Result (SemEnv Value) Value),
        BigStepEvaluateDec ck env s d r2 → r1 = r2) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (s : State σ) (ds : List Dec)
      (r1 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env s ds r1 →
      ∀ (r2 : State σ × Result (SemEnv Value) Value),
        BigStepEvaluateDecs ck env s ds r2 → r1 = r2 :=
  ⟨bigStepEvaluateDecDet, bigStepEvaluateDecsDet⟩

/-- HOL `TC_functional_confluence` (`determScript.sml:72-99`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "TC_functional_confluence" 72]
theorem tcFunctionalConfluence {α : Type} (R : α → α → Prop)
    (hdet : ∀ (a b1 b2 : α), R a b1 ∧ R a b2 → b1 = b2) :
    ∀ (a b1 b2 : α),
      Relation.TransGen R a b1 ∧ Relation.TransGen R a b2 →
        b1 = b2 ∨
          (Relation.TransGen R a b1 ∧ Relation.TransGen R b1 b2) ∨
          (Relation.TransGen R a b2 ∧ Relation.TransGen R b2 b1) := by
  intro a b1 b2 h
  obtain ⟨h1, h2⟩ := h
  refine Relation.TransGen.trans_induction_on
    (motive := fun {a b1} (_ : Relation.TransGen R a b1) =>
      ∀ b2 : α, Relation.TransGen R a b2 →
        b1 = b2 ∨
          (Relation.TransGen R a b1 ∧ Relation.TransGen R b1 b2) ∨
          (Relation.TransGen R a b2 ∧ Relation.TransGen R b2 b1))
    h1 ?_ ?_ b2 h2
  · intro a b1 step1 b2 h2
    rcases Relation.TransGen.head'_iff.mp h2 with ⟨c, step2, hrest⟩
    have hc : b1 = c := hdet a b1 c ⟨step1, step2⟩
    subst c
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrest with hEq | hTc
    · exact Or.inl hEq.symm
    · exact Or.inr (Or.inl ⟨Relation.TransGen.single step1, hTc⟩)
  · intro a b c h1a h1b ih1 ih2 b2 h2
    rcases ih1 b2 h2 with hEq | hbc | hcb
    · subst b
      exact Or.inr (Or.inr ⟨h2, h1b⟩)
    · rcases ih2 b2 hbc.2 with hEq | hcb2 | hb2c
      · exact Or.inl hEq
      · exact Or.inr (Or.inl ⟨Relation.TransGen.trans h1a h1b, hcb2.2⟩)
      · exact Or.inr (Or.inr ⟨h2, hb2c.2⟩)
    · exact Or.inr (Or.inr ⟨h2, Relation.TransGen.trans hcb.2 h1b⟩)

/-- HOL `TC_functional_deterministic` (`determScript.sml:101-110`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "TC_functional_deterministic" 101]
theorem tcFunctionalDeterministic {α : Type} (R : α → α → Prop)
    (hdet : ∀ (a b1 b2 : α), R a b1 ∧ R a b2 → b1 = b2) :
    ∀ (a b1 b2 : α),
      (Relation.TransGen R a b1 ∧ Relation.TransGen R a b2 ∧
        (∀ c : α, ¬ R b1 c) ∧ (∀ c : α, ¬ R b2 c)) →
      b1 = b2 := by
  intro a b1 b2 h
  rcases h with ⟨h1, h2, hn1, hn2⟩
  rcases tcFunctionalConfluence R hdet a b1 b2 ⟨h1, h2⟩ with hEq | h12 | h21
  · exact hEq
  · rcases Relation.TransGen.head'_iff.mp h12.2 with ⟨c, step, _⟩
    exact False.elim (hn1 c step)
  · rcases Relation.TransGen.head'_iff.mp h21.2 with ⟨c, step, _⟩
    exact False.elim (hn2 c step)

/-- HOL `RTC_functional_confluence` (`determScript.sml:112-122`).
    Proof-length note: HOL's proof is 3 lines, and this port is about 5x that,
    because Lean explicitly inverts both closures and splits the three
    confluence cases instead of using HOL's `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "RTC_functional_confluence" 112]
theorem rtcFunctionalConfluence {α : Type} (R : α → α → Prop)
    (hdet : ∀ (a b1 b2 : α), R a b1 ∧ R a b2 → b1 = b2) :
    ∀ (a b1 b2 : α),
      Relation.ReflTransGen R a b1 ∧ Relation.ReflTransGen R a b2 →
        (Relation.ReflTransGen R a b1 ∧ Relation.ReflTransGen R b1 b2) ∨
        (Relation.ReflTransGen R a b2 ∧ Relation.ReflTransGen R b2 b1) := by
  intro a b1 b2 h
  obtain ⟨h1, h2⟩ := h
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h1eq | h1tc
  · subst h1eq
    exact Or.inl ⟨Relation.ReflTransGen.refl, h2⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h2eq | h2tc
    · subst h2eq
      exact Or.inr ⟨Relation.ReflTransGen.refl,
        Relation.TransGen.to_reflTransGen h1tc⟩
    · rcases tcFunctionalConfluence R hdet a b1 b2 ⟨h1tc, h2tc⟩ with
        hEq | h12 | h21
      · subst hEq
        exact Or.inl ⟨h1, Relation.ReflTransGen.refl⟩
      · exact Or.inl ⟨h1, Relation.TransGen.to_reflTransGen h12.2⟩
      · exact Or.inr ⟨h2, Relation.TransGen.to_reflTransGen h21.2⟩

/-- HOL `RTC_functional_deterministic` (`determScript.sml:124-134`).
    Proof-length note: HOL's proof is 3 lines, and this port is about 4x that,
    because Lean explicitly splits both closures and the TC cases instead of
    rewriting with `RTC_CASES_TC` and `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "RTC_functional_deterministic" 124]
theorem rtcFunctionalDeterministic {α : Type} (R : α → α → Prop)
    (hdet : ∀ (a b1 b2 : α), R a b1 ∧ R a b2 → b1 = b2) :
    ∀ (a b1 b2 : α),
      (Relation.ReflTransGen R a b1 ∧ Relation.ReflTransGen R a b2 ∧
        (∀ c : α, ¬ R b1 c) ∧ (∀ c : α, ¬ R b2 c)) →
      b1 = b2 := by
  intro a b1 b2 h
  rcases h with ⟨h1, h2, hn1, hn2⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with h1eq | h1tc
  · subst h1eq
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h2eq | h2tc
    · exact h2eq.symm
    · rcases Relation.TransGen.head'_iff.mp h2tc with ⟨c, step, _⟩
      exact False.elim (hn1 c step)
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with h2eq | h2tc
    · subst h2eq
      rcases Relation.TransGen.head'_iff.mp h1tc with ⟨c, step, _⟩
      exact False.elim (hn2 c step)
    · exact tcFunctionalDeterministic R hdet a b1 b2 ⟨h1tc, h2tc, hn1, hn2⟩

/-- HOL `decl_step_reln_functional` (`determScript.sml:136-140`, `[local]`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "decl_step_reln_functional"]
theorem declStepRelnFunctional {σ : Type} (env : SemEnv Value)
    (a b1 b2 : SmallDeclState σ)
    (h : smallDeclStepReln env a b1 ∧ smallDeclStepReln env a b2) : b1 = b2 := by
  obtain ⟨h1, h2⟩ := h
  unfold smallDeclStepReln at h1 h2
  rw [h1] at h2
  injection h2

/-- HOL `RTC_decl_step_confl` (`determScript.sml:142-144`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "RTC_decl_step_confl" 142]
theorem rtcDeclStepConfl {σ : Type} :
    ∀ (env : SemEnv Value) (a b1 b2 : SmallDeclState σ),
      Relation.ReflTransGen (smallDeclStepReln env) a b1 ∧
        Relation.ReflTransGen (smallDeclStepReln env) a b2 →
          (Relation.ReflTransGen (smallDeclStepReln env) a b1 ∧
            Relation.ReflTransGen (smallDeclStepReln env) b1 b2) ∨
          (Relation.ReflTransGen (smallDeclStepReln env) a b2 ∧
            Relation.ReflTransGen (smallDeclStepReln env) b2 b1) := by
  intro env a b1 b2 h
  exact rtcFunctionalConfluence (smallDeclStepReln env)
    (declStepRelnFunctional env) a b1 b2 h

/-- HOL `RTC_decl_step_determ` (`determScript.sml:146-148`). -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "RTC_decl_step_determ" 146]
theorem rtcDeclStepDeterm {σ : Type} :
    ∀ (env : SemEnv Value) (a b1 b2 : SmallDeclState σ),
      (Relation.ReflTransGen (smallDeclStepReln env) a b1 ∧
        Relation.ReflTransGen (smallDeclStepReln env) a b2 ∧
        (∀ c : SmallDeclState σ, ¬ smallDeclStepReln env b1 c) ∧
        (∀ c : SmallDeclState σ, ¬ smallDeclStepReln env b2 c)) →
      b1 = b2 := by
  intro env a b1 b2 h
  exact rtcFunctionalDeterministic (smallDeclStepReln env)
    (declStepRelnFunctional env) a b1 b2 h

/-- HOL `small_eval_dec_def` (`determScript.sml:155-166`), the theorem
    characterising the small-step declaration evaluation.
    Proof-length note: HOL's proof is 3 lines, and this port is about 6x that,
    because Lean expands the product and error cases explicitly instead of
    using `EXISTS_PROD` and `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "small_eval_dec_def" 155]
theorem smallEvalDecDef {α β : Type} :
    (∀ (benv : SemEnv Value) (dst : SmallDeclState α) (st : State α)
        (e : SemEnv Value),
      smallEvalDec benv dst (st, .val e) ↔
        Relation.ReflTransGen (smallDeclStepReln benv) dst (st, .env e, [])) ∧
    ∀ (benv : SemEnv Value) (dst : SmallDeclState β) (st : State β)
      (err : ErrorResult Value),
      smallEvalDec benv dst (st, .err err) ↔
        ∃ dst' : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln benv) dst (st, dst') ∧
          smallDeclStep benv (st, dst') = rerrToDeclStepResult err := by
  constructor
  · intro benv dst st e
    rfl
  · intro benv dst st err
    cases err with
    | raise v =>
        constructor
        · rintro ⟨dev', dcs', hrtc, hstep⟩
          exact ⟨(dev', dcs'), hrtc, hstep⟩
        · rintro ⟨⟨dev', dcs'⟩, hrtc, hstep⟩
          exact ⟨dev', dcs', hrtc, hstep⟩
    | abort a =>
        constructor
        · rintro ⟨dev', dcs', hrtc, hstep⟩
          exact ⟨(dev', dcs'), hrtc, hstep⟩
        · rintro ⟨⟨dev', dcs'⟩, hrtc, hstep⟩
          exact ⟨dev', dcs', hrtc, hstep⟩

private theorem rerrToDeclStepResult_ne_dstep {σ : Type}
    (v : ErrorResult Value) (c : SmallDeclState σ) :
    rerrToDeclStepResult (σ := σ) v ≠ .dstep c := by
  cases v with
  | raise _ => simp [rerrToDeclStepResult]
  | abort _ => simp [rerrToDeclStepResult]

private theorem rerrToDeclStepResult_ne_ddone {σ : Type}
    (v : ErrorResult Value) :
    rerrToDeclStepResult (σ := σ) v ≠ .ddone := by
  cases v with
  | raise _ => simp [rerrToDeclStepResult]
  | abort _ => simp [rerrToDeclStepResult]

private theorem rerrToDeclStepResult_inj {σ : Type} {v1 v2 : ErrorResult Value}
    (h : rerrToDeclStepResult (σ := σ) v1 = rerrToDeclStepResult v2) :
    v1 = v2 := by
  cases v1 with
  | raise v1 =>
      cases v2 with
      | raise v2 =>
          simp only [rerrToDeclStepResult] at h
          injection h with hv
          exact congrArg ErrorResult.raise hv
      | abort a => simp [rerrToDeclStepResult] at h
  | abort a1 =>
      cases v2 with
      | raise v => simp [rerrToDeclStepResult] at h
      | abort a2 =>
          simp only [rerrToDeclStepResult] at h
          injection h with ha
          exact congrArg ErrorResult.abort ha

private theorem smallDeclStep_env_nil {σ : Type} (env : SemEnv Value)
    (st : State σ) (e : SemEnv Value) :
    smallDeclStep env (st, .env e, []) = .ddone := rfl

private theorem smallDeclStepReln_env_nil_none {σ : Type} (env : SemEnv Value)
    (st : State σ) (e : SemEnv Value) (c : SmallDeclState σ) :
    ¬ smallDeclStepReln env (st, .env e, []) c := by
  intro hc
  unfold smallDeclStepReln at hc
  rw [smallDeclStep_env_nil] at hc
  cases hc

private theorem smallDeclStepReln_err_none {σ : Type} (env : SemEnv Value)
    (st : State σ) (dev : DeclEval) (dcs : DeclCtxt)
    (err : ErrorResult Value)
    (hstep : smallDeclStep env (st, dev, dcs) =
      rerrToDeclStepResult (σ := σ) err) (c : SmallDeclState σ) :
    ¬ smallDeclStepReln env (st, dev, dcs) c := by
  intro hc
  unfold smallDeclStepReln at hc
  rw [hstep] at hc
  exact rerrToDeclStepResult_ne_dstep err c hc

/-- HOL `small_eval_dec_cases` (`determScript.sml:168-182`).
    Proof-length note: HOL's proof is 5 lines, and this port is about 7x that,
    because Lean cases on the result and splits the existential cases without
    `PairCases_on` and `goal_assum`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "small_eval_dec_cases" 168]
theorem smallEvalDecCases {α β : Type} :
    ∀ (env : SemEnv Value) (dev : SmallDeclState α) (_st : β)
      (res : State α × Result (SemEnv Value) Value),
      smallEvalDec env dev res ↔
        ∃ (dev' : SmallDeclState α),
          Relation.ReflTransGen (smallDeclStepReln env) dev dev' ∧
          ((∃ env' : SemEnv Value, res.2 = .val env' ∧
              dev' = (res.1, .env env', [])) ∨
            (∃ err : ErrorResult Value, res.2 = .err err ∧
              dev'.1 = res.1 ∧
              smallDeclStep env dev' = rerrToDeclStepResult err)) := by
  intro env dev st res
  rcases res with ⟨st', r⟩
  cases r with
  | val e =>
      rw [show smallEvalDec env dev (st', .val e) ↔
        Relation.ReflTransGen (smallDeclStepReln env) dev (st', .env e, []) from by
          exact (smallEvalDecDef (α := α) (β := α)).1 env dev st' e]
      constructor
      · intro hrtc
        exact ⟨(st', .env e, []), hrtc, Or.inl ⟨e, rfl, rfl⟩⟩
      · rintro ⟨dev', hrtc, hcase⟩
        rcases hcase with ⟨env', hval, hdev⟩ | ⟨err, herr, hst, hstep⟩
        · cases hval
          cases hdev
          exact hrtc
        · cases herr
  | err err =>
      rw [show smallEvalDec env dev (st', .err err) ↔
        ∃ dst' : DeclEval × DeclCtxt,
          Relation.ReflTransGen (smallDeclStepReln env) dev (st', dst') ∧
          smallDeclStep env (st', dst') = rerrToDeclStepResult err from by
          exact (smallEvalDecDef (α := α) (β := α)).2 env dev st' err]
      constructor
      · rintro ⟨⟨dev', dcs'⟩, hrtc, hstep⟩
        refine ⟨(st', dev', dcs'), hrtc, Or.inr ⟨err, rfl, rfl, ?_⟩⟩
        exact hstep
      · rintro ⟨dev', hrtc, hcase⟩
        rcases hcase with ⟨env', hval, hdev⟩ | ⟨err', herr, hst, hstep⟩
        · cases hval
        · cases herr
          rcases dev' with ⟨st'', dev'', dcs''⟩
          simp only at hst
          subst hst
          exact ⟨(dev'', dcs''), hrtc, hstep⟩

/-- HOL `small_eval_dec_determ` (`determScript.sml:184-218`).
    Proof-length note: HOL's proof is 30 lines; this port is about 3.6x that
    with the private `rerrToDeclStepResult_ne_dstep`,
    `rerrToDeclStepResult_ne_ddone`, `rerrToDeclStepResult_inj`,
    `smallDeclStep_env_nil`, `smallDeclStepReln_env_nil_none` and
    `smallDeclStepReln_err_none` helpers counted (71 own lines), because Lean
    states the no-step lemmas and explicit raise/abort result cases that HOL
    discharges with `gvs` and `metis_tac`. -/
@[hol "cakeml/semantics/alt_semantics/proofs/determScript.sml"
  "small_eval_dec_determ" 184]
theorem smallEvalDecDeterm {α : Type} (env : SemEnv Value)
    (dev : SmallDeclState α) (r1 r2 : State α × Result (SemEnv Value) Value)
    (h : smallEvalDec env dev r1 ∧ smallEvalDec env dev r2) : r1 = r2 := by
  obtain ⟨h1, h2⟩ := h
  rcases r1 with ⟨st1, res1⟩
  rcases r2 with ⟨st2, res2⟩
  rcases (smallEvalDecCases (α := α) (β := State α) env dev st1
      (st1, res1)).mp h1 with ⟨dev1, hrtc1, hcase1⟩
  rcases (smallEvalDecCases (α := α) (β := State α) env dev st2
      (st2, res2)).mp h2 with ⟨dev2, hrtc2, hcase2⟩
  have hno1 : ∀ c : SmallDeclState α, ¬ smallDeclStepReln env dev1 c := by
    rcases hcase1 with ⟨env1, _, hdev1⟩ | ⟨err1, _, hst1, hstep1⟩
    · cases hdev1
      exact smallDeclStepReln_env_nil_none env st1 env1
    · rcases dev1 with ⟨st1', dev1', dcs1'⟩
      simp only at hst1
      subst hst1
      exact smallDeclStepReln_err_none env st1' dev1' dcs1' err1 hstep1
  have hno2 : ∀ c : SmallDeclState α, ¬ smallDeclStepReln env dev2 c := by
    rcases hcase2 with ⟨env2, _, hdev2⟩ | ⟨err2, _, hst2, hstep2⟩
    · cases hdev2
      exact smallDeclStepReln_env_nil_none env st2 env2
    · rcases dev2 with ⟨st2', dev2', dcs2'⟩
      simp only at hst2
      subst hst2
      exact smallDeclStepReln_err_none env st2' dev2' dcs2' err2 hstep2
  have hdevEq : dev1 = dev2 :=
    rtcDeclStepDeterm env dev dev1 dev2 ⟨hrtc1, hrtc2, hno1, hno2⟩
  rcases hcase1 with ⟨env1, hval1, hdev1⟩ | ⟨err1, herr1, hst1, hstep1⟩
  · rcases hcase2 with ⟨env2, hval2, hdev2⟩ | ⟨err2, herr2, hst2, hstep2⟩
    · cases hdev1
      cases hdev2
      injection hdevEq with hst henvpair
      injection henvpair with henv _
      injection henv with henv'
      subst hst
      subst henv'
      cases hval1
      cases hval2
      rfl
    · have hbd : (DeclStepResult.ddone : DeclStepResult α) =
          rerrToDeclStepResult err2 := by
        calc (DeclStepResult.ddone : DeclStepResult α)
            = smallDeclStep env (st1, .env env1, []) :=
              (smallDeclStep_env_nil env st1 env1).symm
          _ = smallDeclStep env dev1 := by rw [hdev1]
          _ = smallDeclStep env dev2 := by rw [hdevEq]
          _ = rerrToDeclStepResult err2 := hstep2
      exact False.elim (rerrToDeclStepResult_ne_ddone err2 hbd.symm)
  · rcases hcase2 with ⟨env2, hval2, hdev2⟩ | ⟨err2, herr2, hst2, hstep2⟩
    · have hbd : (DeclStepResult.ddone : DeclStepResult α) =
          rerrToDeclStepResult err1 := by
        calc (DeclStepResult.ddone : DeclStepResult α)
            = smallDeclStep env (st2, .env env2, []) :=
              (smallDeclStep_env_nil env st2 env2).symm
          _ = smallDeclStep env dev2 := by rw [hdev2]
          _ = smallDeclStep env dev1 := by rw [← hdevEq]
          _ = rerrToDeclStepResult err1 := hstep1
      exact False.elim (rerrToDeclStepResult_ne_ddone err1 hbd.symm)
    · have herrEq : rerrToDeclStepResult (σ := α) err1 =
          rerrToDeclStepResult err2 := by
        calc rerrToDeclStepResult err1 = smallDeclStep env dev1 := hstep1.symm
          _ = smallDeclStep env dev2 := by rw [hdevEq]
          _ = rerrToDeclStepResult err2 := hstep2
      have herr12 : err1 = err2 := rerrToDeclStepResult_inj herrEq
      have hstEq : st1 = st2 := by
        calc st1 = dev1.1 := hst1.symm
          _ = dev2.1 := by rw [hdevEq]
          _ = st2 := hst2
      subst hstEq
      subst herr12
      cases herr1
      cases herr2
      rfl

end Flapjack.AltSemantics
