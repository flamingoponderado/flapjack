module

public import Flapjack.Misc.PegGrammar

@[expose] public section

/-! `pegScript.sml`'s determinism and suffix laws: the PEG evaluation
relation is a function, and a successful parse consumes a suffix of its input.
The two relations are proved together by the mutual induction principle of the
inductive block (HOL's `peg_eval_strongind'`), and the characterisation
theorems invert each constructor.

Proof size: HOL proves `peg_deterministic` and `peg_eval_suffix0` in about
eight lines each with `peg_eval_strongind'` and `gvs`; the Lean mutual-recursion
proofs spell out one inversion lemma per constructor and are over four times
longer, disclosed per the porting budget. -/
namespace Flapjack.Misc.Peg

open Flapjack.Misc.Location

/-- Original `peg_deterministic` (`pegScript.sml:228`): each expression has at
    most one parse result, and each repetition-list evaluation at most one
    list result. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_deterministic"]
theorem peg_deterministic {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (sr : PegResult (List (α × Locs)) γ ε),
        PegEval G (s0, e) sr → ∀ sr', PegEval G (s0, e) sr' ↔ sr' = sr) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
        (err : Locs × ε), PegEvalList G (s0, e) (s, rl, err) →
        ∀ srl' : List (α × Locs) × List γ × (Locs × ε),
          PegEvalList G (s0, e) srl' ↔ srl' = (s, rl, err) := by
  have c_empty : ∀ (s : List (α × Locs)) (c : γ),
      ∀ sr', PegEval G (s, .empty c) sr' ↔ sr' = .success s c none := by
    intro s c sr'
    constructor
    · intro h'
      cases h'
      rfl
    · rintro rfl
      exact PegEval.empty s c
  have c_nt : ∀ (n : Sum β Nat) (s : List (α × Locs)) (f : γ → γ) (rule : PegSym α β γ ε)
      (res : PegResult (List (α × Locs)) γ ε), G.rules.lookup n = some rule →
      PegEval G (s, rule) res → (∀ sr', PegEval G (s, rule) sr' ↔ sr' = res) →
      ∀ sr', PegEval G (s, .nt n f) sr' ↔ sr' = resultmap f res := by
    intro n s f rule res hlook hpe ih sr'
    constructor
    · intro h'
      cases h' with
      | nt n' s' f' rule' res' hlook' hpe' =>
        have hrr : rule' = rule := by
          rw [hlook] at hlook'
          exact (Option.some.inj hlook').symm
        subst hrr
        have hres : res' = res := (ih res').1 hpe'
        rw [hres]
    · rintro rfl
      exact PegEval.nt n s f rule res hlook hpe
  have c_anySuccess : ∀ (h : α × Locs) (t : List (α × Locs)) (f : α × Locs → γ),
      ∀ sr', PegEval G (h :: t, .any f) sr' ↔ sr' = .success t (f h) none := by
    intro h t f sr'
    constructor
    · intro h'
      cases h'
      rfl
    · rintro rfl
      exact PegEval.anySuccess h t f
  have c_anyFailure : ∀ (f : α × Locs → γ),
      ∀ sr', PegEval G ([], .any f) sr' ↔ sr' = .failure eof G.anyEof := by
    intro f sr'
    constructor
    · intro h'
      cases h'
      rfl
    · rintro rfl
      exact PegEval.anyFailure f
  have c_tokSuccess : ∀ (e : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P e.1 = true →
      ∀ sr', PegEval G (e :: t, .tok P f) sr' ↔ sr' = .success t (f e) none := by
    intro e t P f hP sr'
    constructor
    · intro h'
      cases h' with
      | tokSuccess e' t' P' f' hP' => rfl
      | tokFailureF h' t' P' f' hP' =>
          rw [hP] at hP'
          cases hP'
    · rintro rfl
      exact PegEval.tokSuccess e t P f hP
  have c_tokFailureF : ∀ (h : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P h.1 = false →
      ∀ sr', PegEval G (h :: t, .tok P f) sr' ↔ sr' = .failure h.2 G.tokFalse := by
    intro h t P f hP sr'
    constructor
    · intro h'
      cases h' with
      | tokSuccess e' t' P' f' hP' =>
          rw [hP] at hP'
          cases hP'
      | tokFailureF h' t' P' f' hP' => rfl
    · rintro rfl
      exact PegEval.tokFailureF h t P f hP
  have c_tokFailureEof : ∀ (P : α → Bool) (f : α × Locs → γ),
      ∀ sr', PegEval G ([], .tok P f) sr' ↔ sr' = .failure eof G.tokEof := by
    intro P f sr'
    constructor
    · intro h'
      cases h'
      rfl
    · rintro rfl
      exact PegEval.tokFailureEof P f
  have c_notSuccess : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ)
      (fr : PegResult (List (α × Locs)) γ ε), PegEval G (s, e) fr → isFailure fr = true →
      (∀ sr', PegEval G (s, e) sr' ↔ sr' = fr) →
      ∀ sr', PegEval G (s, .not e c) sr' ↔ sr' = .success s c none := by
    intro e s c fr hpe hf ih sr'
    constructor
    · intro h'
      cases h' with
      | notSuccess e' s' c' fr' hpe' hf' => rfl
      | notFailure e' s' r c' hpe' hs' =>
        have hr : r = fr := (ih r).1 hpe'
        rw [hr] at hs'
        cases fr with
        | success a b c => simp [isFailure] at hf
        | failure fl fe => simp [isSuccess] at hs'
    · rintro rfl
      exact PegEval.notSuccess e s c fr hpe hf
  have c_notFailure : ∀ (e : PegSym α β γ ε) (s : List (α × Locs))
      (r : PegResult (List (α × Locs)) γ ε) (c : γ), PegEval G (s, e) r →
      isSuccess r = true → (∀ sr', PegEval G (s, e) sr' ↔ sr' = r) →
      ∀ sr', PegEval G (s, .not e c) sr' ↔ sr' = .failure (sloc s) G.notFail := by
    intro e s r c hpe hs ih sr'
    constructor
    · intro h'
      cases h' with
      | notSuccess e' s' c' fr' hpe' hf' =>
        have hr : fr' = r := (ih fr').1 hpe'
        rw [hr] at hf'
        cases r with
        | success a b c => simp [isFailure] at hf'
        | failure fl fe => simp [isSuccess] at hs
      | notFailure e' s' r' c' hpe' hs' => rfl
    · rintro rfl
      exact PegEval.notFailure e s r c hpe hs
  have c_seqFail1 : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : γ → γ → γ)
      (fl : Locs) (fe : ε), PegEval G (s, e1) (PegResult.failure fl fe) →
      (∀ sr', PegEval G (s, e1) sr' ↔ sr' = .failure fl fe) →
      ∀ sr', PegEval G (s, .seq e1 e2 f) sr' ↔ sr' = .failure fl fe := by
    intro e1 e2 s f fl fe h1 ih sr'
    constructor
    · intro h'
      cases h' with
      | seqFail1 e1' e2' s' f' fl' fe' h1' =>
        exact (ih (PegResult.failure fl' fe')).1 h1'
      | seqFail2 e1' e2' f' s0 eo s1 c1 fl' fe' h1' h2' =>
        have hbad := (ih (PegResult.success s1 c1 eo)).1 h1'
        cases hbad
      | seqSuccess e1' e2' s0 s1 s2 c1 c2 f' eo1 eo2 h1' h2' =>
        have hbad := (ih (PegResult.success s1 c1 eo1)).1 h1'
        cases hbad
    · rintro rfl
      exact PegEval.seqFail1 e1 e2 s f fl fe h1
  have c_seqFail2 : ∀ (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) (s0 : List (α × Locs))
      (eo : Option (Locs × ε)) (s1 : List (α × Locs)) (c1 : γ) (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (PegResult.success s1 c1 eo) →
      PegEval G (s1, e2) (PegResult.failure fl fe) →
      (∀ sr', PegEval G (s0, e1) sr' ↔ sr' = .success s1 c1 eo) →
      (∀ sr', PegEval G (s1, e2) sr' ↔ sr' = .failure fl fe) →
      ∀ sr', PegEval G (s0, .seq e1 e2 f) sr' ↔ sr' = .failure fl fe := by
    intro e1 e2 f s0 eo s1 c1 fl fe h1 h2 ih1 ih2 sr'
    constructor
    · intro h'
      cases h' with
      | seqFail1 e1' e2' s' f' fl' fe' h1' =>
        have hbad := (ih1 (PegResult.failure fl' fe')).1 h1'
        cases hbad
      | seqFail2 e1' e2' f' s0' eo' s1' c1' fl' fe' h1' h2' =>
        have hi : (PegResult.success s1' c1' eo') = (PegResult.success s1 c1 eo) :=
          (ih1 (PegResult.success s1' c1' eo')).1 h1'
        simp only [PegResult.success.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        exact (ih2 (PegResult.failure fl' fe')).1 h2'
      | seqSuccess e1' e2' s0' s1' s2' c1' c2' f' eo1' eo2' h1' h2' =>
        have hi : (PegResult.success s1' c1' eo1') = (PegResult.success s1 c1 eo) :=
          (ih1 (PegResult.success s1' c1' eo1')).1 h1'
        simp only [PegResult.success.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        have hbad := (ih2 (PegResult.success s2' c2' eo2')).1 h2'
        cases hbad
    · rintro rfl
      exact PegEval.seqFail2 e1 e2 f s0 eo s1 c1 fl fe h1 h2
  have c_seqSuccess : ∀ (e1 e2 : PegSym α β γ ε) (s0 s1 s2 : List (α × Locs))
      (c1 c2 : γ) (f : γ → γ → γ) (eo1 eo2 : Option (Locs × ε)),
      PegEval G (s0, e1) (PegResult.success s1 c1 eo1) →
      PegEval G (s1, e2) (PegResult.success s2 c2 eo2) →
      (∀ sr', PegEval G (s0, e1) sr' ↔ sr' = .success s1 c1 eo1) →
      (∀ sr', PegEval G (s1, e2) sr' ↔ sr' = .success s2 c2 eo2) →
      ∀ sr', PegEval G (s0, .seq e1 e2 f) sr' ↔ sr' = .success s2 (f c1 c2) eo2 := by
    intro e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 h1 h2 ih1 ih2 sr'
    constructor
    · intro h'
      cases h' with
      | seqFail1 e1' e2' s' f' fl' fe' h1' =>
        have hbad := (ih1 (PegResult.failure fl' fe')).1 h1'
        cases hbad
      | seqFail2 e1' e2' f' s0' eo' s1' c1' fl' fe' h1' h2' =>
        have hi : (PegResult.success s1' c1' eo') = (PegResult.success s1 c1 eo1) :=
          (ih1 (PegResult.success s1' c1' eo')).1 h1'
        simp only [PegResult.success.injEq] at hi
        obtain ⟨rfl, rfl, rfl⟩ := hi
        have hbad := (ih2 (PegResult.failure fl' fe')).1 h2'
        cases hbad
      | seqSuccess e1' e2' s0' s1' s2' c1' c2' f' eo1' eo2' h1' h2' =>
        have hi1 : (PegResult.success s1' c1' eo1') = (PegResult.success s1 c1 eo1) :=
          (ih1 (PegResult.success s1' c1' eo1')).1 h1'
        simp only [PegResult.success.injEq] at hi1
        obtain ⟨rfl, rfl, rfl⟩ := hi1
        have hi2 : (PegResult.success s2' c2' eo2') = (PegResult.success s2 c2 eo2) :=
          (ih2 (PegResult.success s2' c2' eo2')).1 h2'
        simp only [PegResult.success.injEq] at hi2
        obtain ⟨rfl, rfl, rfl⟩ := hi2
        rfl
    · rintro rfl
      exact PegEval.seqSuccess e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 h1 h2
  have c_choiceFail : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : Sum γ γ → γ)
      (fl1 : Locs) (fe1 : ε) (fl2 : Locs) (fe2 : ε),
      PegEval G (s, e1) (PegResult.failure fl1 fe1) →
      PegEval G (s, e2) (PegResult.failure fl2 fe2) →
      (∀ sr', PegEval G (s, e1) sr' ↔ sr' = .failure fl1 fe1) →
      (∀ sr', PegEval G (s, e2) sr' ↔ sr' = .failure fl2 fe2) →
      ∀ sr', PegEval G (s, .choice e1 e2 f) sr' ↔
        sr' = .failure (maxErr (fl1, fe1) (fl2, fe2)).1 (maxErr (fl1, fe1) (fl2, fe2)).2 := by
    intro e1 e2 s f fl1 fe1 fl2 fe2 h1 h2 ih1 ih2 sr'
    constructor
    · intro h'
      rcases (peg_eval_choice G s e1 e2 f sr').1 h' with
        ⟨sr0, hpe, hsuc, hx⟩ | ⟨i, r, eo, fl, fe, hpe1, hpe2, hx⟩ |
        ⟨fl1', fe1', fl2', fe2', hpe1, hpe2, hx⟩
      · have hr : sr0 = .failure fl1 fe1 := (ih1 sr0).1 hpe
        rw [hr] at hsuc
        simp [isSuccess] at hsuc
      · have hbad := (ih2 (PegResult.success i r eo)).1 hpe2
        cases hbad
      · rw [hx]
        have hh1 : (PegResult.failure fl1' fe1') = (PegResult.failure fl1 fe1) :=
          (ih1 (PegResult.failure fl1' fe1')).1 hpe1
        have hh2 : (PegResult.failure fl2' fe2') = (PegResult.failure fl2 fe2) :=
          (ih2 (PegResult.failure fl2' fe2')).1 hpe2
        simp only [PegResult.failure.injEq] at hh1 hh2
        obtain ⟨rfl, rfl⟩ := hh1
        obtain ⟨rfl, rfl⟩ := hh2
        rfl
    · rintro rfl
      exact PegEval.choiceFail e1 e2 s f fl1 fe1 fl2 fe2 h1 h2
  have c_choiceSuccess1 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs)) (f : Sum γ γ → γ)
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (s0, e1) (PegResult.success s r eo) →
      (∀ sr', PegEval G (s0, e1) sr' ↔ sr' = .success s r eo) →
      ∀ sr', PegEval G (s0, .choice e1 e2 f) sr' ↔ sr' = .success s (f (.inl r)) eo := by
    intro e1 e2 s0 f s r eo h1 ih sr'
    constructor
    · intro h'
      rcases (peg_eval_choice G s0 e1 e2 f sr').1 h' with
        ⟨sr0, hpe, hsuc, hx⟩ | ⟨i, r0, eo0, fl, fe, hpe1, hpe2, hx⟩ |
        ⟨fl1', fe1', fl2', fe2', hpe1, hpe2, hx⟩
      · have hh : sr0 = .success s r eo := (ih sr0).1 hpe
        rw [hh] at hx
        rw [hx]
        rfl
      · have hbad := (ih (PegResult.failure fl fe)).1 hpe1
        cases hbad
      · have hbad := (ih (PegResult.failure fl1' fe1')).1 hpe1
        cases hbad
    · rintro rfl
      exact PegEval.choiceSuccess1 e1 e2 s0 f s r eo h1
  have c_choiceSuccess2 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (f : Sum γ γ → γ)
      (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (PegResult.failure fl fe) →
      PegEval G (s0, e2) (PegResult.success s r eo) →
      (∀ sr', PegEval G (s0, e1) sr' ↔ sr' = .failure fl fe) →
      (∀ sr', PegEval G (s0, e2) sr' ↔ sr' = .success s r eo) →
      ∀ sr', PegEval G (s0, .choice e1 e2 f) sr' ↔
        sr' = .success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo) := by
    intro e1 e2 s0 s r eo f fl fe h1 h2 ih1 ih2 sr'
    constructor
    · intro h'
      rcases (peg_eval_choice G s0 e1 e2 f sr').1 h' with
        ⟨sr0, hpe, hsuc, hx⟩ | ⟨i, r0, eo0, fl', fe', hpe1, hpe2, hx⟩ |
        ⟨fl1', fe1', fl2', fe2', hpe1, hpe2, hx⟩
      · have hr : sr0 = .failure fl fe := (ih1 sr0).1 hpe
        rw [hr] at hsuc
        simp [isSuccess] at hsuc
      · rw [hx]
        have hh1 : (PegResult.failure fl' fe') = (PegResult.failure fl fe) :=
          (ih1 (PegResult.failure fl' fe')).1 hpe1
        simp only [PegResult.failure.injEq] at hh1
        obtain ⟨rfl, rfl⟩ := hh1
        have hh2 : (PegResult.success i r0 eo0) = (PegResult.success s r eo) :=
          (ih2 (PegResult.success i r0 eo0)).1 hpe2
        simp only [PegResult.success.injEq] at hh2
        obtain ⟨rfl, rfl, rfl⟩ := hh2
        rfl
      · have hbad := (ih2 (PegResult.failure fl2' fe2')).1 hpe2
        cases hbad
    · rintro rfl
      exact PegEval.choiceSuccess2 e1 e2 s0 s r eo f fl fe h1 h2
  have c_error : ∀ (e : ε) (s : List (α × Locs)),
      ∀ sr', PegEval G (s, .error e) sr' ↔ sr' = .failure (sloc s) e := by
    intro e s sr'
    constructor
    · intro h'
      cases h'
      rfl
    · rintro rfl
      exact PegEval.error e s
  have c_rpt : ∀ (e : PegSym α β γ ε) (f : List γ → γ) (s : List (α × Locs))
      (s1 : List (α × Locs)) (list : List γ) (err : Locs × ε),
      PegEvalList G (s, e) (s1, list, err) →
      (∀ srl', PegEvalList G (s, e) srl' ↔ srl' = (s1, list, err)) →
      ∀ sr', PegEval G (s, .rpt e f) sr' ↔ sr' = .success s1 (f list) (some err) := by
    intro e f s s1 list err hpe ih sr'
    constructor
    · intro h'
      rcases (peg_eval_rpt G s e f sr').1 h' with ⟨i, l, err0, hpel, hx⟩
      have hl : (i, l, err0) = (s1, list, err) := (ih (i, l, err0)).1 hpel
      obtain ⟨rfl, ⟨rfl, rfl⟩⟩ := hl
      rw [hx]
    · rintro rfl
      exact PegEval.rpt e f s s1 list err hpe
  have c_listNil : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε),
      PegEval G (s, e) (PegResult.failure fl fe) →
      (∀ sr', PegEval G (s, e) sr' ↔ sr' = .failure fl fe) →
      ∀ srl', PegEvalList G (s, e) srl' ↔ srl' = (s, [], (fl, fe)) := by
    intro e s fl fe hpe ih srl'
    obtain ⟨i, r, err⟩ := srl'
    constructor
    · intro h'
      rcases (peg_eval_list_iff G s e i r err).1 h' with
        ⟨fl', fe', hpe', hi, hr, herr⟩ | ⟨i1, rh, rt, eo0, hpe', hpel, hr⟩
      · have hh : (PegResult.failure fl' fe') = (PegResult.failure fl fe) :=
          (ih (PegResult.failure fl' fe')).1 hpe'
        simp only [PegResult.failure.injEq] at hh
        obtain ⟨hfl, hfe⟩ := hh
        rw [hfl, hfe] at herr
        rw [hi, hr, herr]
      · have hbad := (ih (PegResult.success i1 rh eo0)).1 hpe'
        cases hbad
    · rintro ⟨rfl, ⟨rfl, rfl⟩⟩
      exact PegEvalList.listNil e s fl fe hpe
  have c_listCons : ∀ (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ),
      PegEval G (s0, e) (PegResult.success s1 c eo0) → PegEvalList G (s1, e) (s2, cs, eo) →
      (∀ sr', PegEval G (s0, e) sr' ↔ sr' = .success s1 c eo0) →
      (∀ srl', PegEvalList G (s1, e) srl' ↔ srl' = (s2, cs, eo)) →
      ∀ srl', PegEvalList G (s0, e) srl' ↔ srl' = (s2, c :: cs, eo) := by
    intro e eo0 eo s0 s1 s2 c cs hpe hpel ih1 ih2 srl'
    obtain ⟨i, r, err⟩ := srl'
    constructor
    · intro h'
      rcases (peg_eval_list_iff G s0 e i r err).1 h' with
        ⟨fl', fe', hpe', hi, hr, herr⟩ | ⟨i1, rh, rt, eo0', hpe', hpel', hr⟩
      · have hbad := (ih1 (PegResult.failure fl' fe')).1 hpe'
        cases hbad
      · have hh : (PegResult.success i1 rh eo0') = (PegResult.success s1 c eo0) :=
          (ih1 (PegResult.success i1 rh eo0')).1 hpe'
        simp only [PegResult.success.injEq] at hh
        obtain ⟨hi1, hrh, _⟩ := hh
        rw [hi1] at hpel'
        rw [hrh] at hr
        have hl : (i, rt, err) = (s2, cs, eo) := (ih2 (i, rt, err)).1 hpel'
        obtain ⟨rfl, ⟨rfl, rfl⟩⟩ := hl
        rw [hr]
    · rintro ⟨rfl, ⟨rfl, rfl⟩⟩
      exact PegEvalList.listCons e eo0 eo s0 s1 s2 c cs hpe hpel
  constructor
  · intro s0 e sr h
    exact PegEval.rec (motive_1 := fun a sr _ => ∀ sr', PegEval G a sr' ↔ sr' = sr)
      (motive_2 := fun a srl _ => ∀ srl', PegEvalList G a srl' ↔ srl' = srl)
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h
  · intro s0 e s rl err h
    exact PegEvalList.rec (motive_1 := fun a sr _ => ∀ sr', PegEval G a sr' ↔ sr' = sr)
      (motive_2 := fun a srl _ => ∀ srl', PegEvalList G a srl' ↔ srl' = srl)
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h

/-- Internal helper for `peg_eval_suffix0`: membership of a mapped position
    passes from a suffix to the longer list. -/
theorem mem_map_snd_of_suffix {α : Type} {l1 l2 : List (α × Locs)} (h : l1 <:+ l2)
    {x : Locs} (hx : x ∈ l1.map Prod.snd) : x ∈ l2.map Prod.snd := by
  rcases h with ⟨t, rfl⟩
  rw [List.map_append]
  exact List.mem_append_right (t.map Prod.snd) hx

/-- Internal helper for `peg_eval_suffix0`: the position of the next input
    element is one of the input's positions unless the input is exhausted. -/
theorem sloc_mem_of_ne_eof {α : Type} (s : List (α × Locs)) (h : sloc s ≠ eof) :
    sloc s ∈ s.map Prod.snd := by
  cases s with
  | nil => exact absurd rfl h
  | cons x t => simp [sloc]

/-- Original `peg_eval_suffix0` (`pegScript.sml:203`): a successful parse
    consumes a suffix of its input, a non-`EOF` failure position is one of the
    input's positions, and the same holds for the repetition-list relation.
    HOL marks this theorem `[local]`, so it is not exported and has no typed
    capture; the exported `peg_eval_suffix` below is the tagged counterpart. -/
theorem peg_eval_suffix0 {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε)
        (sr : PegResult (List (α × Locs)) γ ε), PegEval G (s0, e) sr →
        (∀ (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          sr = .success s r eo → s <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε), sr = .failure fl fe → fl ≠ eof →
          fl ∈ s0.map Prod.snd)) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
        (err : Locs × ε), PegEvalList G (s0, e) (s, rl, err) → s <:+ s0 := by
  have c_empty : ∀ (s : List (α × Locs)) (c : γ),
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.success s c none = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s c none = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro s c
    constructor
    · intro s' r eo hs
      cases hs
      exact ⟨[], by simp⟩
    · intro fl fe hf _
      cases hf
  have c_nt : ∀ (n : Sum β Nat) (s : List (α × Locs)) (f : γ → γ)
      (rule : PegSym α β γ ε) (res : PegResult (List (α × Locs)) γ ε),
      G.rules.lookup n = some rule → PegEval G (s, rule) res →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          res = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), res = .failure fl fe → fl ≠ eof →
          fl ∈ s.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          resultmap f res = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), resultmap f res = .failure fl fe → fl ≠ eof →
          fl ∈ s.map Prod.snd) := by
    intro n s f rule res hlook hpe ih
    constructor
    · intro s' r eo h
      rcases (resultmap_eq_success f res s' r eo).1 h with ⟨x0, hres, _⟩
      exact ih.1 s' x0 eo hres
    · intro fl fe h hne
      have hres : res = .failure fl fe := ((resultmap_eq_failure f res fl fe).1).1 h
      exact ih.2 fl fe hres hne
  have c_anySuccess : ∀ (h : α × Locs) (t : List (α × Locs)) (f : α × Locs → γ),
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.success t (f h) none = .success s' r eo → s' <:+ h :: t) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success t (f h) none = .failure fl fe →
          fl ≠ eof → fl ∈ (h :: t).map Prod.snd) := by
    intro h t f
    constructor
    · intro s' r eo hs
      cases hs
      exact ⟨[h], by simp⟩
    · intro fl fe hf _
      cases hf
  have c_anyFailure : ∀ (f : α × Locs → γ),
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.failure eof G.anyEof = .success s' r eo → s' <:+ ([] : List (α × Locs))) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure eof G.anyEof : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ ([] : List (α × Locs)).map Prod.snd) := by
    intro f
    constructor
    · intro s' r eo hs
      cases hs
    · intro fl fe hf hne
      cases hf
      exact absurd rfl hne
  have c_tokSuccess : ∀ (e : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P e.1 = true →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.success t (f e) none = .success s' r eo → s' <:+ e :: t) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success t (f e) none = .failure fl fe →
          fl ≠ eof → fl ∈ (e :: t).map Prod.snd) := by
    intro e t P f _
    constructor
    · intro s' r eo hs
      cases hs
      exact ⟨[e], by simp⟩
    · intro fl fe hf _
      cases hf
  have c_tokFailureF : ∀ (h : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P h.1 = false →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.failure h.2 G.tokFalse = .success s' r eo → s' <:+ h :: t) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure h.2 G.tokFalse : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ (h :: t).map Prod.snd) := by
    intro h t P f _
    constructor
    · intro s' r eo hs
      cases hs
    · intro fl fe hf _
      cases hf
      simp
  have c_tokFailureEof : ∀ (P : α → Bool) (f : α × Locs → γ),
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.failure eof G.tokEof = .success s' r eo → s' <:+ ([] : List (α × Locs))) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure eof G.tokEof : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ ([] : List (α × Locs)).map Prod.snd) := by
    intro P f
    constructor
    · intro s' r eo hs
      cases hs
    · intro fl fe hf hne
      cases hf
      exact absurd rfl hne
  have c_notSuccess : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ)
      (fr : PegResult (List (α × Locs)) γ ε), PegEval G (s, e) fr →
      isFailure fr = true →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          fr = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), fr = .failure fl fe → fl ≠ eof →
          fl ∈ s.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.success s c none = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s c none = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro e s c fr _ _ ih
    constructor
    · intro s' r eo hs
      cases hs
      exact ⟨[], by simp⟩
    · intro fl fe hf _
      cases hf
  have c_notFailure : ∀ (e : PegSym α β γ ε) (s : List (α × Locs))
      (r : PegResult (List (α × Locs)) γ ε) (c : γ), PegEval G (s, e) r →
      isSuccess r = true →
      ((∀ (s' : List (α × Locs)) (r' : γ) (eo : Option (Locs × ε)),
          r = .success s' r' eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε), r = .failure fl fe → fl ≠ eof →
          fl ∈ s.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r' : γ) (eo : Option (Locs × ε)),
        PegResult.failure (sloc s) G.notFail = .success s' r' eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure (sloc s) G.notFail : PegResult (List (α × Locs)) γ ε)
            = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro e s r c _ _ ih
    constructor
    · intro s' r' eo hs
      cases hs
    · intro fl fe hf hne
      cases hf
      exact sloc_mem_of_ne_eof s hne
  have c_seqFail1 : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : γ → γ → γ)
      (fl : Locs) (fe : ε), PegEval G (s, e1) (.failure fl fe) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r eo → s' <:+ s) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r eo → s' <:+ s) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s.map Prod.snd) := by
    intro e1 e2 s f fl fe hpe ih
    exact ih
  have c_seqFail2 : ∀ (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) (s0 : List (α × Locs))
      (eo : Option (Locs × ε)) (s1 : List (α × Locs)) (c1 : γ) (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (.success s1 c1 eo) → PegEval G (s1, e2) (.failure fl fe) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c1 eo = .success s' r eo' → s' <:+ s0) ∧
        (∀ (fl' : Locs) (fe' : ε), PegResult.success s1 c1 eo = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s0.map Prod.snd)) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r eo' → s' <:+ s1) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s1.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r eo' → s' <:+ s0) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s0.map Prod.snd) := by
    intro e1 e2 f s0 eo s1 c1 fl fe hpe1 hpe2 ih1 ih2
    constructor
    · intro s' r eo' hs
      cases hs
    · intro fl' fe' hf hne
      cases hf
      exact mem_map_snd_of_suffix (ih1.1 s1 c1 eo rfl) (ih2.2 fl fe rfl hne)
  have c_seqSuccess : ∀ (e1 e2 : PegSym α β γ ε) (s0 s1 s2 : List (α × Locs))
      (c1 c2 : γ) (f : γ → γ → γ) (eo1 eo2 : Option (Locs × ε)),
      PegEval G (s0, e1) (.success s1 c1 eo1) →
      PegEval G (s1, e2) (.success s2 c2 eo2) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.success s1 c1 eo1 = .success s' r eo → s' <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s1 c1 eo1 = .failure fl fe →
          fl ≠ eof → fl ∈ s0.map Prod.snd)) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.success s2 c2 eo2 = .success s' r eo → s' <:+ s1) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s2 c2 eo2 = .failure fl fe →
          fl ≠ eof → fl ∈ s1.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.success s2 (f c1 c2) eo2 = .success s' r eo → s' <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε),
          PegResult.success s2 (f c1 c2) eo2 = .failure fl fe →
          fl ≠ eof → fl ∈ s0.map Prod.snd) := by
    intro e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 hpe1 hpe2 ih1 ih2
    constructor
    · intro s' r eo hs
      cases hs
      exact List.IsSuffix.trans (ih2.1 s2 c2 eo2 rfl) (ih1.1 s1 c1 eo1 rfl)
    · intro fl fe hf _
      cases hf
  have c_choiceFail : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs))
      (f : Sum γ γ → γ) (fl1 : Locs) (fe1 : ε) (fl2 : Locs) (fe2 : ε),
      PegEval G (s, e1) (.failure fl1 fe1) → PegEval G (s, e2) (.failure fl2 fe2) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl1 fe1 = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure fl1 fe1 : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd)) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl2 fe2 = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure fl2 fe2 : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure (maxErr (fl1, fe1) (fl2, fe2)).1 (maxErr (fl1, fe1) (fl2, fe2)).2
            = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure (maxErr (fl1, fe1) (fl2, fe2)).1
            (maxErr (fl1, fe1) (fl2, fe2)).2 : PegResult (List (α × Locs)) γ ε)
            = .failure fl fe → fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro e1 e2 s f fl1 fe1 fl2 fe2 hpe1 hpe2 ih1 ih2
    constructor
    · intro s' r eo hs
      cases hs
    · intro fl fe hf hne
      cases hf
      by_cases hle : locsLe fl1 fl2
      · have hm : maxErr (fl1, fe1) (fl2, fe2) = (fl2, fe2) := by
          simp [maxErr, hle]
        rw [hm] at hne ⊢
        exact ih2.2 fl2 fe2 rfl hne
      · have hm : maxErr (fl1, fe1) (fl2, fe2) = (fl1, fe1) := by
          simp [maxErr, hle]
        rw [hm] at hne ⊢
        exact ih1.2 fl1 fe1 rfl hne
  have c_choiceSuccess1 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (f : Sum γ γ → γ) (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (s0, e1) (.success s r eo) →
      ((∀ (s' : List (α × Locs)) (r' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s' r' eo' → s' <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s r eo = .failure fl fe →
          fl ≠ eof → fl ∈ s0.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s (f (.inl r)) eo = .success s' r' eo' → s' <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s (f (.inl r)) eo = .failure fl fe →
          fl ≠ eof → fl ∈ s0.map Prod.snd) := by
    intro e1 e2 s0 f s r eo hpe ih
    constructor
    · intro s' r' eo' hs
      cases hs
      exact ih.1 s r eo rfl
    · intro fl fe hf _
      cases hf
  have c_choiceSuccess2 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (f : Sum γ γ → γ)
      (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (.failure fl fe) → PegEval G (s0, e2) (.success s r eo) →
      ((∀ (s' : List (α × Locs)) (r' : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r' eo' → s' <:+ s0) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s0.map Prod.snd)) →
      ((∀ (s' : List (α × Locs)) (r' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s' r' eo' → s' <:+ s0) ∧
        (∀ (fl' : Locs) (fe' : ε), PegResult.success s r eo = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s0.map Prod.snd)) →
      (∀ (s' : List (α × Locs)) (r' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)
            = .success s' r' eo' → s' <:+ s0) ∧
        (∀ (fl' : Locs) (fe' : ε),
          PegResult.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)
            = .failure fl' fe' → fl' ≠ eof → fl' ∈ s0.map Prod.snd) := by
    intro e1 e2 s0 s r eo f fl fe hpe1 hpe2 ih1 ih2
    constructor
    · intro s' r' eo' hs
      cases hs
      exact ih2.1 s r eo rfl
    · intro fl' fe' hf _
      cases hf
  have c_error : ∀ (e : ε) (s : List (α × Locs)),
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.failure (sloc s) e = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          (PegResult.failure (sloc s) e : PegResult (List (α × Locs)) γ ε) = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro e s
    constructor
    · intro s' r eo hs
      cases hs
    · intro fl fe hf hne
      cases hf
      exact sloc_mem_of_ne_eof s hne
  have c_rpt : ∀ (e : PegSym α β γ ε) (f : List γ → γ) (s : List (α × Locs))
      (s1 : List (α × Locs)) (list : List γ) (err : Locs × ε),
      PegEvalList G (s, e) (s1, list, err) → s1 <:+ s →
      (∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
        PegResult.success s1 (f list) (some err) = .success s' r eo → s' <:+ s) ∧
        (∀ (fl : Locs) (fe : ε),
          PegResult.success s1 (f list) (some err) = .failure fl fe →
          fl ≠ eof → fl ∈ s.map Prod.snd) := by
    intro e f s s1 list err hpel ih
    constructor
    · intro s' r eo hs
      cases hs
      exact ih
    · intro fl fe hf _
      cases hf
  have c_listNil : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε),
      PegEval G (s, e) (.failure fl fe) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' r eo → s' <:+ s) ∧
        (∀ (fl' : Locs) (fe' : ε),
          (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = .failure fl' fe' →
          fl' ≠ eof → fl' ∈ s.map Prod.snd)) →
      s <:+ s := by
    intro e s fl fe hpe ih
    exact ⟨[], by simp⟩
  have c_listCons : ∀ (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ),
      PegEval G (s0, e) (.success s1 c eo0) → PegEvalList G (s1, e) (s2, cs, eo) →
      ((∀ (s' : List (α × Locs)) (r : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c eo0 = .success s' r eo' → s' <:+ s0) ∧
        (∀ (fl : Locs) (fe : ε), PegResult.success s1 c eo0 = .failure fl fe →
          fl ≠ eof → fl ∈ s0.map Prod.snd)) →
      s2 <:+ s1 →
      s2 <:+ s0 := by
    intro e eo0 eo s0 s1 s2 c cs hpe hpel ih1 ih2
    exact List.IsSuffix.trans ih2 (ih1.1 s1 c eo0 rfl)
  constructor
  · intro s0 e sr h
    exact PegEval.rec
      (motive_1 := fun a sr _ =>
        (∀ (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
            sr = .success s r eo → s <:+ a.1) ∧
          (∀ (fl : Locs) (fe : ε), sr = .failure fl fe → fl ≠ eof →
            fl ∈ a.1.map Prod.snd))
      (motive_2 := fun a srl _ => srl.1 <:+ a.1)
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h
  · intro s0 e s rl err h
    exact PegEvalList.rec
      (motive_1 := fun a sr _ =>
        (∀ (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
            sr = .success s r eo → s <:+ a.1) ∧
          (∀ (fl : Locs) (fe : ε), sr = .failure fl fe → fl ≠ eof →
            fl ∈ a.1.map Prod.snd))
      (motive_2 := fun a srl _ => srl.1 <:+ a.1)
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h

/-- Original `peg_eval_suffix` (`pegScript.sml:214`): the three conjuncts of
    `peg_eval_suffix0` flattened to the top level, with each result matched by
    pattern instead of by equality. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_suffix"]
theorem peg_eval_suffix {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (r : γ)
        (eo : Option (Locs × ε)), PegEval G (s0, e) (.success s r eo) → s <:+ s0) ∧
      (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (fl : Locs) (fe : ε),
        PegEval G (s0, e) (.failure fl fe) → fl ≠ eof → fl ∈ s0.map Prod.snd) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
        (err : Locs × ε), PegEvalList G (s0, e) (s, rl, err) → s <:+ s0 := by
  obtain ⟨h1, h3⟩ := peg_eval_suffix0 G
  refine ⟨?_, ?_, h3⟩
  · intro s0 e s r eo h
    exact (h1 s0 e (.success s r eo) h).1 s r eo rfl
  · intro s0 e fl fe h hne
    exact (h1 s0 e (.failure fl fe) h).2 fl fe rfl hne

/-- Original `peg_eval_suffix'` (`pegScript.sml:308`): a successful parse
    either leaves the input unchanged or consumes a strictly shorter suffix. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_suffix'"]
theorem peg_eval_suffix_cons {α β γ ε : Type} (G : Peg α β γ ε) (s0 : List (α × Locs))
    (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)) :
    PegEval G (s0, e) (.success s c eo) → s0 = s ∨ s <:+ s0 ∧ s.length < s0.length := by
  intro h
  have hsuf : s <:+ s0 := (peg_eval_suffix G).1 s0 e s c eo h
  by_cases hEq : s0 = s
  · exact Or.inl hEq
  · refine Or.inr ⟨hsuf, ?_⟩
    rcases hsuf with ⟨t, ht⟩
    cases t with
    | nil =>
      have hnil : s0 = s := by
        rw [← ht]
        simp
      exact (hEq hnil).elim
    | cons x xs =>
      rw [← ht, List.length_append]
      simp

/-- Original `peg_eval_list_suffix'` (`pegScript.sml:322`): the same
    dichotomy for the repetition-list relation. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_list_suffix'"]
theorem peg_eval_list_suffix_cons {α β γ ε : Type} (G : Peg α β γ ε)
    (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
    (err : Locs × ε) :
    PegEvalList G (s0, e) (s, rl, err) → s0 = s ∨ s <:+ s0 ∧ s.length < s0.length := by
  intro h
  have hsuf : s <:+ s0 := (peg_eval_suffix G).2.2 s0 e s rl err h
  by_cases hEq : s0 = s
  · exact Or.inl hEq
  · refine Or.inr ⟨hsuf, ?_⟩
    rcases hsuf with ⟨t, ht⟩
    cases t with
    | nil =>
      have hnil : s0 = s := by
        rw [← ht]
        simp
      exact (hEq hnil).elim
    | cons x xs =>
      rw [← ht, List.length_append]
      simp

/-- Internal helper for `lemma4_1a0`: `resultmap` preserves failure. -/
theorem isFailure_resultmap {α γ δ ε : Type} (f : γ → δ) (r : PegResult α γ ε) :
    isFailure (resultmap f r) = isFailure r := by
  cases r with
  | success a c eo => rfl
  | failure fl fe => rfl

/-- Internal helper for `lemma4_1a0`: `resultmap` preserves success. -/
theorem isSuccess_resultmap {α γ δ ε : Type} (f : γ → δ) (r : PegResult α γ ε) :
    isSuccess (resultmap f r) = isSuccess r := by
  cases r with
  | success a c eo => rfl
  | failure fl fe => rfl

/-- Original `lemma4_1a0` (`pegScript.sml:340`): an expression that succeeds
    without consuming input is `peg0`, a failing expression is `pegfail`, and
    an expression that consumes input is `peggt0`; the same two facts hold for
    the repetition-list relation.  HOL marks this theorem `[local]`, so it is
    not exported and has no typed capture; the exported `lemma4_1a` below is
    the tagged counterpart. -/
theorem lemma4_1a0 {α β γ ε : Type} (G : Peg α β γ ε) :
    (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε)
        (r : PegResult (List (α × Locs)) γ ε), PegEval G (s0, e) r →
        (∀ (c : γ) (eo : Option (Locs × ε)), r = .success s0 c eo → Peg0 G e) ∧
        (isFailure r = true → PegFail G e) ∧
        (∀ (s : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          r = .success s c eo → s.length < s0.length → PegGt0 G e)) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
        (err : Locs × ε), PegEvalList G (s0, e) (s, rl, err) →
        (s = s0 → PegFail G e) ∧ (s.length < s0.length → PegGt0 G e) := by
  have c_empty : ∀ (s : List (α × Locs)) (c : γ),
      (∀ (c' : γ) (eo : Option (Locs × ε)),
        PegResult.success s c none = .success s c' eo → Peg0 G (.empty c)) ∧
        (isFailure (PegResult.success s c none : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.empty c)) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          PegResult.success s c none = .success s' c' eo → s'.length < s.length →
            PegGt0 G (.empty c)) := by
    intro s c
    refine ⟨?_, ?_, ?_⟩
    · intro c' eo _
      exact Peg0.empty c
    · intro hf
      simp [isFailure] at hf
    · intro s' c' eo hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      omega
  have c_nt : ∀ (n : Sum β Nat) (s : List (α × Locs)) (f : γ → γ)
      (rule : PegSym α β γ ε) (res : PegResult (List (α × Locs)) γ ε),
      G.rules.lookup n = some rule → PegEval G (s, rule) res →
      ((∀ (c : γ) (eo : Option (Locs × ε)), res = .success s c eo → Peg0 G rule) ∧
        (isFailure res = true → PegFail G rule) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          res = .success s' c eo → s'.length < s.length → PegGt0 G rule)) →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        resultmap f res = .success s c eo → Peg0 G (.nt n f)) ∧
        (isFailure (resultmap f res) = true → PegFail G (.nt n f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          resultmap f res = .success s' c eo → s'.length < s.length →
            PegGt0 G (.nt n f)) := by
    intro n s f rule res hlook hpe ih
    refine ⟨?_, ?_, ?_⟩
    · intro c eo h
      rcases (resultmap_eq_success f res s c eo).1 h with ⟨x0, hres, _⟩
      exact Peg0.nt n f rule hlook (ih.1 x0 eo hres)
    · intro h
      rw [isFailure_resultmap] at h
      exact PegFail.nt n f rule hlook (ih.2.1 h)
    · intro s' c eo h hlt
      rcases (resultmap_eq_success f res s' c eo).1 h with ⟨x0, hres, _⟩
      exact PegGt0.nt n f rule hlook (ih.2.2 s' x0 eo hres hlt)
  have c_anySuccess : ∀ (h : α × Locs) (t : List (α × Locs)) (f : α × Locs → γ),
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.success t (f h) none = .success (h :: t) c eo → Peg0 G (.any f)) ∧
        (isFailure (PegResult.success t (f h) none : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.any f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success t (f h) none = .success s' c eo →
            s'.length < (h :: t).length → PegGt0 G (.any f)) := by
    intro h t f
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨ht, _, _⟩ := hs
      have hlen : t.length = (h :: t).length := congrArg List.length ht
      rw [List.length_cons] at hlen
      omega
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo hs _
      exact PegGt0.any f
  have c_anyFailure : ∀ (f : α × Locs → γ),
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure eof G.anyEof = .success ([] : List (α × Locs)) c eo →
          Peg0 G (.any f)) ∧
        (isFailure (PegResult.failure eof G.anyEof : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.any f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure eof G.anyEof = .success s' c eo →
            s'.length < ([] : List (α × Locs)).length → PegGt0 G (.any f)) := by
    intro f
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro _
      exact PegFail.any f
    · intro s' c eo hs _
      cases hs
  have c_tokSuccess : ∀ (e : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P e.1 = true →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.success t (f e) none = .success (e :: t) c eo → Peg0 G (.tok P f)) ∧
        (isFailure (PegResult.success t (f e) none : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.tok P f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success t (f e) none = .success s' c eo →
            s'.length < (e :: t).length → PegGt0 G (.tok P f)) := by
    intro e t P f _
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨ht, _, _⟩ := hs
      have hlen : t.length = (e :: t).length := congrArg List.length ht
      rw [List.length_cons] at hlen
      omega
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo hs _
      exact PegGt0.tok P f
  have c_tokFailureF : ∀ (h : α × Locs) (t : List (α × Locs)) (P : α → Bool)
      (f : α × Locs → γ), P h.1 = false →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure h.2 G.tokFalse = .success (h :: t) c eo → Peg0 G (.tok P f)) ∧
        (isFailure (PegResult.failure h.2 G.tokFalse : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.tok P f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure h.2 G.tokFalse = .success s' c eo →
            s'.length < (h :: t).length → PegGt0 G (.tok P f)) := by
    intro h t P f _
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro _
      exact PegFail.tok P f
    · intro s' c eo hs _
      cases hs
  have c_tokFailureEof : ∀ (P : α → Bool) (f : α × Locs → γ),
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure eof G.tokEof = .success ([] : List (α × Locs)) c eo →
          Peg0 G (.tok P f)) ∧
        (isFailure (PegResult.failure eof G.tokEof : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.tok P f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure eof G.tokEof = .success s' c eo →
            s'.length < ([] : List (α × Locs)).length → PegGt0 G (.tok P f)) := by
    intro P f
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro _
      exact PegFail.tok P f
    · intro s' c eo hs _
      cases hs
  have c_notSuccess : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ)
      (fr : PegResult (List (α × Locs)) γ ε), PegEval G (s, e) fr →
      isFailure fr = true →
      ((∀ (c' : γ) (eo : Option (Locs × ε)), fr = .success s c' eo → Peg0 G e) ∧
        (isFailure fr = true → PegFail G e) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          fr = .success s' c' eo → s'.length < s.length → PegGt0 G e)) →
      (∀ (c' : γ) (eo : Option (Locs × ε)),
        PegResult.success s c none = .success s c' eo → Peg0 G (.not e c)) ∧
        (isFailure (PegResult.success s c none : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.not e c)) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          PegResult.success s c none = .success s' c' eo → s'.length < s.length →
            PegGt0 G (.not e c)) := by
    intro e s c fr _ hif ih
    refine ⟨?_, ?_, ?_⟩
    · intro c' eo _
      exact Peg0.not e c (ih.2.1 hif)
    · intro hf
      simp [isFailure] at hf
    · intro s' c' eo hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      omega
  have c_notFailure : ∀ (e : PegSym α β γ ε) (s : List (α × Locs))
      (r : PegResult (List (α × Locs)) γ ε) (c : γ), PegEval G (s, e) r →
      isSuccess r = true →
      ((∀ (c' : γ) (eo : Option (Locs × ε)), r = .success s c' eo → Peg0 G e) ∧
        (isFailure r = true → PegFail G e) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          r = .success s' c' eo → s'.length < s.length → PegGt0 G e)) →
      (∀ (c' : γ) (eo : Option (Locs × ε)),
        PegResult.failure (sloc s) G.notFail = .success s c' eo → Peg0 G (.not e c)) ∧
        (isFailure (PegResult.failure (sloc s) G.notFail : PegResult (List (α × Locs)) γ ε)
            = true → PegFail G (.not e c)) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          PegResult.failure (sloc s) G.notFail = .success s' c' eo →
            s'.length < s.length → PegGt0 G (.not e c)) := by
    intro e s r c hpe his ih
    refine ⟨?_, ?_, ?_⟩
    · intro c' eo hs
      cases hs
    · intro _
      have hr : ∃ (s' : List (α × Locs)) (c' : γ) (eo : Option (Locs × ε)),
          r = .success s' c' eo := by
        cases r with
        | success a b e' => exact ⟨a, b, e', rfl⟩
        | failure fl fe => simp [isSuccess] at his
      obtain ⟨s', c', eo, hr⟩ := hr
      rw [hr] at hpe
      rcases peg_eval_suffix_cons G s e s' c' eo hpe with hEq | ⟨_, hlt⟩
      · rw [← hEq] at hr
        exact PegFail.not1 e c (ih.1 c' eo hr)
      · exact PegFail.not2 e c (ih.2.2 s' c' eo hr hlt)
    · intro s' c' eo hs _
      cases hs
  have c_seqFail1 : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs)) (f : γ → γ → γ)
      (fl : Locs) (fe : ε), PegEval G (s, e1) (.failure fl fe) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s c eo → Peg0 G e1) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo → s'.length < s.length →
            PegGt0 G e1)) →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure fl fe = .success s c eo → Peg0 G (.seq e1 e2 f)) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.seq e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo → s'.length < s.length →
            PegGt0 G (.seq e1 e2 f)) := by
    intro e1 e2 s f fl fe hpe ih
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro hf
      exact PegFail.seq1 e1 e2 f (ih.2.1 hf)
    · intro s' c eo hs _
      cases hs
  have c_seqFail2 : ∀ (e1 e2 : PegSym α β γ ε) (f : γ → γ → γ) (s0 : List (α × Locs))
      (eo : Option (Locs × ε)) (s1 : List (α × Locs)) (c1 : γ) (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (.success s1 c1 eo) → PegEval G (s1, e2) (.failure fl fe) →
      ((∀ (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c1 eo = .success s0 c eo' → Peg0 G e1) ∧
        (isFailure (PegResult.success s1 c1 eo) = true → PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c1 eo = .success s' c eo' → s'.length < s0.length →
            PegGt0 G e1)) →
      ((∀ (c : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s1 c eo' → Peg0 G e2) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e2) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo' → s'.length < s1.length →
            PegGt0 G e2)) →
      (∀ (c : γ) (eo' : Option (Locs × ε)),
        PegResult.failure fl fe = .success s0 c eo' → Peg0 G (.seq e1 e2 f)) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.seq e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo' → s'.length < s0.length →
            PegGt0 G (.seq e1 e2 f)) := by
    intro e1 e2 f s0 eo s1 c1 fl fe hpe1 hpe2 ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro c eo' hs
      cases hs
    · intro hf
      have hfail2 : PegFail G e2 := ih2.2.1 hf
      rcases peg_eval_suffix_cons G s0 e1 s1 c1 eo hpe1 with hEq | ⟨_, hlt⟩
      · exact PegFail.seq2 e1 e2 f (ih1.1 c1 eo (by rw [← hEq])) hfail2
      · exact PegFail.seq3 e1 e2 f (ih1.2.2 s1 c1 eo rfl hlt) hfail2
    · intro s' c eo' hs _
      cases hs
  have c_seqSuccess : ∀ (e1 e2 : PegSym α β γ ε) (s0 s1 s2 : List (α × Locs))
      (c1 c2 : γ) (f : γ → γ → γ) (eo1 eo2 : Option (Locs × ε)),
      PegEval G (s0, e1) (.success s1 c1 eo1) →
      PegEval G (s1, e2) (.success s2 c2 eo2) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s1 c1 eo1 = .success s0 c eo → Peg0 G e1) ∧
        (isFailure (PegResult.success s1 c1 eo1) = true → PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s1 c1 eo1 = .success s' c eo → s'.length < s0.length →
            PegGt0 G e1)) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s2 c2 eo2 = .success s1 c eo → Peg0 G e2) ∧
        (isFailure (PegResult.success s2 c2 eo2) = true → PegFail G e2) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s2 c2 eo2 = .success s' c eo → s'.length < s1.length →
            PegGt0 G e2)) →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.success s2 (f c1 c2) eo2 = .success s0 c eo →
          Peg0 G (.seq e1 e2 f)) ∧
        (isFailure (PegResult.success s2 (f c1 c2) eo2) = true →
          PegFail G (.seq e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s2 (f c1 c2) eo2 = .success s' c eo →
            s'.length < s0.length → PegGt0 G (.seq e1 e2 f)) := by
    intro e1 e2 s0 s1 s2 c1 c2 f eo1 eo2 hpe1 hpe2 ih1 ih2
    have h1s := peg_eval_suffix_cons G s0 e1 s1 c1 eo1 hpe1
    have h2s := peg_eval_suffix_cons G s1 e2 s2 c2 eo2 hpe2
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨hs2, _, _⟩ := hs
      have hlen2 : s2.length = s0.length := by rw [hs2]
      have hs1 : s1 = s0 := by
        rcases h1s with hEq | ⟨_, hlt1⟩
        · exact hEq.symm
        · rcases h2s with hEq2 | ⟨_, hlt2⟩
          · have hlen12 : s1.length = s2.length := by rw [hEq2]
            omega
          · omega
      have hp1 : Peg0 G e1 := ih1.1 c1 eo1 (by rw [← hs1])
      have hs12 : s2 = s1 := hs2.trans hs1.symm
      have hp2 : Peg0 G e2 := ih2.1 c2 eo2 (by rw [← hs12])
      exact Peg0.seq e1 e2 f hp1 hp2
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      rcases h1s with hEq1 | ⟨_, hlt1⟩
      · have hlen1 : s1.length = s0.length := by rw [hEq1]
        have hlt2 : s2.length < s1.length := by omega
        exact PegGt0.seq3 e1 e2 f (ih1.1 c1 eo1 (by rw [← hEq1]))
          (ih2.2.2 s2 c2 eo2 rfl hlt2)
      · rcases h2s with hEq2 | ⟨_, hlt2⟩
        · exact PegGt0.seq1 e1 e2 f (ih1.2.2 s1 c1 eo1 rfl hlt1)
            (ih2.1 c2 eo2 (by rw [← hEq2]))
        · exact PegGt0.seq2 e1 e2 f (ih1.2.2 s1 c1 eo1 rfl hlt1)
            (ih2.2.2 s2 c2 eo2 rfl hlt2)
  have c_choiceFail : ∀ (e1 e2 : PegSym α β γ ε) (s : List (α × Locs))
      (f : Sum γ γ → γ) (fl1 : Locs) (fe1 : ε) (fl2 : Locs) (fe2 : ε),
      PegEval G (s, e1) (.failure fl1 fe1) → PegEval G (s, e2) (.failure fl2 fe2) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl1 fe1 = .success s c eo → Peg0 G e1) ∧
        (isFailure (PegResult.failure fl1 fe1 : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl1 fe1 = .success s' c eo → s'.length < s.length →
            PegGt0 G e1)) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl2 fe2 = .success s c eo → Peg0 G e2) ∧
        (isFailure (PegResult.failure fl2 fe2 : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e2) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl2 fe2 = .success s' c eo → s'.length < s.length →
            PegGt0 G e2)) →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure (maxErr (fl1, fe1) (fl2, fe2)).1
            (maxErr (fl1, fe1) (fl2, fe2)).2 = .success s c eo →
          Peg0 G (.choice e1 e2 f)) ∧
        (isFailure (PegResult.failure (maxErr (fl1, fe1) (fl2, fe2)).1
            (maxErr (fl1, fe1) (fl2, fe2)).2 : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.choice e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure (maxErr (fl1, fe1) (fl2, fe2)).1
              (maxErr (fl1, fe1) (fl2, fe2)).2 = .success s' c eo →
            s'.length < s.length → PegGt0 G (.choice e1 e2 f)) := by
    intro e1 e2 s f fl1 fe1 fl2 fe2 hpe1 hpe2 ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro _
      exact PegFail.choice e1 e2 f (ih1.2.1 (by simp [isFailure]))
        (ih2.2.1 (by simp [isFailure]))
    · intro s' c eo hs _
      cases hs
  have c_choiceSuccess1 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (f : Sum γ γ → γ) (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (s0, e1) (.success s r eo) →
      ((∀ (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s0 c eo' → Peg0 G e1) ∧
        (isFailure (PegResult.success s r eo) = true → PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s' c eo' → s'.length < s0.length →
            PegGt0 G e1)) →
      (∀ (c : γ) (eo' : Option (Locs × ε)),
        PegResult.success s (f (.inl r)) eo = .success s0 c eo' →
          Peg0 G (.choice e1 e2 f)) ∧
        (isFailure (PegResult.success s (f (.inl r)) eo) = true →
          PegFail G (.choice e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s (f (.inl r)) eo = .success s' c eo' →
            s'.length < s0.length → PegGt0 G (.choice e1 e2 f)) := by
    intro e1 e2 s0 f s r eo hpe ih
    refine ⟨?_, ?_, ?_⟩
    · intro c eo' hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨hs', _, _⟩ := hs
      exact Peg0.choice1 e1 e2 f (ih.1 r eo (by rw [hs']))
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo' hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      exact PegGt0.choice1 e1 e2 f (ih.2.2 s r eo rfl hlt)
  have c_choiceSuccess2 : ∀ (e1 e2 : PegSym α β γ ε) (s0 : List (α × Locs))
      (s : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (f : Sum γ γ → γ)
      (fl : Locs) (fe : ε),
      PegEval G (s0, e1) (.failure fl fe) → PegEval G (s0, e2) (.success s r eo) →
      ((∀ (c : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s0 c eo' → Peg0 G e1) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e1) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo' → s'.length < s0.length →
            PegGt0 G e1)) →
      ((∀ (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s0 c eo' → Peg0 G e2) ∧
        (isFailure (PegResult.success s r eo) = true → PegFail G e2) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s r eo = .success s' c eo' → s'.length < s0.length →
            PegGt0 G e2)) →
      (∀ (c : γ) (eo' : Option (Locs × ε)),
        PegResult.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)
            = .success s0 c eo' → Peg0 G (.choice e1 e2 f)) ∧
        (isFailure (PegResult.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)
            : PegResult (List (α × Locs)) γ ε) = true → PegFail G (.choice e1 e2 f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo' : Option (Locs × ε)),
          PegResult.success s (f (.inr r)) (optmax maxErr (some (fl, fe)) eo)
              = .success s' c eo' → s'.length < s0.length →
            PegGt0 G (.choice e1 e2 f)) := by
    intro e1 e2 s0 s r eo f fl fe hpe1 hpe2 ih1 ih2
    refine ⟨?_, ?_, ?_⟩
    · intro c eo' hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨hs', _, _⟩ := hs
      exact Peg0.choice2 e1 e2 f (ih1.2.1 (by simp [isFailure]))
        (ih2.1 r eo (by rw [hs']))
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo' hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      exact PegGt0.choice2 e1 e2 f (ih1.2.1 (by simp [isFailure]))
        (ih2.2.2 s r eo rfl hlt)
  have c_error : ∀ (e : ε) (s : List (α × Locs)),
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.failure (sloc s) e = .success s c eo → Peg0 G (.error e)) ∧
        (isFailure (PegResult.failure (sloc s) e : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G (.error e)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure (sloc s) e = .success s' c eo → s'.length < s.length →
            PegGt0 G (.error e)) := by
    intro e s
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      cases hs
    · intro _
      exact PegFail.error e
    · intro s' c eo hs _
      cases hs
  have c_rpt : ∀ (e : PegSym α β γ ε) (f : List γ → γ) (s : List (α × Locs))
      (s1 : List (α × Locs)) (list : List γ) (err : Locs × ε),
      PegEvalList G (s, e) (s1, list, err) →
      (s1 = s → PegFail G e) ∧ (s1.length < s.length → PegGt0 G e) →
      (∀ (c : γ) (eo : Option (Locs × ε)),
        PegResult.success s1 (f list) (some err) = .success s c eo →
          Peg0 G (.rpt e f)) ∧
        (isFailure (PegResult.success s1 (f list) (some err)) = true →
          PegFail G (.rpt e f)) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.success s1 (f list) (some err) = .success s' c eo →
            s'.length < s.length → PegGt0 G (.rpt e f)) := by
    intro e f s s1 list err hpel ih
    refine ⟨?_, ?_, ?_⟩
    · intro c eo hs
      simp only [PegResult.success.injEq] at hs
      obtain ⟨hs', _, _⟩ := hs
      exact Peg0.rpt e f (ih.1 (by rw [← hs']))
    · intro hf
      simp [isFailure] at hf
    · intro s' c eo hs hlt
      simp only [PegResult.success.injEq] at hs
      obtain ⟨rfl, _, _⟩ := hs
      exact PegGt0.rpt e f (ih.2 hlt)
  have c_listNil : ∀ (e : PegSym α β γ ε) (s : List (α × Locs)) (fl : Locs) (fe : ε),
      PegEval G (s, e) (.failure fl fe) →
      ((∀ (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s c eo → Peg0 G e) ∧
        (isFailure (PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) = true →
          PegFail G e) ∧
        (∀ (s' : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
          PegResult.failure fl fe = .success s' c eo → s'.length < s.length →
            PegGt0 G e)) →
      (s = s → PegFail G e) ∧ (s.length < s.length → PegGt0 G e) := by
    intro e s fl fe hpe ih
    refine ⟨?_, ?_⟩
    · intro _
      exact ih.2.1 (by simp [isFailure])
    · intro hlt
      omega
  have c_listCons : ∀ (e : PegSym α β γ ε) (eo0 : Option (Locs × ε)) (eo : Locs × ε)
      (s0 s1 s2 : List (α × Locs)) (c : γ) (cs : List γ),
      PegEval G (s0, e) (.success s1 c eo0) → PegEvalList G (s1, e) (s2, cs, eo) →
      ((∀ (c' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c eo0 = .success s0 c' eo' → Peg0 G e) ∧
        (isFailure (PegResult.success s1 c eo0) = true → PegFail G e) ∧
        (∀ (s' : List (α × Locs)) (c' : γ) (eo' : Option (Locs × ε)),
          PegResult.success s1 c eo0 = .success s' c' eo' → s'.length < s0.length →
            PegGt0 G e)) →
      (s2 = s1 → PegFail G e) ∧ (s2.length < s1.length → PegGt0 G e) →
      (s2 = s0 → PegFail G e) ∧ (s2.length < s0.length → PegGt0 G e) := by
    intro e eo0 eo s0 s1 s2 c cs hpe hpel ih1 ih2
    have h1s := peg_eval_suffix_cons G s0 e s1 c eo0 hpe
    have h2s := peg_eval_list_suffix_cons G s1 e s2 cs eo hpel
    refine ⟨?_, ?_⟩
    · intro hs2
      have hlen2 : s2.length = s0.length := by rw [hs2]
      rcases h1s with hEq1 | ⟨_, hlt1⟩
      · exact ih2.1 (by rw [hs2, hEq1])
      · rcases h2s with hEq2 | ⟨_, hlt2⟩
        · have hlen12 : s1.length = s2.length := by rw [hEq2]
          omega
        · omega
    · intro hlt
      rcases h1s with hEq1 | ⟨_, hlt1⟩
      · have hlen1 : s1.length = s0.length := by rw [hEq1]
        have hlt2 : s2.length < s1.length := by omega
        exact ih2.2 hlt2
      · exact ih1.2.2 s1 c eo0 rfl hlt1
  constructor
  · intro s0 e r h
    exact PegEval.rec
      (motive_1 := fun a r _ =>
        (∀ (c : γ) (eo : Option (Locs × ε)), r = .success a.1 c eo → Peg0 G a.2) ∧
          (isFailure r = true → PegFail G a.2) ∧
          (∀ (s : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
            r = .success s c eo → s.length < a.1.length → PegGt0 G a.2))
      (motive_2 := fun a res _ =>
        (res.1 = a.1 → PegFail G a.2) ∧ (res.1.length < a.1.length → PegGt0 G a.2))
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h
  · intro s0 e s rl err h
    exact PegEvalList.rec
      (motive_1 := fun a r _ =>
        (∀ (c : γ) (eo : Option (Locs × ε)), r = .success a.1 c eo → Peg0 G a.2) ∧
          (isFailure r = true → PegFail G a.2) ∧
          (∀ (s : List (α × Locs)) (c : γ) (eo : Option (Locs × ε)),
            r = .success s c eo → s.length < a.1.length → PegGt0 G a.2))
      (motive_2 := fun a res _ =>
        (res.1 = a.1 → PegFail G a.2) ∧ (res.1.length < a.1.length → PegGt0 G a.2))
      c_empty c_nt c_anySuccess c_anyFailure c_tokSuccess c_tokFailureF c_tokFailureEof
      c_notSuccess c_notFailure c_seqFail1 c_seqFail2 c_seqSuccess
      c_choiceFail c_choiceSuccess1 c_choiceSuccess2 c_error c_rpt c_listNil c_listCons h

/-- Original `lemma4_1a` (`pegScript.sml:377`): the `lemma4_1a0` facts with
    each conclusion's premise pulled into conjunctive form. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "lemma4_1a"]
theorem lemma4_1a {α β γ ε : Type} (G : Peg α β γ ε) :
    ((∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (c : γ) (eo : Option (Locs × ε)),
        PegEval G (s0, e) (.success s0 c eo) → Peg0 G e) ∧
      (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε)
        (r : PegResult (List (α × Locs)) γ ε),
        PegEval G (s0, e) r → isFailure r = true → PegFail G e) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (c : γ)
        (eo : Option (Locs × ε)),
        PegEval G (s0, e) (.success s c eo) → s.length < s0.length → PegGt0 G e) ∧
      (∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (rl : List γ) (err : Locs × ε),
        PegEvalList G (s0, e) (s0, rl, err) → PegFail G e) ∧
      ∀ (s0 : List (α × Locs)) (e : PegSym α β γ ε) (s : List (α × Locs)) (rl : List γ)
        (err : Locs × ε),
        PegEvalList G (s0, e) (s, rl, err) → s.length < s0.length → PegGt0 G e := by
  obtain ⟨h1, h2⟩ := lemma4_1a0 G
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro s0 e c eo h
    exact (h1 s0 e (.success s0 c eo) h).1 c eo rfl
  · intro s0 e r h his
    exact (h1 s0 e r h).2.1 his
  · intro s0 e s c eo h hlt
    exact (h1 s0 e (.success s c eo) h).2.2 s c eo rfl hlt
  · intro s0 e rl err h
    exact (h2 s0 e s0 rl err h).1 rfl
  · intro s0 e s rl err h hlt
    exact (h2 s0 e s rl err h).2 hlt

/-- Original `reducing_peg_eval_makes_list` (`pegScript.sml:456`): a
    non-`peg0` expression whose evaluation is total on shorter inputs always
    has a repetition-list result.  HOL marks this theorem `[local]`, so it is
    not exported and has no typed capture. -/
theorem reducing_peg_eval_makes_list {α β γ ε : Type} (G : Peg α β γ ε)
    (e : PegSym α β γ ε) (n : Nat) :
    (∀ (s : List (α × Locs)), s.length < n → ∃ r, PegEval G (s, e) r) →
    (Peg0 G e → False) → ∀ (s0 : List (α × Locs)), s0.length < n →
      ∃ (s' : List (α × Locs)) (rl : List γ) (err : Locs × ε),
        PegEvalList G (s0, e) (s', rl, err) := by
  intro hsmall hnotpeg0 s0 hlen
  suffices H : ∀ (m : Nat), ∀ (t : List (α × Locs)), t.length = m → t.length < n →
      ∃ (s' : List (α × Locs)) (rl : List γ) (err : Locs × ε),
        PegEvalList G (t, e) (s', rl, err) by
    exact H s0.length s0 rfl hlen
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htlen htlt
    obtain ⟨r, hr⟩ := hsmall t htlt
    rcases r with ⟨s1, c, eo⟩ | ⟨fl, fe⟩
    · have hne : s1 ≠ t := by
        intro hEq
        rw [hEq] at hr
        exact hnotpeg0 ((lemma4_1a G).1.1 t e c eo hr)
      rcases peg_eval_suffix_cons G t e s1 c eo hr with hEq | ⟨_, hlt2⟩
      · exact absurd hEq.symm hne
      · obtain ⟨s2, rl, err, hlist⟩ := ih s1.length (by omega) s1 rfl (by omega)
        exact ⟨s2, c :: rl, err, PegEvalList.listCons e eo err t s1 s2 c rl hr hlist⟩
    · exact ⟨t, [], (fl, fe), PegEvalList.listNil e t fl fe hr⟩

/-- Original `peg_eval_total` (`pegScript.sml:468`): every expression reachable
    in a well-formed grammar has a parse result at every input.  The
    `[Nonempty γ]` instance renders the total `FAPPLY` that the reviewed
    `Gexprs` applies through `holFrange`. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_eval_total"
  (total_function_inhabitants := [γ])]
theorem peg_eval_total {α β γ ε : Type} [Nonempty γ] (G : Peg α β γ ε) :
    wfG G → ∀ (s : List (α × Locs)) (e : PegSym α β γ ε), e ∈ Gexprs G →
      ∃ r, PegEval G (s, e) r := by
  intro hwf
  suffices H : ∀ (m : Nat), ∀ (s : List (α × Locs)), s.length = m →
      ∀ (e : PegSym α β γ ε), e ∈ Gexprs G → ∃ r, PegEval G (s, e) r by
    intro s e he
    exact H s.length s rfl e he
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hslen e he
    have hwpe : WfPeg G e := hwf e he
    revert he
    induction hwpe with
    | nt n' f rule hlook hrule ihw =>
      intro he
      have hfr : rule ∈ holFrange G.rules := (inFrangeFlookup G.rules rule).2 ⟨n', hlook⟩
      have hmem : rule ∈ Gexprs G := by
        rw [Gexprs]
        exact Set.mem_sUnion.2
          ⟨subexprs rule,
            Set.mem_image_of_mem subexprs (Set.mem_insert_of_mem _ hfr),
            subexprs_included rule⟩
      obtain ⟨res, hres⟩ := ihw hmem
      exact ⟨resultmap f res, PegEval.nt n' s f rule res hlook hres⟩
    | empty c =>
      intro _
      exact ⟨.success s c none, PegEval.empty s c⟩
    | any f =>
      intro _
      cases s with
      | nil => exact ⟨.failure eof G.anyEof, PegEval.anyFailure f⟩
      | cons h t => exact ⟨.success t (f h) none, PegEval.anySuccess h t f⟩
    | tok t' f =>
      intro _
      cases s with
      | nil => exact ⟨.failure eof G.tokEof, PegEval.tokFailureEof t' f⟩
      | cons h t =>
        cases hp : t' h.1 with
        | true => exact ⟨.success t (f h) none, PegEval.tokSuccess h t t' f hp⟩
        | false => exact ⟨.failure h.2 G.tokFalse, PegEval.tokFailureF h t t' f hp⟩
    | error e' =>
      intro _
      exact ⟨.failure (sloc s) e', PegEval.error e' s⟩
    | not e' c hwf_e ihw =>
      intro he
      have hmem : e' ∈ Gexprs G :=
        (IN_Gexprs_E e' c G e' e' (fun a b => a) (Sum.elim id id)
          (fun _ => Classical.arbitrary γ)).1 he
      obtain ⟨res, hres⟩ := ihw hmem
      rcases res with ⟨s1, c1, eo⟩ | ⟨fl, fe⟩
      · exact ⟨.failure (sloc s) G.notFail,
          PegEval.notFailure e' s (.success s1 c1 eo) c hres rfl⟩
      · exact ⟨.success s c none, PegEval.notSuccess e' s c (.failure fl fe) hres rfl⟩
    | seq e1 e2 f hwf1 hwf2 ih1 ih2 =>
      intro he
      obtain ⟨he1, he2⟩ :=
        (IN_Gexprs_E e1 (Classical.arbitrary γ) G e1 e2 f (Sum.elim id id)
          (fun _ => Classical.arbitrary γ)).2.1 he
      obtain ⟨res, hres⟩ := ih1 he1
      rcases res with ⟨s1, c1, eo⟩ | ⟨fl, fe⟩
      · by_cases hEq : s1 = s
        · rw [hEq] at hres
          have hp0 : Peg0 G e1 := (lemma4_1a G).1.1 s e1 c1 eo hres
          obtain ⟨res2, hres2⟩ := ih2 hp0 he2
          rcases res2 with ⟨s2, c2, eo2⟩ | ⟨fl2, fe2⟩
          · exact ⟨.success s2 (f c1 c2) eo2,
              PegEval.seqSuccess e1 e2 s s s2 c1 c2 f eo eo2 hres hres2⟩
          · exact ⟨.failure fl2 fe2,
              PegEval.seqFail2 e1 e2 f s eo s c1 fl2 fe2 hres hres2⟩
        · have hlt : s1.length < s.length := by
            rcases peg_eval_suffix_cons G s e1 s1 c1 eo hres with hEq2 | ⟨_, hlt2⟩
            · exact absurd hEq2.symm hEq
            · exact hlt2
          obtain ⟨res2, hres2⟩ := ih s1.length (by omega) s1 rfl e2 he2
          rcases res2 with ⟨s2, c2, eo2⟩ | ⟨fl2, fe2⟩
          · exact ⟨.success s2 (f c1 c2) eo2,
              PegEval.seqSuccess e1 e2 s s1 s2 c1 c2 f eo eo2 hres hres2⟩
          · exact ⟨.failure fl2 fe2,
              PegEval.seqFail2 e1 e2 f s eo s1 c1 fl2 fe2 hres hres2⟩
      · exact ⟨.failure fl fe, PegEval.seqFail1 e1 e2 s f fl fe hres⟩
    | choice e1 e2 f hwf1 hwf2 ih1 ih2 =>
      intro he
      obtain ⟨he1, he2⟩ :=
        (IN_Gexprs_E e1 (Classical.arbitrary γ) G e1 e2 (fun a b => a) f
          (fun _ => Classical.arbitrary γ)).2.2.1 he
      obtain ⟨res1, hres1⟩ := ih1 he1
      rcases res1 with ⟨s1, c1, eo1⟩ | ⟨fl1, fe1⟩
      · exact ⟨.success s1 (f (.inl c1)) eo1,
          PegEval.choiceSuccess1 e1 e2 s f s1 c1 eo1 hres1⟩
      · obtain ⟨res2, hres2⟩ := ih2 he2
        rcases res2 with ⟨s2, c2, eo2⟩ | ⟨fl2, fe2⟩
        · exact ⟨.success s2 (f (.inr c2)) (optmax maxErr (some (fl1, fe1)) eo2),
            PegEval.choiceSuccess2 e1 e2 s s2 c2 eo2 f fl1 fe1 hres1 hres2⟩
        · exact ⟨.failure (maxErr (fl1, fe1) (fl2, fe2)).1
              (maxErr (fl1, fe1) (fl2, fe2)).2,
            PegEval.choiceFail e1 e2 s f fl1 fe1 fl2 fe2 hres1 hres2⟩
    | rpt e' f hwf_e hnotpeg0 ihw =>
      intro he
      have hmem : e' ∈ Gexprs G :=
        (IN_Gexprs_E e' (Classical.arbitrary γ) G e' e' (fun a b => a) (Sum.elim id id)
          f).2.2.2 he
      obtain ⟨res, hres⟩ := ihw hmem
      rcases res with ⟨s1, c1, eo⟩ | ⟨fl, fe⟩
      · have hne : s1 ≠ s := by
          intro hEq
          rw [hEq] at hres
          exact hnotpeg0 ((lemma4_1a G).1.1 s e' c1 eo hres)
        have hlt : s1.length < s.length := by
          rcases peg_eval_suffix_cons G s e' s1 c1 eo hres with hEq2 | ⟨_, hlt2⟩
          · exact absurd hEq2.symm hne
          · exact hlt2
        obtain ⟨s2, rl, err, hlist⟩ :=
          reducing_peg_eval_makes_list G e' s.length
            (fun t ht => ih t.length (by omega) t rfl e' hmem) hnotpeg0 s1 hlt
        have hlist' : PegEvalList G (s, e') (s2, c1 :: rl, err) :=
          PegEvalList.listCons e' eo err s s1 s2 c1 rl hres hlist
        exact ⟨.success s2 (f (c1 :: rl)) (some err),
          PegEval.rpt e' f s s2 (c1 :: rl) err hlist'⟩
      · exact ⟨.success s (f []) (some (fl, fe)),
          PegEval.rpt e' f s s [] (fl, fe) (PegEvalList.listNil e' s fl fe hres)⟩

/-- Original `peg_badrpt` (`pegScript.sml:236`): an expression that succeeds
    without consuming input cannot be repeated, because the repetition would
    need an unbounded list of zero-width steps. -/
@[hol "HOL/examples/formal-languages/context-free/pegScript.sml" "peg_badrpt"]
theorem peg_badrpt {α β γ ε : Type} (G : Peg α β γ ε) (s0 : List (α × Locs))
    (e : PegSym α β γ ε) (r : γ) (eo : Option (Locs × ε)) (f : List γ → γ) :
    PegEval G (s0, e) (.success s0 r eo) →
      ∀ r' : PegResult (List (α × Locs)) γ ε, ¬ PegEval G (s0, .rpt e f) r' := by
  intro h r' h'
  have key : ∀ (s : List (α × Locs)) (srl : List (α × Locs) × List γ × (Locs × ε)),
      PegEvalList G (s, e) srl → e = e → s = s0 → False := by
    intro s srl hpl
    exact PegEvalList.rec
      (motive_1 := fun _ _ _ => True)
      (motive_2 := fun a _ _ => a.2 = e → a.1 = s0 → False)
      (fun s c => trivial)
      (fun n s f rule res hlook hpe ih => trivial)
      (fun h t f => trivial)
      (fun f => trivial)
      (fun e t P f hp => trivial)
      (fun h t P f hp => trivial)
      (fun P f => trivial)
      (fun e s c fr hpe hif ih => trivial)
      (fun e s r c hpe his ih => trivial)
      (fun e1 e2 s f fl fe hpe ih => trivial)
      (fun e1 e2 f s0' eo s1 c1 fl fe hpe1 hpe2 ih1 ih2 => trivial)
      (fun e1 e2 s0' s1 s2 c1 c2 f eo1 eo2 hpe1 hpe2 ih1 ih2 => trivial)
      (fun e1 e2 s f fl1 fe1 fl2 fe2 hpe1 hpe2 ih1 ih2 => trivial)
      (fun e1 e2 s0' f s r eo hpe ih => trivial)
      (fun e1 e2 s0' s r eo f fl fe hpe1 hpe2 ih1 ih2 => trivial)
      (fun e s => trivial)
      (fun e f s s1 list err hpel ih => trivial)
      (fun e' s fl fe hpe ih he' hs => by
        have he'' : e' = e := he'
        have hs' : s = s0 := hs
        rw [he'', hs'] at hpe
        have hbad : (.failure fl fe : PegResult (List (α × Locs)) γ ε) = .success s0 r eo :=
          ((peg_deterministic G).1 s0 e (.success s0 r eo) h (.failure fl fe)).1 hpe
        cases hbad)
      (fun e' eo0 eo' s0' s1 s2 c cs hpe hpel ih1 ih2 he' hs => by
        have he'' : e' = e := he'
        have hs' : s0' = s0 := hs
        rw [he'', hs'] at hpe
        have heq : (.success s1 c eo0 : PegResult (List (α × Locs)) γ ε) = .success s0 r eo :=
          ((peg_deterministic G).1 s0 e (.success s0 r eo) h (.success s1 c eo0)).1 hpe
        simp only [PegResult.success.injEq] at heq
        obtain ⟨hs1, _, _⟩ := heq
        exact ih2 he'' hs1)
      hpl
  rcases (peg_eval_rpt G s0 e f r').1 h' with ⟨i, l, err, hpel, _⟩
  exact key s0 (i, l, err) hpel rfl rfl

end Flapjack.Misc.Peg
