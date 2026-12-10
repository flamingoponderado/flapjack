module

public import Flapjack.Misc.Peg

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

end Flapjack.Misc.Peg
