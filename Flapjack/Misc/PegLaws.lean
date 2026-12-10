module

public import Flapjack.Misc.Peg

@[expose] public section

/-! `pegScript.sml`'s determinism law: the PEG evaluation relation is a
function.  The two relations are proved together by the mutual induction
principle of the inductive block (HOL's `peg_eval_strongind'`), and the
characterisation theorems invert each constructor. -/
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

end Flapjack.Misc.Peg
