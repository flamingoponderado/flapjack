module

public import Flapjack.CakeParser.PegSimp
public import Flapjack.CakeParser.PegFirstSets
public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Generic compositional extension predicates and closure lemmas for PEG
symbol evaluation under appending a fixed suffix.  These are Flapjack proof
infrastructure for the ordered-choice/sequence rules of PEG correctness
proofs; no separate HOL declaration. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- A symbol succeeds on `i0 ++ sfx` whenever it succeeds on `i0`, provided
    its parsed tail satisfies `P`; result and error are preserved. -/
def PegSuccExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (P : List (α × Locs) → Prop)
    (s : PegSym α β γ ε) : Prop :=
  ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
    P i → PegEval G (i0, s) (.success i r eo) →
      PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo)

/-- A symbol keeps the same failure on `i0 ++ sfx` whenever it fails on `i0`. -/
def PegFailExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (s : PegSym α β γ ε) : Prop :=
  ∀ (fl : Locs) (fe : ε),
    PegEval G (i0, s) (.failure fl fe) →
      PegEval G (i0 ++ sfx, s) (.failure fl fe)

/-- Result-preserving success extension, with the error left existential. -/
def PegSuccResultExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (P : List (α × Locs) → Prop)
    (s : PegSym α β γ ε) : Prop :=
  ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
    P i → PegEval G (i0, s) (.success i r eo) →
      ∃ eo', PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo')

/-- Failure-existence extension, with fresh failure fields. -/
def PegFailResultExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (s : PegSym α β γ ε) : Prop :=
  ∀ (fl : Locs) (fe : ε),
    PegEval G (i0, s) (.failure fl fe) →
      ∃ fl' fe', PegEval G (i0 ++ sfx, s) (.failure fl' fe')

theorem pegFailExt_tok {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)}
    (p : α → Bool) (f : α × Locs → γ) (hne : i0 ≠ []) :
    PegFailExt G i0 sfx (.tok p f) := by
  intro fl fe h
  rw [peg_eval_tok_NONE] at h ⊢
  rcases h with ⟨hd, rest, hi0, hfl, hfe, hP⟩ | ⟨hi0, hfl, hfe⟩
  · refine Or.inl ⟨hd, rest ++ sfx, ?_, hfl, hfe, hP⟩
    rw [hi0]
    rfl
  · exact absurd hi0 hne

theorem tokeq_failure_cons_extend {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {t : Token} {tk : Token} {l : Locs} {rest : List (Token × Locs)}
    {fl : Locs} {fe : ε} {sfx : List (Token × Locs)}
    (h : PegEval G ((tk, l) :: rest, tokeq t) (.failure fl fe)) :
    PegEval G (((tk, l) :: rest) ++ sfx, tokeq t) (.failure fl fe) := by
  change PegEval G ((tk, l) :: rest,
    .tok (fun x : Token => decide (x = t)) (mktokLf (β := β) (loc := Locs)))
    (.failure fl fe) at h
  change PegEval G (((tk, l) :: rest) ++ sfx,
    .tok (fun x : Token => decide (x = t)) (mktokLf (β := β) (loc := Locs)))
    (.failure fl fe)
  exact pegFailExt_tok _ _ (by simp) fl fe h

theorem pegSuccExt_seql_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)}
    {P Q : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ}
    (hhs : PegSuccExt G i0 sfx Q h)
    (hQ : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1)
    (hts : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) →
      PegSuccExt G i1 sfx P (seqlCml t id)) :
    PegSuccExt G i0 sfx P (seqlCml (h :: t) f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_cons_some] at h ⊢
  obtain ⟨i1, rh, rt, eo1, h1, h2, rfl⟩ := h
  have h1ext := hhs i1 rh eo1 (hQ i1 rh eo1 h1) h1
  have h2ext := (hts i1 rh eo1 h1) i rt eo hP h2
  exact ⟨i1 ++ sfx, rh, rt, eo1, h1ext, h2ext, rfl⟩

theorem pegSuccResultExt_seql_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P Q : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ}
    (hhs : PegSuccResultExt G i0 sfx Q h)
    (hQ : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1)
    (hts : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) →
      PegSuccResultExt G i1 sfx P (seqlCml t id)) :
    PegSuccResultExt G i0 sfx P (seqlCml (h :: t) f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, h1, h2, rfl⟩ := h
  obtain ⟨eo1', h1ext⟩ := hhs i1 rh eo1 (hQ i1 rh eo1 h1) h1
  obtain ⟨eo2', h2ext⟩ := (hts i1 rh eo1 h1) i rt eo hP h2
  refine ⟨eo2', ?_⟩
  exact (pegEval_seqlCml_cons_some _ _ _ _ _ _ _ _).mpr
    ⟨i1 ++ sfx, rh, rt, eo1', h1ext, h2ext, rfl⟩

theorem pegSuccResultExt_of_pointwise {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    (h : ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (i0, s) (.success i r eo) →
        PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo)) :
    PegSuccResultExt G i0 sfx (fun _ => True) s := by
  intro i r eo _ hpe
  exact ⟨eo, h i r eo hpe⟩

theorem pegSuccExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} {f : List δ → List δ}
    (hs : PegSuccExt G i0 sfx P s) :
    PegSuccExt G i0 sfx P (seqlCml [s] f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_single] at h ⊢
  obtain ⟨i1, rh, eo1, h1, hi, hr, heo⟩ := h
  subst i
  subst r
  subst eo
  refine ⟨i1 ++ sfx, rh, eo1, ?_, rfl, rfl, rfl⟩
  exact hs i1 rh eo1 hP h1

theorem pegSuccResultExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} {f : List δ → List δ}
    (hs : PegSuccResultExt G i0 sfx P s) :
    PegSuccResultExt G i0 sfx P (seqlCml [s] f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_single] at h
  obtain ⟨i1, rh, eo1, h1, hi, hr, heo⟩ := h
  subst i
  subst r
  subst eo
  obtain ⟨eo', h1'⟩ := hs i1 rh eo1 hP h1
  refine ⟨none, ?_⟩
  rw [pegEval_seqlCml_single]
  exact ⟨i1 ++ sfx, rh, eo', h1', rfl, rfl, rfl⟩

theorem pegSuccResultExt_tokeq {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {i0 sfx : List (Token × Locs)} {P : List (Token × Locs) → Prop}
    {t : Token} :
    PegSuccResultExt G i0 sfx P (tokeq t) := by
  intro i r eo _ h
  rw [pegEval_tokeq_success] at h
  obtain ⟨l, rest, hi0, hi, hr, heo⟩ := h
  subst i0
  subst i
  subst r
  subst eo
  refine ⟨none, ?_⟩
  rw [pegEval_tokeq_success]
  exact ⟨l, rest ++ sfx, by simp, rfl, rfl, rfl⟩

/-- Side condition for extending a nonterminal success: the result tail and
    the suffix both start with tokens in the nonterminal's stopper set. -/
def StopCondition (N : Nonterminal) (sfx : List (Token × Locs))
    (i : List (Token × Locs)) : Prop :=
  (i ≠ [] → (holHd i).1 ∈ stoppers N) ∧
    (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)

theorem pegRespectsFirstSetsFailure {N : Nonterminal}
    {tk : Token} {l : Locs} {rest sfx : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (hnotPeg : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmemG : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: (rest ++ sfx), pnt N)
      (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets (mkNT N) (rest ++ sfx) tk l
    ⟨hnot, hnotPeg, hmemG⟩
  exact ⟨fl, fe, by simpa [pnt] using hf⟩

theorem try_pnt_tokeq_succ_result {N : Nonterminal} {t : Token}
    (base i1 sfx : List (Token × Locs))
    (hnotPeg : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmemG : (.nt (mkNT N) id) ∈ Gexprs cmlPEG)
    (hnotin : t ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (htmem : t ∈ stoppers N)
    (hmono : ∀ (j : List (Token × Locs)), j.length < base.length →
      ∀ (i : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        StopCondition N sfx i →
        PegEval cmlPEG (j, pnt N) (.success i r eo) →
        PegEval cmlPEG (j ++ sfx, pnt N) (.success (i ++ sfx) r eo))
    (hi1_lt : i1.length < base.length)
    (i : List (Token × Locs)) (rt : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i1, seqlCml [tryCml (pnt N), tokeq t] id)
      (.success i rt eo)) :
    ∃ eo', PegEval cmlPEG (i1 ++ sfx,
      seqlCml [tryCml (pnt N), tokeq t] id) (.success (i ++ sfx) rt eo') := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨iTry, rtry, rtTail, eoTry, htry, hrbTail, hr⟩ := h
  rw [pegEval_seqlCml_single] at hrbTail
  obtain ⟨i2, rr, eo2, hrb, hi2, hrtTail, heoTail⟩ := hrbTail
  rw [pegEval_tokeq_success] at hrb
  obtain ⟨l1, rest1, hirb, hirb_tail, hrr, heo_rb⟩ := hrb
  have hi_rest1 : i = rest1 := by rw [hi2, hirb_tail]
  rw [peg_try_success_iff] at htry
  rcases htry with ⟨fl, fe, hfail, hiTry_eq, hrtry, _⟩ |
    ⟨iP, rP, eoP, hpat, hiTry_eq, hrtry, _⟩
  · have hi1_rb : i1 = (t, l1) :: rest1 := by
      rw [← hiTry_eq]
      exact hirb
    obtain ⟨fl', fe', hfailExt⟩ :=
      pegRespectsFirstSetsFailure (N := N) (tk := t) (l := l1)
        (rest := rest1) (sfx := sfx) hnotin hnotPeg hmemG
    have hfailExt' : PegEval cmlPEG (i1 ++ sfx, pnt N) (.failure fl' fe') := by
      rw [hi1_rb]
      exact hfailExt
    have htryExt : PegEval cmlPEG (i1 ++ sfx, tryCml (pnt N))
        (.success (i1 ++ sfx) [] (some (fl', fe'))) :=
      peg_try_success_of_fail cmlPEG (pnt N) hfailExt'
    have hrbExt : PegEval cmlPEG (i1 ++ sfx, tokeq t)
        (.success (i ++ sfx) rr none) := by
      rw [hi1_rb, hi_rest1]
      simpa [hrr] using pegEval_tokeq_self cmlPEG t l1 (rest1 ++ sfx)
    have htailExt : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tokeq t] id) (.success (i ++ sfx) rr none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq t) id hrbExt
      simpa using hs
    refine ⟨none, ?_⟩
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, [], rr, some (fl', fe'), htryExt, htailExt, ?_⟩
    rw [hr, hrtTail, hrtry]
    simp
  · have hiP_rb : iP = (t, l1) :: rest1 := by
      rw [← hiTry_eq]
      exact hirb
    have hPstop : StopCondition N sfx iP := by
      constructor
      · intro _
        rw [hiP_rb]
        simpa [holHd] using htmem
      · intro hh
        rw [hiP_rb] at hh
        exact absurd hh.1 (by simp)
    have hpatExt := hmono i1 hi1_lt iP rP eoP hPstop hpat
    have htryExt : PegEval cmlPEG (i1 ++ sfx, tryCml (pnt N))
        (.success (iP ++ sfx) rP eoP) :=
      peg_try_success_of_success cmlPEG (pnt N) hpatExt
    have hrbExt : PegEval cmlPEG (iP ++ sfx, tokeq t)
        (.success (i ++ sfx) rr none) := by
      rw [hiP_rb, hi_rest1]
      simpa [hrr] using pegEval_tokeq_self cmlPEG t l1 (rest1 ++ sfx)
    have htailExt : PegEval cmlPEG (iP ++ sfx,
        seqlCml [tokeq t] id) (.success (i ++ sfx) rr none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq t) id hrbExt
      simpa using hs
    refine ⟨none, ?_⟩
    rw [pegEval_seqlCml_cons_some]
    refine ⟨iP ++ sfx, rP, rr, eoP, htryExt, htailExt, ?_⟩
    rw [hr, hrtTail, hrtry]
    simp

theorem pegSuccExt_tokeq {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {i0 sfx : List (Token × Locs)} {P : List (Token × Locs) → Prop}
    {t : Token} :
    PegSuccExt G i0 sfx P (tokeq t) := by
  intro i r eo _ h
  rw [pegEval_tokeq_success] at h
  obtain ⟨l, rest, hi0, hi, hr, heo⟩ := h
  subst i0
  subst i
  subst r
  subst eo
  rw [pegEval_tokeq_success]
  exact ⟨l, rest ++ sfx, by simp, rfl, rfl, rfl⟩

theorem tokeq_pnt_tokeq_seql_succ_result {N : Nonterminal} {t1 t2 : Token}
    {f : List CmlPT → List CmlPT}
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (htmem : t2 ∈ stoppers N)
    (hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
      ∀ (i : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        StopCondition N sfx i →
        PegEval cmlPEG (j, pnt N) (.success i r eo) →
        PegEval cmlPEG (j ++ sfx, pnt N) (.success (i ++ sfx) r eo))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, pnt N, tokeq t2] f)
      (.success i r eo)) :
    ∃ eo', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [tokeq t1, pnt N, tokeq t2] f) (.success (i ++ sfx) r eo') := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, h1, hrest, hr⟩ := h
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨i2, rp, rt2, eo4, hpat, hrest2, hrt⟩ := hrest
  rw [pegEval_seqlCml_single] at hrest2
  obtain ⟨i3, rr, eo5, hrpar, hi3, hrt2, _⟩ := hrest2
  have h1Orig := h1
  rw [pegEval_tokeq_success] at h1Orig
  obtain ⟨l1, rest1, hi0eq, hi1eq, _, _⟩ := h1Orig
  have hi1_lt : i1.length < i0.length := by
    rw [hi0eq, hi1eq]
    simp
  have h1ext : PegEval cmlPEG (i0 ++ sfx, tokeq t1)
      (.success (i1 ++ sfx) rh eo1) :=
    (pegSuccExt_tokeq (G := cmlPEG) (P := fun _ => True)
      (i0 := i0) (sfx := sfx) (t := t1)) i1 rh eo1 trivial h1
  have hrparOrig := hrpar
  rw [pegEval_tokeq_success] at hrparOrig
  obtain ⟨l2, rest2, hi2eq, _, _, _⟩ := hrparOrig
  have hPstop : StopCondition N sfx i2 := by
    constructor
    · intro _
      rw [hi2eq]
      simpa [holHd] using htmem
    · intro hh
      rw [hi2eq] at hh
      exact absurd hh.1 (by simp)
  have hpatExt := hmono i1 hi1_lt i2 rp eo4 hPstop hpat
  have hrparExt : PegEval cmlPEG (i2 ++ sfx, tokeq t2)
      (.success (i3 ++ sfx) rr eo5) :=
    (pegSuccExt_tokeq (G := cmlPEG) (P := fun _ => True)
      (i0 := i2) (sfx := sfx) (t := t2)) i3 rr eo5 trivial hrpar
  have hrparExt' : PegEval cmlPEG (i2 ++ sfx, tokeq t2)
      (.success (i ++ sfx) rr eo5) := by
    rw [hi3]
    exact hrparExt
  have htailExt : PegEval cmlPEG (i2 ++ sfx, seqlCml [tokeq t2] id)
      (.success (i ++ sfx) rr none) := by
    have hs := peg_seql_single_success cmlPEG (tokeq t2) id hrparExt'
    simpa using hs
  have hrestExt : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [pnt N, tokeq t2] id) (.success (i ++ sfx) rt none) := by
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i2 ++ sfx, rp, rr, eo4, hpatExt, htailExt, ?_⟩
    simp [hrt, hrt2]
  refine ⟨none, ?_⟩
  rw [pegEval_seqlCml_cons_some]
  refine ⟨i1 ++ sfx, rh, rt, eo1, h1ext, hrestExt, ?_⟩
  exact hr

theorem pegEval_seqlCml_success_error_none {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {l : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ} {i0 i : List (α × Locs)} {r : List δ}
    {eo : Option (Locs × ε)}
    (h : PegEval G (i0, seqlCml l f) (.success i r eo)) : eo = none := by
  induction l generalizing i0 i r f with
  | nil =>
    rw [pegEval_seqlCml_nil] at h
    exact h.2.2
  | cons s t ih =>
    rw [pegEval_seqlCml_cons_some] at h
    obtain ⟨i1, rh, rt, eo1, _, htail, _⟩ := h
    exact ih htail

theorem tokeq_seql_two_succ {t1 t2 : Token}
    {f : List CmlPT → List CmlPT}
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, tokeq t2] f)
      (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx,
      seqlCml [tokeq t1, tokeq t2] f) (.success (i ++ sfx) r eo) := by
  have hhead : PegSuccExt cmlPEG i0 sfx (fun _ => True) (tokeq t1) :=
    pegSuccExt_tokeq (G := cmlPEG) (i0 := i0) (sfx := sfx)
      (P := fun _ => True) (t := t1)
  have htail : ∀ i1 r1 eo1, PegEval cmlPEG (i0, tokeq t1) (.success i1 r1 eo1) →
      PegSuccExt cmlPEG i1 sfx (fun _ => True)
        (seqlCml [tokeq t2] id) := by
    intro i1 _ _ _
    exact pegSuccExt_seql_single (P := fun _ => True)
      (pegSuccExt_tokeq (G := cmlPEG) (i0 := i1) (sfx := sfx)
        (P := fun _ => True) (t := t2))
  have hres := pegSuccExt_seql_cons (G := cmlPEG) (i0 := i0) (sfx := sfx)
    (P := fun _ => True) (Q := fun _ => True) (h := tokeq t1)
    (t := [tokeq t2]) (f := f) hhead (fun _ _ _ _ => trivial) htail
  exact hres i r eo trivial h

theorem tok_fail_pred {p : Token → Bool} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hP : p tk = false) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, .tok p mktokLf)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_tok_failure_of_false cmlPEG (f := mktokLf) hP⟩

theorem tokeq_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, tokeq t) (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, pegEval_tokeq_failure_ne (G := cmlPEG) t hne⟩

theorem seql_tok_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (tail : List CmlRule)
    (f : List CmlPT → List CmlPT) (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, seqlCml (tokeq t :: tail) f)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_seql_tok_fail_of_ne t tail f hne⟩

theorem tok_list_success_append
    {p : Token → Bool} {f : Token × Locs → List CmlPT}
    {tk : Token} {l : Locs} {rest i : List (Token × Locs)}
    {r0 : List CmlPT} {eo : Option (Locs × List HolChar)}
    {sfx : List (Token × Locs)}
    (h : PegEval cmlPEG (((tk, l) :: rest), .tok p f) (.success i r0 eo)) :
    p tk = true ∧ i = rest ∧ r0 = f (tk, l) ∧
      PegEval cmlPEG (((tk, l) :: rest) ++ sfx, .tok p f)
        (.success (i ++ sfx) r0 none) := by
  rw [peg_eval_tok_SOME] at h
  obtain ⟨h0, l0, hP, hi0, hr0, heo0⟩ := h
  have hcons := (List.cons.injEq _ _ _ _).mp hi0
  obtain ⟨hpair, hrest⟩ := hcons
  obtain ⟨htk, hl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpair
  have hP' : p tk = true := by simpa [← htk, ← hl] using hP
  have hr0' : r0 = f (tk, l) := by simpa [← htk, ← hl] using hr0
  refine ⟨hP', hrest.symm, hr0', ?_⟩
  have ht : PegEval cmlPEG ((tk, l) :: (rest ++ sfx), .tok p f)
      (.success (rest ++ sfx) (f (tk, l)) none) := by
    apply PegEval.tokSuccess
    exact hP'
  simpa [hrest.symm, hr0'] using ht

theorem trySep_succ {Head Tail N : Nonterminal} {sep : Token}
    (hsub : stoppers N ⊆ stoppers Head)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepHead : sep ∈ stoppers Head) (hsepNot : sep ∉ stoppers N)
    (hnotHead : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hlook : cmlPEG.rules.lookup (mkNT N) =
      some (seqlCml [pnt Head, tryCml (seqlCml [tokeq sep, pnt Tail] id)]
        (bindNT N)))
    (i0 sfx : List (Token × Locs)) (i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers N)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hHead : PegSuccExt cmlPEG i0 sfx (StopCondition Head sfx) (pnt Head))
    (tailMono : ∀ (i2 i : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs)),
      i2.length < i0.length →
      (i ≠ [] → (holHd i).1 ∈ stoppers Tail) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail) →
      PegEval cmlPEG (i2, pnt Tail) (.success i r eo) →
      PegEval cmlPEG (i2 ++ sfx, pnt Tail) (.success (i ++ sfx) r eo))
    (h : PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id)
      (.success (i ++ sfx) r eo) := by
  have hpe := peg_nt_rule_eval hlook h
  simp [peg_step] at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, rt, ⟨eot, htry⟩, heo, hr⟩ := hpe
  apply peg_nt_of_rule hlook
  simp [peg_step]
  rcases htry with ⟨fl, fe, _hin, hi_eq, hrt0, _heot⟩ |
    ⟨i2, l, hi1, rt2, ⟨eo2, hnt1⟩, _heot, hrt_eq⟩
  · have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers N := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi_eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi_eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N := by
      intro hh
      exact hstx ⟨by simpa [hi_eq] using hh.1, hh.2⟩
    have hstHead : StopCondition Head sfx i1 :=
      ⟨fun hne => hsub (hst1 hne), fun hh => hsub (hstx1 hh)⟩
    have h1ext := hHead i1 rh eo1 hstHead h1
    obtain ⟨fl', fe', htf⟩ := peg_tokeq_fail_of_stopper i sfx hst hstx hsepNot
    have htf1 : PegEval cmlPEG (i1 ++ sfx, tokeq sep) (.failure fl' fe') := by
      simpa [hi_eq] using htf
    have htf1' := htf1
    rw [pegEval_tokeq_failure] at htf1'
    have htf1'' : (∃ a, (∃ x, i1 ++ sfx = (a, fl') :: x) ∧ a ≠ sep ∧
        fe' = cmlPEG.tokFalse) ∨
        (i1 ++ sfx = [] ∧ fl' = eof ∧ fe' = cmlPEG.tokEof) := by
      rcases htf1' with ⟨⟨a, b⟩, rest, hcons, hne, hfl, hfe⟩ | hnil
      · refine Or.inl ⟨a, ⟨rest, ?_⟩, ?_, hfe⟩
        · rw [hcons]
          simp [hfl]
        · simpa using hne
      · exact Or.inr hnil
    refine ⟨i1 ++ sfx, rh, ⟨eo1, h1ext⟩, rt, ⟨some (fl', fe'), ?_⟩, heo, hr⟩
    refine Or.inl ⟨fl', fe', Or.inl htf1'', ?_, hrt0, rfl⟩
    simp [hi_eq]
  · subst i1
    have hstHead : StopCondition Head sfx ((sep, l) :: i2) := by
      constructor
      · intro _
        simpa [holHd] using hsepHead
      · intro hh
        cases hh.1
    have h1ext := hHead ((sep, l) :: i2) rh eo1 hstHead h1
    have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT Head) id) i0
      ((sep, l) :: i2) rh eo1 hnotHead h1
    have hi2_lt : i2.length < i0.length := by
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := tailMono i2 i rt2 eo2 sfx hi2_lt
      (fun hne => hsubTail (hst hne))
      (fun hh => hsubTail (hstx hh)) hnt1
    refine ⟨((sep, l) :: i2) ++ sfx, rh, ⟨eo1, h1ext⟩, rt, ⟨none, ?_⟩,
      heo, hr⟩
    refine Or.inr ⟨i2 ++ sfx, l, ?_, rt2, ⟨eo2, hnt1ext⟩, rfl, hrt_eq⟩
    rw [List.cons_append]

end Flapjack.CakeParser
