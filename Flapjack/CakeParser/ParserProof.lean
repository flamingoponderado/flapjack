module

public import Flapjack.CakeParser.CmlParse
public import Flapjack.SemanticsHOL.Typed
public import Flapjack.CakeParser.PegComplete.Unambiguous

@[expose] public section

/-! `parserProofScript.sml`: correctness of `parse_prog` with respect to the
source semantics' `parse` specification. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString
open Flapjack.SemanticsHOL
open Flapjack.CakeParser.PtreeConversion.Exact
open Flapjack.AstHOL

/-- The choice predicate used by `semantics$parse`. -/
private noncomputable def TopParse (s : List (Token × Locs)) (pt : PT) : Prop :=
  validLptree cmlG pt ∧ treeHead pt = .nt (mkNT .nTopLevelDecs) ∧
    realFringe pt = s.map CompleteTK

private theorem completeTK_eq :
    (CompleteTK : Token × Locs →
        Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs) =
      (fun entry : Token × Locs => (Symbol.tok entry.1, entry.2)) := by
  funext entry
  obtain ⟨t, l⟩ := entry
  rfl

private theorem topParse_eval {s : List (Token × Locs)} {pt : PT}
    (hP : TopParse s pt) :
    ∃ eo : Option (Locs × List HolChar),
      PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
        (.success [] [pt] eo) := by
  rcases hP with ⟨hvalid, hhead, hfringe⟩
  have hdom : mkNT .nTopLevelDecs ∈ cmlPEG.rules.dom := by
    rw [FDOM_cmlPEG]
    simp
  have hstop : ([] : List (Token × Locs)) ≠ [] →
      (holHd ([] : List (Token × Locs))).1 ∈ stoppers .nTopLevelDecs := by
    intro h
    exact (h rfl).elim
  obtain ⟨eo, h⟩ := completeness pt .nTopLevelDecs s []
    ⟨hvalid, hhead, hdom, hstop, hfringe⟩
  exact ⟨eo, by simpa using h⟩

private theorem topParse_unique {s : List (Token × Locs)} {pt1 pt2 : PT}
    (h1 : TopParse s pt1) (h2 : TopParse s pt2) : pt1 = pt2 := by
  obtain ⟨eo1, he1⟩ := topParse_eval h1
  obtain ⟨eo2, he2⟩ := topParse_eval h2
  have hdet := ((peg_deterministic cmlPEG).1 s
    (.nt (mkNT .nTopLevelDecs) id) (.success [] [pt2] eo2) he2
    (.success [] [pt1] eo1)).mp he1
  simp only [PegResult.success.injEq] at hdet
  obtain ⟨-, hpts, -⟩ := hdet
  simpa using hpts

private theorem holOptionSome_topParse_eq_some {s : List (Token × Locs)} {pt : PT}
    (hP : TopParse s pt) :
    holOptionSome (TopParse s) = some pt :=
  (holOptionSome_eq_some_iff _ (fun _ _ hx hy => topParse_unique hx hy) pt).mpr hP

private theorem parse_unfold (s : List (Token × Locs)) :
    parse s =
      match holOptionSome (TopParse s) with
      | none => none
      | some p => ptreeTopLevelDecsHOL p := by
  unfold parse
  have hpred : (fun pt : PT =>
      validLptree Flapjack.CakeParser.cmlG pt ∧
      treeHead pt = .nt (mkNT .nTopLevelDecs) ∧
      realFringe pt = s.map (fun entry => (Symbol.tok entry.1, entry.2))) =
      TopParse s := by
    funext pt
    simp only [TopParse]
    rw [show s.map (fun entry : Token × Locs =>
        (Symbol.tok entry.1, entry.2)) = s.map CompleteTK by
      rw [completeTK_eq]]
  rw [hpred]
  rfl

private theorem parse_eq_none_of_no_topParse {s : List (Token × Locs)}
    (hno : ∀ pt : PT, ¬ TopParse s pt) : parse s = none := by
  rw [parse_unfold]
  cases hopt : holOptionSome (TopParse s) with
  | none => rfl
  | some pt => exact (hno pt (holOptionSome_some hopt)).elim

private theorem parse_eq_none_of_topParse_conv_none
    {s : List (Token × Locs)} {pt : PT}
    (hP : TopParse s pt) (hconv : ptreeTopLevelDecsHOL pt = none) :
    parse s = none := by
  rw [parse_unfold, holOptionSome_topParse_eq_some hP]
  exact hconv

private theorem parse_eq_some_of_topParse {s : List (Token × Locs)}
    {pt : PT} {a : List Dec}
    (hP : TopParse s pt) (hconv : ptreeTopLevelDecsHOL pt = some a) :
    parse s = some a := by
  rw [parse_unfold, holOptionSome_topParse_eq_some hP]
  exact hconv

private theorem parse_some_iff {s : List (Token × Locs)} {a : List Dec} :
    parse s = some a ↔
      ∃ pt : PT, TopParse s pt ∧ ptreeTopLevelDecsHOL pt = some a := by
  rw [parse_unfold]
  cases hopt : holOptionSome (TopParse s) with
  | none =>
    constructor
    · intro h
      cases h
    · rintro ⟨pt, hP, -⟩
      exact (holOptionSome_none hopt pt hP).elim
  | some pt =>
    have hP : TopParse s pt := holOptionSome_some hopt
    constructor
    · intro h
      exact ⟨pt, hP, h⟩
    · rintro ⟨q, hq, hconv⟩
      have hpq : q = pt := topParse_unique hq hP
      subst hpq
      exact hconv

private theorem parseProg_of_exec_failure {s : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar}
    (h : cmlPegExec .nTopLevelDecs s = .result (.failure fl fe)) :
    parseProg s = .failure fl fe := by
  simp [parseProg, pegresultBind, cmlDestResult, h]

private theorem parseProg_of_exec_nonempty_rest {s : List (Token × Locs)}
    {hd : Token × Locs} {tl : List (Token × Locs)} {pts : List PT}
    {eo : Option (Locs × List HolChar)}
    (h : cmlPegExec .nTopLevelDecs s =
      .result (.success (hd :: tl) pts eo)) :
    parseProg s =
      .failure hd.2 (ofString "Expected to be at EOF").explode := by
  simp [parseProg, pegresultBind, cmlDestResult, h]

private theorem parseProg_of_exec_empty_pts {s : List (Token × Locs)}
    {eo : Option (Locs × List HolChar)}
    (h : cmlPegExec .nTopLevelDecs s = .result (.success [] [] eo)) :
    parseProg s =
      .failure (toksToLoc ([] : List (Token × Locs)))
        (ofString "Option = NONE").explode := by
  simp [parseProg, pegresultBind, optlift, oHD, cmlDestResult, h,
    toksToLoc]

private theorem parseProg_of_exec_conv_none {s : List (Token × Locs)}
    {pt : PT} {eo : Option (Locs × List HolChar)}
    (h : cmlPegExec .nTopLevelDecs s = .result (.success [] [pt] eo))
    (hconv : ptreeTopLevelDecsHOL pt = none) :
    parseProg s =
      .failure (toksToLoc ([] : List (Token × Locs)))
        (ofString "Option = NONE").explode := by
  simp [parseProg, pegresultBind, optlift, oHD, cmlDestResult, h,
    hconv, toksToLoc]

private theorem parseProg_of_exec_conv_some {s : List (Token × Locs)}
    {pt : PT} {a : List Dec} {eo : Option (Locs × List HolChar)}
    (h : cmlPegExec .nTopLevelDecs s = .result (.success [] [pt] eo))
    (hconv : ptreeTopLevelDecsHOL pt = some a) :
    parseProg s = .success [] a none := by
  simp [parseProg, pegresultBind, optlift, oHD, cmlDestResult, h, hconv]

private theorem no_topParse_of_failure {s : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar}
    (hr : PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
      (.failure fl fe)) :
    ∀ pt : PT, ¬ TopParse s pt := by
  intro pt hP
  obtain ⟨eo1, h1⟩ := topParse_eval hP
  have hdet := ((peg_deterministic cmlPEG).1 s
    (.nt (mkNT .nTopLevelDecs) id) (.failure fl fe) hr
    (.success [] [pt] eo1)).mp h1
  cases hdet

private theorem no_topParse_of_success_cons {s : List (Token × Locs)}
    {hd : Token × Locs} {tl : List (Token × Locs)} {pts : List PT}
    {eo : Option (Locs × List HolChar)}
    (hr : PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
      (.success (hd :: tl) pts eo)) :
    ∀ pt : PT, ¬ TopParse s pt := by
  intro pt hP
  obtain ⟨eo1, h1⟩ := topParse_eval hP
  have hdet := ((peg_deterministic cmlPEG).1 s
    (.nt (mkNT .nTopLevelDecs) id) (.success (hd :: tl) pts eo) hr
    (.success [] [pt] eo1)).mp h1
  simp only [PegResult.success.injEq] at hdet
  obtain ⟨hnil, -, -⟩ := hdet
  simp at hnil

private theorem no_topParse_of_success_nil_nil {s : List (Token × Locs)}
    {eo : Option (Locs × List HolChar)}
    (hr : PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
      (.success [] ([] : List PT) eo)) :
    ∀ pt : PT, ¬ TopParse s pt := by
  intro pt hP
  obtain ⟨eo1, h1⟩ := topParse_eval hP
  have hdet := ((peg_deterministic cmlPEG).1 s
    (.nt (mkNT .nTopLevelDecs) id) (.success [] ([] : List PT) eo) hr
    (.success [] [pt] eo1)).mp h1
  simp only [PegResult.success.injEq] at hdet
  obtain ⟨-, hpts, -⟩ := hdet
  simp at hpts

private theorem topParse_of_success_cons_pts {s : List (Token × Locs)}
    {pt : PT} {ptsTail : List PT} {eo : Option (Locs × List HolChar)}
    (hr : PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
      (.success [] (pt :: ptsTail) eo)) :
    ∃ pt0 : PT, ptsTail = [] ∧ TopParse s pt0 ∧
      PegEval cmlPEG (s, .nt (mkNT .nTopLevelDecs) id)
        (.success [] [pt0] eo) := by
  obtain ⟨pt0, hpts, hhead, hvalid, hfr⟩ :=
    peg_sound (mkNT .nTopLevelDecs) s [] (pt :: ptsTail) eo hr
  simp only [List.cons.injEq] at hpts
  obtain ⟨hpt, htail⟩ := hpts
  refine ⟨pt0, htail, ?_, ?_⟩
  · refine ⟨hvalid, hhead, ?_⟩
    simpa [CompleteTK] using hfr.symm
  · simpa [hpt, htail] using hr

/-- Original `parse_prog_correct0` (`parserProofScript.sml:11`): a failing
    `parse_prog` means the source parser returns `none`, and a successful
    `parse_prog` returns the same declarations with empty remaining input.
    Length note: HOL is 51 lines for parse_prog_correct0 (11-61) and 16 lines
    for parse_prog_correct (63-78), 67 total; the Lean file totals 352 lines
    including the shared `parse`/`TopParse` helpers and the second theorem,
    about 5.3x overall. -/
@[hol "cakeml/compiler/parsing/proofs/parserProofScript.sml" "parse_prog_correct0"]
theorem parse_prog_correct0 (s : List (Token × Locs))
    (fl : Locs) (fe : List HolChar)
    (s' : List (Token × Locs)) (a : List Dec)
    (eo : Option (Locs × List HolChar)) :
    (parseProg s = .failure fl fe → parse s = none) ∧
    (parseProg s = .success s' a eo → parse s = some a ∧ s' = []) := by
  obtain ⟨r, hr⟩ := cmlPEG_total s
    (.nt (mkNT .nTopLevelDecs) id) (by ntsMem)
  have hExec : cmlPegExec .nTopLevelDecs s = .result r := by
    simpa [cmlPegExec, pnt] using
      pegexec cmlPEG s (.nt (mkNT .nTopLevelDecs) id) r hr
  cases r with
  | failure fl0 fe0 =>
    have hProg := parseProg_of_exec_failure hExec
    have hparse : parse s = none :=
      parse_eq_none_of_no_topParse (no_topParse_of_failure hr)
    constructor
    · intro _
      exact hparse
    · intro hsucc
      rw [hProg] at hsucc
      cases hsucc
  | success rest pts eo0 =>
    cases rest with
    | cons hd tl =>
      have hProg := parseProg_of_exec_nonempty_rest hExec
      have hparse : parse s = none :=
        parse_eq_none_of_no_topParse (no_topParse_of_success_cons hr)
      constructor
      · intro _
        exact hparse
      · intro hsucc
        rw [hProg] at hsucc
        cases hsucc
    | nil =>
      cases pts with
      | nil =>
        have hProg := parseProg_of_exec_empty_pts hExec
        have hparse : parse s = none :=
          parse_eq_none_of_no_topParse
            (no_topParse_of_success_nil_nil hr)
        constructor
        · intro _
          exact hparse
        · intro hsucc
          rw [hProg] at hsucc
          cases hsucc
      | cons pt ptsTail =>
        obtain ⟨pt0, hptsTail, hP, hr'⟩ :=
          topParse_of_success_cons_pts hr
        have hExec' : cmlPegExec .nTopLevelDecs s =
            .result (.success [] [pt0] eo0) := by
          simpa [cmlPegExec, pnt] using
            pegexec cmlPEG s (.nt (mkNT .nTopLevelDecs) id)
              (.success [] [pt0] eo0) hr'
        cases hconv : ptreeTopLevelDecsHOL pt0 with
        | none =>
          have hProg := parseProg_of_exec_conv_none hExec' hconv
          have hparse : parse s = none :=
            parse_eq_none_of_topParse_conv_none hP hconv
          constructor
          · intro _
            exact hparse
          · intro hsucc
            rw [hProg] at hsucc
            cases hsucc
        | some a0 =>
          have hProg := parseProg_of_exec_conv_some hExec' hconv
          have hparse : parse s = some a0 :=
            parse_eq_some_of_topParse hP hconv
          constructor
          · intro hfail
            rw [hProg] at hfail
            cases hfail
          · intro hsucc
            rw [hProg] at hsucc
            simp only [PegResult.success.injEq] at hsucc
            obtain ⟨hs', ha, -⟩ := hsucc
            exact ⟨by rw [hparse, ha], hs'.symm⟩

/-- Original `parse_prog_correct` (`parserProofScript.sml:63`): `parse`
    returns `none` exactly when `parse_prog` fails, and returns `some a`
    exactly when `parse_prog` succeeds with empty remaining input.  Length
    note: HOL is 16 lines from the Theorem line through QED; the Lean
    theorem body is 16 lines, using `parse_prog_correct0`, and shares the
    352-line file helper total (about 5.3x for the whole file with both
    theorem blocks counted). -/
@[hol "cakeml/compiler/parsing/proofs/parserProofScript.sml" "parse_prog_correct"]
theorem parse_prog_correct (s : List (Token × Locs)) (a : List Dec) :
    (parse s = none ↔ ∃ fl fe, parseProg s = .failure fl fe) ∧
    (parse s = some a ↔ ∃ eo, parseProg s = .success [] a eo) := by
  constructor
  · constructor
    · intro hnone
      cases hres : parseProg s with
      | failure fl fe => exact ⟨fl, fe, rfl⟩
      | success s' a' eo =>
        have hcor := (parse_prog_correct0 s unknownLoc [] s' a' eo).2 hres
        have hsome := hcor.1
        rw [hnone] at hsome
        cases hsome
    · rintro ⟨fl, fe, hfailure⟩
      exact (parse_prog_correct0 s fl fe [] [] none).1 hfailure
  · constructor
    · intro hsome
      cases hres : parseProg s with
      | failure fl fe =>
        have hnone := (parse_prog_correct0 s fl fe [] [] none).1 hres
        rw [hsome] at hnone
        cases hnone
      | success s' a' eo =>
        have hcor := (parse_prog_correct0 s unknownLoc [] s' a' eo).2 hres
        obtain ⟨hparse, hs'⟩ := hcor
        have ha : a = a' := by
          rw [hsome] at hparse
          exact Option.some.inj hparse
        refine ⟨eo, ?_⟩
        rw [hs', ha]
    · rintro ⟨eo, hsuccess⟩
      exact ((parse_prog_correct0 s unknownLoc [] [] a eo).2 hsuccess).1

end Flapjack.CakeParser
