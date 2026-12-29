module

public import Flapjack.CakeParser.PegComplete.PatternMonotone

@[expose] public section

/-! Corollaries of `Pattern_input_monotone0` from
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- Original `Pattern_input_monotone` (`pegCompleteScript.sml:1645`):
    the `FORALL_AND_THM` split of `Pattern_input_monotone0` into its
    success and list parts.  Length note: HOL is 2 lines from the Theorem
    line through the `SIMP_RULE` definition; Lean statement and proof are 30
    lines (9 proof lines), about 15x whole (4.5x proof against proof). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "Pattern_input_monotone"]
theorem pattern_input_monotone :
    (∀ (N : Nonterminal) (i0 : List (Token × Locs))
        (i : List (Token × Locs)) (r : List CmlPT)
        (sfx : List (Token × Locs)) (eo : Option (Locs × List HolChar)),
      N ∈ ({.nPbase, .nPtuple, .nPattern, .nPapp, .nPatternList,
          .nPas, .nPcons, .nV} : Set Nonterminal) ∧
      (i ≠ [] → (holHd i).1 ∈ stoppers N) ∧
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) ∧
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo) →
      PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id)
        (.success (i ++ sfx) r eo)) ∧
    (∀ (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
        (i : List (Token × Locs)) (l : Locs) (sfx : List (Token × Locs))
        (res : List HolChar),
      (i ≠ [] →
        (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) ∧
      (i = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) ∧
      PegEvalList cmlPEG (i0, .nt (mkNT .nPbase) id) (i, rlist, (l, res)) →
      ∃ res', PegEvalList cmlPEG
        (i0 ++ sfx, .nt (mkNT .nPbase) id) (i ++ sfx, rlist, res')) := by
  constructor
  · intro N i0 i r sfx eo hprem
    obtain ⟨hmem, hst, hstx, hpe⟩ := hprem
    exact (pattern_input_monotone0 N i0 [] false i r eof sfx eo []).1
      ⟨hmem, rfl, hst, hstx, hpe⟩
  · intro i0 rlist i l sfx res hprem
    obtain ⟨hst, hstx, hlist⟩ := hprem
    exact (pattern_input_monotone0 .nPbase i0 rlist true i [] l sfx
      none res).2 ⟨rfl, rfl, hst, hstx, hlist⟩

/-- Original `extend_Pbase_list` (`pegCompleteScript.sml:1648`): append one
    more successful `nPbase` result to a completed list parse.  Length note:
    HOL is 21 lines from the Theorem line through QED (12 proof lines); Lean
    statement and proof are 38 lines (27 proof lines), about 1.8x whole (2.25x
    proof against proof). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "extend_Pbase_list"]
theorem extend_Pbase_list
    (results : List (List CmlPT)) (pfx sfx sfx' : List (Token × Locs))
    (result : List CmlPT) (e : Locs × List HolChar)
    (eo : Option (Locs × List HolChar)) :
    PegEvalList cmlPEG (pfx, .nt (mkNT .nPbase) id) ([], results, e) ∧
    PegEval cmlPEG (sfx, .nt (mkNT .nPbase) id) (.success sfx' result eo) ∧
    (sfx' ≠ [] →
      (holHd sfx').1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) →
    ∃ e' : Locs × List HolChar,
      PegEvalList cmlPEG (pfx ++ sfx, .nt (mkNT .nPbase) id)
        (sfx', results ++ [result], e') := by
  intro ⟨hlist, hsucc, hstop⟩
  revert pfx e
  induction results with
  | nil =>
    intro pfx e hlist
    cases hlist with
    | listNil _ _ fl fe _ =>
      obtain ⟨fl', fe', hfail⟩ := nPbase_failure_of_notin (i := sfx') hstop
      refine ⟨(fl', fe'), ?_⟩
      exact PegEvalList.listCons (.nt (mkNT .nPbase) id) eo (fl', fe')
        sfx sfx' sfx' result [] hsucc
        (PegEvalList.listNil (.nt (mkNT .nPbase) id) sfx' fl' fe' hfail)
  | cons c cs ih =>
    intro pfx e hlist
    cases hlist with
    | listCons _ eo0 _ s0 s1 s2 c0 cs0 hstep hrest =>
      obtain ⟨e', hrestExt⟩ := ih s1 e hrest
      have hstepExt : PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPbase) id)
          (.success (s1 ++ sfx) c eo0) := by
        have hmem : .nPbase ∈ ({.nPbase, .nPtuple, .nPattern, .nPapp,
            .nPatternList, .nPas, .nPcons, .nV} : Set Nonterminal) := by simp
        exact pattern_input_monotone.1 .nPbase pfx s1 c sfx eo0
          ⟨hmem, fun _ => mem_stoppers_nPbase,
            fun _ => mem_stoppers_nPbase, hstep⟩
      refine ⟨e', PegEvalList.listCons (.nt (mkNT .nPbase) id) eo0 e'
        (pfx ++ sfx) (s1 ++ sfx) sfx' c (cs ++ [result])
        hstepExt hrestExt⟩

end Flapjack.CakeParser
