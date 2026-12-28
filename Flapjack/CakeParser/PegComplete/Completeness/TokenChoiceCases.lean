module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes

@[expose] public section

/-! Completeness cases for mixed token/nonterminal ordered choices of
`completeness` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nConstructorName (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nConstructorName) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nConstructorName) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nConstructorName)
    (hfringe : realFringe (mkNd (mkNT .nConstructorName) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nConstructorName) id)
      (.success sfx [mkNd (mkNT .nConstructorName) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_ConstructorName
  have hprod : subs.map treeHead = [.nt (mkNT .nUQConstructorName)] ∨
      ∃ str s, s ≠ ofString "" ∧
        isAlphaChar (strsub s 0) = true ∧
        isUpperChar (strsub s 0) = true ∧
        subs.map treeHead = [.tok (.longidT str s)] := by
    simpa using hprodF
  let pred : Token → Bool := fun t => (destLongidT t).bind (fun p =>
      if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
        isUpperChar (strsub p.2 0) then some () else none) = some ()
  let alt1 : CmlRule := pegfCml (pnt .nUQConstructorName)
    (bindNT .nConstructorName)
  let alt2 : CmlRule := .tok pred (fun t => bindNT .nConstructorName (mktokLf t))
  have hruleF : holFapply cmlPEG.rules (mkNT .nConstructorName) =
      choicelCml [alt1, alt2] := by
    rw [holFapply_of_lookup cmlPEG_rules_nConstructorName,
      nConstructorNameRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | ⟨str, s, hne, halph, hup, hprod⟩
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nConstructorName) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nConstructorName) [x])
      x ih hrelx .nUQConstructorName (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nConstructorName) [x]] none) := by
      dsimp [alt1]
      rw [peg_pegf_success_iff]
      exact ⟨[x], eoX, by simpa [pnt] using hxRaw,
        by simp [bindNT, bindNT0, mkNd], rfl⟩
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    exact hChoice
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hfrx : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨l, rfl, hpfx⟩ := leaf_of_head_tok hheadx hfrx
    have hPred : pred (.longidT str s) = true := by
      simp [pred, destLongidT, hne, halph, hup]
    have hAlt2 : PegEval cmlPEG (((.longidT str s, l) :: sfx), alt2)
        (.success sfx [mkNd (mkNT .nConstructorName)
          [.leaf (.tok (.longidT str s), l)]] none) := by
      dsimp [alt2]
      simpa [mkNd] using eval_tok_bind_leaf .nConstructorName pred
        (.longidT str s) l sfx hPred
    have hnot : (.longidT str s : Token) ∉
        firstSet cmlG [.nt (mkNT .nUQConstructorName)] := by
      rw [firstSet_nUQConstructorName []]
      simp
    obtain ⟨fl, fe, hfail1⟩ := pegf_pnt_fail_of_notin
      (N := .nUQConstructorName) (l := l) (rest := sfx) (f := bindNT .nConstructorName)
      hnot notPeg0_nUQConstructorName (by ntsMem)
    have hAlt1Fail : PegEval cmlPEG (((.longidT str s, l) :: sfx), alt1)
        (.failure fl fe) := by
      dsimp [alt1]
      exact hfail1
    obtain ⟨eo, hChoice⟩ := choicel_succ_second cmlPEG alt1 alt2
      ⟨fl, fe, hAlt1Fail⟩ hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hChoice

theorem complete_nFQV (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nFQV) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nFQV) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nFQV)
    (hfringe : realFringe (mkNd (mkNT .nFQV) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nFQV) id)
      (.success sfx [mkNd (mkNT .nFQV) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_FQV
  have hprod : subs.map treeHead = [.nt (mkNT .nV)] ∨
      ∃ str s, s ≠ ofString "" ∧
        (isAlphaChar (strsub s 0) = false ∨
          isUpperChar (strsub s 0) = false) ∧
        subs.map treeHead = [.tok (.longidT str s)] := by
    simpa using hprodF
  let pred : Token → Bool := fun t => (destLongidT t).bind (fun p =>
      if p.2 ≠ ofString "" ∧
          (!isAlphaChar (strsub p.2 0) || !isUpperChar (strsub p.2 0))
        then some () else none) = some ()
  let alt1 : CmlRule := pegfCml (pnt .nV) (bindNT .nFQV)
  let alt2 : CmlRule := .tok pred (fun t => bindNT .nFQV (mktokLf t))
  have hruleF : holFapply cmlPEG.rules (mkNT .nFQV) =
      choicelCml [alt1, alt2] := by
    rw [holFapply_of_lookup cmlPEG_rules_nFQV, pegLongV_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | ⟨str, s, hne, hlow, hprod⟩
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nFQV) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nFQV) [x])
      x ih hrelx .nV (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nFQV) [x]] none) := by
      dsimp [alt1]
      rw [peg_pegf_success_iff]
      exact ⟨[x], eoX, by simpa [pnt] using hxRaw,
        by simp [bindNT, bindNT0, mkNd], rfl⟩
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    exact hChoice
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hfrx : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨l, rfl, hpfx⟩ := leaf_of_head_tok hheadx hfrx
    have hPred : pred (.longidT str s) = true := by
      simp [pred, destLongidT, hne, hlow]
    have hAlt2 : PegEval cmlPEG (((.longidT str s, l) :: sfx), alt2)
        (.success sfx [mkNd (mkNT .nFQV)
          [.leaf (.tok (.longidT str s), l)]] none) := by
      dsimp [alt2]
      simpa [mkNd] using eval_tok_bind_leaf .nFQV pred
        (.longidT str s) l sfx hPred
    have hnot : (.longidT str s : Token) ∉ firstSet cmlG [.nt (mkNT .nV)] := by
      rw [firstSet_nV []]
      simp [Set.mem_union, Set.mem_ofPred_eq]
    obtain ⟨fl, fe, hfail1⟩ := pnt_fail_of_notin (N := .nV)
      (l := l) (rest := sfx) hnot notPeg0_nV (by ntsMem)
    have hAlt1Fail : PegEval cmlPEG (((.longidT str s, l) :: sfx), alt1)
        (.failure fl fe) := by
      dsimp [alt1]
      rw [peg_pegf_failure_iff]
      exact hfail1
    obtain ⟨eo, hChoice⟩ := choicel_succ_second cmlPEG alt1 alt2
      ⟨fl, fe, hAlt1Fail⟩ hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hChoice

theorem complete_nTyOp (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTyOp) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTyOp) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTyOp)
    (hfringe : realFringe (mkNd (mkNT .nTyOp) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTyOp) id)
      (.success sfx [mkNd (mkNT .nTyOp) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TyOp
  have hprod : subs.map treeHead = [.nt (mkNT .nUQTyOp)] ∨
      ∃ p m, subs.map treeHead = [.tok (.longidT p m)] := by
    simpa using hprodF
  let alt1 : CmlRule := pnt .nUQTyOp
  let alt2 : CmlRule := .tok isLongidT mktokLf
  have hruleF : holFapply cmlPEG.rules (mkNT .nTyOp) =
      pegfCml (choicelCml [alt1, alt2]) (bindNT .nTyOp) := by
    rw [holFapply_of_lookup cmlPEG_rules_nTyOp, nTyOpRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | ⟨p, m, hprod⟩
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nTyOp) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nTyOp) [x])
      x ih hrelx .nUQTyOp (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hPnt : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [x] eoX) := by
      dsimp [alt1]
      simpa [pnt] using hxRaw
    obtain ⟨eoTry, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hPnt
    have hPegf : PegEval cmlPEG
        (pfx ++ sfx, pegfCml (choicelCml [alt1, alt2]) (bindNT .nTyOp))
        (.success sfx [mkNd (mkNT .nTyOp) [x]] none) := by
      rw [peg_pegf_success_iff]
      exact ⟨[x], eoTry, hChoice, by simp [bindNT, bindNT0, mkNd], rfl⟩
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact hPegf
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hfrx : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨l, rfl, hpfx⟩ := leaf_of_head_tok hheadx hfrx
    have hP : isLongidT (.longidT p m) = true := by simp [isLongidT]
    have hAlt2 : PegEval cmlPEG (((.longidT p m, l) :: sfx), alt2)
        (.success sfx (mktokLf (.longidT p m, l)) none) := by
      dsimp [alt2]
      exact (peg_eval_tok_SOME cmlPEG (((.longidT p m, l) :: sfx))
        isLongidT mktokLf sfx (mktokLf (.longidT p m, l)) none).mpr
        ⟨.longidT p m, l, hP, rfl, rfl, rfl⟩
    have hnot : (.longidT p m : Token) ∉ firstSet cmlG [.nt (mkNT .nUQTyOp)] := by
      rw [firstSet_nUQTyOp []]
      simp
    obtain ⟨fl, fe, hfail1⟩ := pnt_fail_of_notin (N := .nUQTyOp)
      (l := l) (rest := sfx) hnot notPeg0_nUQTyOp (by ntsMem)
    have hAlt1Fail : PegEval cmlPEG (((.longidT p m, l) :: sfx), alt1)
        (.failure fl fe) := by
      dsimp [alt1]
      exact hfail1
    obtain ⟨eoChoice, hChoice⟩ := choicel_succ_second cmlPEG alt1 alt2
      ⟨fl, fe, hAlt1Fail⟩ hAlt2
    have hPegf : PegEval cmlPEG
        (((.longidT p m, l) :: sfx),
          pegfCml (choicelCml [alt1, alt2]) (bindNT .nTyOp))
        (.success sfx [mkNd (mkNT .nTyOp)
          [.leaf (.tok (.longidT p m), l)]] none) := by
      rw [peg_pegf_success_iff]
      exact ⟨mktokLf (.longidT p m, l), eoChoice, hChoice,
        by simp [bindNT, bindNT0, mkNd, mktokLf], rfl⟩
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hPegf

theorem complete_nV (subs : List PT)
    (_ih : CompleteBelow (mkNd (mkNT .nV) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nV) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nV)
    (hfringe : realFringe (mkNd (mkNT .nV) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nV) id)
      (.success sfx [mkNd (mkNT .nV) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_V
  have hprod' :
      (∃ s, s ∉ ({(ofString "before"), (ofString "div"),
          (ofString "mod"), (ofString "o")} : Set MlString) ∧
        s ≠ (ofString "") ∧ isUpperChar (strsub s 0) = false ∧
        subs.map treeHead = [.tok (.alphaT s)]) ∨
      (∃ s, Flapjack.CakeParser.Grammar.validPrefixSym
          (MlString.explode s) = true ∧
        subs.map treeHead = [.tok (.symbolT s)]) := by
    simpa using hprodF
  let pred : Token → Bool := fun t => (destAlphaT t).bind (fun s =>
      if s ∉ ({ofString "before", ofString "div", ofString "mod",
          ofString "o"} : Set MlString) ∧
          s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none)
        = some ()
  let alt1 : CmlRule := .tok pred (fun t => bindNT .nV (mktokLf t))
  let alt2 : CmlRule := pegfCml (tokSymP (fun s =>
    Flapjack.CakeParser.Grammar.validPrefixSym (MlString.explode s)))
    (bindNT .nV)
  have hruleF : holFapply cmlPEG.rules (mkNT .nV) =
      choicelCml [alt1, alt2] := by
    rw [holFapply_of_lookup cmlPEG_rules_nV_choice, nVRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod' with ⟨s, hmem, hne, hup, hprod⟩ |
      ⟨s, hvalidSym, hprod⟩
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hPred : pred (.alphaT s) = true := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
      obtain ⟨h1, h2, h3, h4⟩ := hmem
      simp [pred, destAlphaT, hne, hup, h1, h2, h3, h4]
    have hAlt1 : PegEval cmlPEG (((.alphaT s, l) :: sfx), alt1)
        (.success sfx [mkNd (mkNT .nV)
          [.leaf (.tok (.alphaT s), l)]] none) := by
      dsimp [alt1]
      simpa [mkNd] using eval_tok_bind_leaf .nV pred
        (.alphaT s) l sfx hPred
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hAlt2 : PegEval cmlPEG (((.symbolT s, l) :: sfx), alt2)
        (.success sfx [mkNd (mkNT .nV)
          [.leaf (.tok (.symbolT s), l)]] none) := by
      dsimp [alt2]
      exact eval_pegf_tokSymP_bind_leaf .nV
        (fun s => Flapjack.CakeParser.Grammar.validPrefixSym
          (MlString.explode s)) s l sfx hvalidSym
    obtain ⟨fl, fe, hfail1⟩ := tok_bind_fail_pred .nV pred
      (tk := .symbolT s) (l := l) (rest := sfx) (by
        simp [pred, destAlphaT])
    have hAlt1Fail : PegEval cmlPEG (((.symbolT s, l) :: sfx), alt1)
        (.failure fl fe) := by
      dsimp [alt1]
      exact hfail1
    obtain ⟨eo, hChoice⟩ := choicel_succ_second cmlPEG alt1 alt2
      ⟨fl, fe, hAlt1Fail⟩ hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hChoice

theorem complete_nEliteral (subs : List PT)
    (_ih : CompleteBelow (mkNd (mkNT .nEliteral) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEliteral) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEliteral)
    (hfringe : realFringe (mkNd (mkNT .nEliteral) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEliteral) id)
      (.success sfx [mkNd (mkNT .nEliteral) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Eliteral
  have hprod :
      (∃ i, subs.map treeHead = [.tok (.intT i)]) ∨
      (∃ c, subs.map treeHead = [.tok (.charT c)]) ∨
      (∃ m, subs.map treeHead = [.tok (.stringT m)]) ∨
      (∃ n, subs.map treeHead = [.tok (.wordT n)]) ∨
      (∃ m, subs.map treeHead = [.tok (.ffiT m)]) := by
    simpa using hprodF
  let aInt : CmlRule := .tok isInt (fun t => bindNT .nEliteral (mktokLf t))
  let aString : CmlRule := .tok isString
    (fun t => bindNT .nEliteral (mktokLf t))
  let aChar : CmlRule := .tok isCharT
    (fun t => bindNT .nEliteral (mktokLf t))
  let aWord : CmlRule := .tok isWordT
    (fun t => bindNT .nEliteral (mktokLf t))
  let aFfi : CmlRule := .tok (fun t => (destFFIT t).isSome)
    (fun t => bindNT .nEliteral (mktokLf t))
  let alts : List CmlRule := [aInt, aString, aChar, aWord, aFfi]
  have hruleF : holFapply cmlPEG.rules (mkNT .nEliteral) =
      choicelCml alts := by
    simpa [alts, aInt, aString, aChar, aWord, aFfi] using
      holFapply_of_lookup cmlPEG_rules_nEliteral
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with ⟨i, hprod⟩ | ⟨c, hprod⟩ | ⟨m, hprod⟩ |
      ⟨n, hprod⟩ | ⟨m, hprod⟩
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isInt (.intT i) = true := by simp [isInt]
    have hAlt : PegEval cmlPEG (((.intT i, l) :: sfx), aInt)
        (.success sfx [mkNd (mkNT .nEliteral)
          [.leaf (.tok (.intT i), l)]] none) := by
      dsimp [aInt]
      simpa [mkNd] using eval_tok_bind_leaf .nEliteral isInt
        (.intT i) l sfx hP
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG aInt
      [aString, aChar, aWord, aFfi] hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isCharT (.charT c) = true := by simp [isCharT]
    have hAlt : PegEval cmlPEG (((.charT c, l) :: sfx), aChar)
        (.success sfx [mkNd (mkNT .nEliteral)
          [.leaf (.tok (.charT c), l)]] none) := by
      dsimp [aChar]
      simpa [mkNd] using eval_tok_bind_leaf .nEliteral isCharT
        (.charT c) l sfx hP
    have hpre : ∀ b ∈ [aInt, aString],
        ∃ fl fe, PegEval cmlPEG (((.charT c, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact tok_bind_fail_pred .nEliteral isInt
          (tk := .charT c) (l := l) (rest := sfx) (by simp [isInt])
      · exact tok_bind_fail_pred .nEliteral isString
          (tk := .charT c) (l := l) (rest := sfx) (by simp [isString])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aInt, aString] aChar [aWord, aFfi] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isString (.stringT m) = true := by simp [isString]
    have hAlt : PegEval cmlPEG (((.stringT m, l) :: sfx), aString)
        (.success sfx [mkNd (mkNT .nEliteral)
          [.leaf (.tok (.stringT m), l)]] none) := by
      dsimp [aString]
      simpa [mkNd] using eval_tok_bind_leaf .nEliteral isString
        (.stringT m) l sfx hP
    have hpre : ∀ b ∈ [aInt],
        ∃ fl fe, PegEval cmlPEG (((.stringT m, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp at hb
      subst b
      exact tok_bind_fail_pred .nEliteral isInt
        (tk := .stringT m) (l := l) (rest := sfx) (by simp [isInt])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aInt] aString [aChar, aWord, aFfi] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isWordT (.wordT n) = true := by simp [isWordT]
    have hAlt : PegEval cmlPEG (((.wordT n, l) :: sfx), aWord)
        (.success sfx [mkNd (mkNT .nEliteral)
          [.leaf (.tok (.wordT n), l)]] none) := by
      dsimp [aWord]
      simpa [mkNd] using eval_tok_bind_leaf .nEliteral isWordT
        (.wordT n) l sfx hP
    have hpre : ∀ b ∈ [aInt, aString, aChar],
        ∃ fl fe, PegEval cmlPEG (((.wordT n, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact tok_bind_fail_pred .nEliteral isInt
          (tk := .wordT n) (l := l) (rest := sfx) (by simp [isInt])
      · exact tok_bind_fail_pred .nEliteral isString
          (tk := .wordT n) (l := l) (rest := sfx) (by simp [isString])
      · exact tok_bind_fail_pred .nEliteral isCharT
          (tk := .wordT n) (l := l) (rest := sfx) (by simp [isCharT])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aInt, aString, aChar] aWord [aFfi] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : (destFFIT (.ffiT m)).isSome = true := by simp [destFFIT]
    have hAlt : PegEval cmlPEG (((.ffiT m, l) :: sfx), aFfi)
        (.success sfx [mkNd (mkNT .nEliteral)
          [.leaf (.tok (.ffiT m), l)]] none) := by
      dsimp [aFfi]
      simpa [mkNd] using eval_tok_bind_leaf .nEliteral
        (fun t => (destFFIT t).isSome) (.ffiT m) l sfx hP
    have hpre : ∀ b ∈ [aInt, aString, aChar, aWord],
        ∃ fl fe, PegEval cmlPEG (((.ffiT m, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact tok_bind_fail_pred .nEliteral isInt
          (tk := .ffiT m) (l := l) (rest := sfx) (by simp [isInt])
      · exact tok_bind_fail_pred .nEliteral isString
          (tk := .ffiT m) (l := l) (rest := sfx) (by simp [isString])
      · exact tok_bind_fail_pred .nEliteral isCharT
          (tk := .ffiT m) (l := l) (rest := sfx) (by simp [isCharT])
      · exact tok_bind_fail_pred .nEliteral isWordT
          (tk := .ffiT m) (l := l) (rest := sfx) (by simp [isWordT])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aInt, aString, aChar, aWord] aFfi [] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice

theorem complete_nOpID (subs : List PT)
    (_ih : CompleteBelow (mkNd (mkNT .nOpID) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nOpID) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nOpID)
    (hfringe : realFringe (mkNd (mkNT .nOpID) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nOpID) id)
      (.success sfx [mkNd (mkNT .nOpID) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_OpID
  have hprod :
      (∃ str s, s ≠ ofString "" ∧
        subs.map treeHead = [.tok (.longidT str s)]) ∨
      (∃ s, s ≠ ofString "" ∧
        subs.map treeHead = [.tok (.alphaT s)]) ∨
      (∃ s, s ≠ ofString "" ∧
        subs.map treeHead = [.tok (.symbolT s)]) ∨
      subs.map treeHead = [.tok .starT] ∨
      subs.map treeHead = [.tok .equalsT] := by
    simpa using hprodF
  let predLong : Token → Bool := fun t =>
    decide (((destLongidT t).bind (fun p =>
      if p.2 = ofString "" then none else some ())) = some ())
  let predSymbol : Token → Bool := fun t =>
    decide (((destSymbolT t).bind (fun s =>
      if s = ofString "" then none else some ())) = some ())
  let predAlpha : Token → Bool := fun t =>
    decide (((destAlphaT t).bind (fun s =>
      if s = ofString "" then none else some ())) = some ())
  let aLong : CmlRule := .tok predLong
    (fun t => bindNT .nOpID (mktokLf t))
  let aSymbol : CmlRule := .tok predSymbol
    (fun t => bindNT .nOpID (mktokLf t))
  let aAlpha : CmlRule := .tok predAlpha
    (fun t => bindNT .nOpID (mktokLf t))
  let aStar : CmlRule := pegfCml (tokeq .starT) (bindNT .nOpID)
  let aEq : CmlRule := pegfCml (tokeq .equalsT) (bindNT .nOpID)
  let alts : List CmlRule := [aLong, aSymbol, aAlpha, aStar, aEq]
  have hruleF : holFapply cmlPEG.rules (mkNT .nOpID) =
      choicelCml alts := by
    simpa [alts, aLong, aSymbol, aAlpha, aStar, aEq, nOpIDRule_unfold]
      using holFapply_of_lookup cmlPEG_rules_nOpID_choice
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with ⟨str, s, hne, hprod⟩ | ⟨s, hne, hprod⟩ |
      ⟨s, hne, hprod⟩ | hprod | hprod
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : predLong (.longidT str s) = true := by
      simp [predLong, destLongidT, hne]
    have hAlt : PegEval cmlPEG (((.longidT str s, l) :: sfx), aLong)
        (.success sfx [mkNd (mkNT .nOpID)
          [.leaf (.tok (.longidT str s), l)]] none) := by
      dsimp [aLong]
      simpa [mkNd] using eval_tok_bind_leaf .nOpID predLong
        (.longidT str s) l sfx hP
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG aLong
      [aSymbol, aAlpha, aStar, aEq] hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : predAlpha (.alphaT s) = true := by
      simp [predAlpha, destAlphaT, hne]
    have hAlt : PegEval cmlPEG (((.alphaT s, l) :: sfx), aAlpha)
        (.success sfx [mkNd (mkNT .nOpID)
          [.leaf (.tok (.alphaT s), l)]] none) := by
      dsimp [aAlpha]
      simpa [mkNd] using eval_tok_bind_leaf .nOpID predAlpha
        (.alphaT s) l sfx hP
    have hpre : ∀ b ∈ [aLong, aSymbol],
        ∃ fl fe, PegEval cmlPEG (((.alphaT s, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact tok_bind_fail_pred .nOpID predLong
          (tk := .alphaT s) (l := l) (rest := sfx)
          (by simp [predLong, destLongidT])
      · exact tok_bind_fail_pred .nOpID predSymbol
          (tk := .alphaT s) (l := l) (rest := sfx)
          (by simp [predSymbol, destSymbolT])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aLong, aSymbol] aAlpha [aStar, aEq] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : predSymbol (.symbolT s) = true := by
      simp [predSymbol, destSymbolT, hne]
    have hAlt : PegEval cmlPEG (((.symbolT s, l) :: sfx), aSymbol)
        (.success sfx [mkNd (mkNT .nOpID)
          [.leaf (.tok (.symbolT s), l)]] none) := by
      dsimp [aSymbol]
      simpa [mkNd] using eval_tok_bind_leaf .nOpID predSymbol
        (.symbolT s) l sfx hP
    have hpre : ∀ b ∈ [aLong],
        ∃ fl fe, PegEval cmlPEG (((.symbolT s, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp at hb
      subst b
      exact tok_bind_fail_pred .nOpID predLong
        (tk := .symbolT s) (l := l) (rest := sfx)
        (by simp [predLong, destLongidT])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aLong] aSymbol [aAlpha, aStar, aEq] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hAlt : PegEval cmlPEG (((.starT, l) :: sfx), aStar)
        (.success sfx [mkNd (mkNT .nOpID)
          [.leaf (.tok .starT, l)]] none) := by
      dsimp [aStar]
      exact eval_pegf_tokeq_bind_leaf .nOpID .starT l sfx
    have hpre : ∀ b ∈ [aLong, aSymbol, aAlpha],
        ∃ fl fe, PegEval cmlPEG (((.starT, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact tok_bind_fail_pred .nOpID predLong
          (tk := .starT) (l := l) (rest := sfx)
          (by simp [predLong, destLongidT])
      · exact tok_bind_fail_pred .nOpID predSymbol
          (tk := .starT) (l := l) (rest := sfx)
          (by simp [predSymbol, destSymbolT])
      · exact tok_bind_fail_pred .nOpID predAlpha
          (tk := .starT) (l := l) (rest := sfx)
          (by simp [predAlpha, destAlphaT])
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aLong, aSymbol, aAlpha] aStar [aEq] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hAlt : PegEval cmlPEG (((.equalsT, l) :: sfx), aEq)
        (.success sfx [mkNd (mkNT .nOpID)
          [.leaf (.tok .equalsT, l)]] none) := by
      dsimp [aEq]
      exact eval_pegf_tokeq_bind_leaf .nOpID .equalsT l sfx
    have hpre : ∀ b ∈ [aLong, aSymbol, aAlpha, aStar],
        ∃ fl fe, PegEval cmlPEG (((.equalsT, l) :: sfx), b)
          (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact tok_bind_fail_pred .nOpID predLong
          (tk := .equalsT) (l := l) (rest := sfx)
          (by simp [predLong, destLongidT])
      · exact tok_bind_fail_pred .nOpID predSymbol
          (tk := .equalsT) (l := l) (rest := sfx)
          (by simp [predSymbol, destSymbolT])
      · exact tok_bind_fail_pred .nOpID predAlpha
          (tk := .equalsT) (l := l) (rest := sfx)
          (by simp [predAlpha, destAlphaT])
      · obtain ⟨fl, fe, hf⟩ := pegf_tokeq_fail_of_ne
          (f := bindNT .nOpID) (t := .starT) (tk := .equalsT)
          (l := l) (rest := sfx) (by simp)
        exact ⟨fl, fe, by simpa [aStar] using hf⟩
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [aLong, aSymbol, aAlpha, aStar] aEq [] hpre hAlt
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice

end Flapjack.CakeParser
