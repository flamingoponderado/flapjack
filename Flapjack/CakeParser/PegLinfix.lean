module

public import Flapjack.CakeParser.PegPapply

@[expose] public section

namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev MlStr := (List Flapjack.Basis.Pure.MlString.HolChar)
private abbrev PSym := PegSym Token Nonterminal (List PT) MlStr
private abbrev TK : Token × Locs → Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs :=
  Prod.map .tok id

/-- Original `peg_linfix_correct_lemma` (`pegSoundScript.sml:294`). -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_linfix_correct_lemma"]
theorem pegLinfix_correct_lemma
    (UpperN : Sum Nonterminal Nat)
    (sym sepsym : PegSym Token Nonterminal
      (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
      (List Flapjack.Basis.Pure.MlString.HolChar))
    (i0 i : List (Token × Locs))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar)))
    (h : PegEval cmlPEG (i0, pegLinfix UpperN sym sepsym) (.success i pts eo))
    (hshort : ∀ (i0' : List (Token × Locs)) (i' : List (Token × Locs))
        (pts' : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
        (s : PegSym Token Nonterminal
          (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
          (List Flapjack.Basis.Pure.MlString.HolChar))
        (eo' : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar))),
        s ∈ ({sym, sepsym} : Set _) → i0'.length < i0.length →
        PegEval cmlPEG (i0', s) (.success i' pts' eo') →
        ∃ pt, pts' = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt ∈ pegsymToSym s ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          i0'.map (Prod.map .tok id) =
            Flapjack.Misc.Grammar.realFringe pt ++ i'.map (Prod.map .tok id))
    (hsame : ∀ (i' : List (Token × Locs))
        (pts' : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
        (s : PegSym Token Nonterminal
          (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
          (List Flapjack.Basis.Pure.MlString.HolChar))
        (eo' : Option (Locs × (List Flapjack.Basis.Pure.MlString.HolChar))),
        s ∈ ({sym, sepsym} : Set _) →
        PegEval cmlPEG (i0, s) (.success i' pts' eo') →
        ∃ pt, pts' = [pt] ∧
          Flapjack.Misc.Grammar.treeHead pt ∈ pegsymToSym s ∧
          Flapjack.Misc.Grammar.validLptree cmlG pt ∧
          i0.map (Prod.map .tok id) =
            Flapjack.Misc.Grammar.realFringe pt ++ i'.map (Prod.map .tok id))
    (hnotpeg0 : ¬ Peg0 cmlPEG sym)
    (_hfdom : ∃ prods, cmlG.rules.lookup UpperN = some prods)
    (hrule1 : ∀ gsym, gsym ∈ pegsymToSym sym →
        ∃ prods, cmlG.rules.lookup UpperN = some prods ∧ prods [gsym])
    (hrule3 : ∀ gsep gsym, gsep ∈ pegsymToSym sepsym → gsym ∈ pegsymToSym sym →
        ∃ prods, cmlG.rules.lookup UpperN = some prods ∧ prods [.nt UpperN, gsep, gsym]) :
    ∃ pt, pts = [pt] ∧ Flapjack.Misc.Grammar.treeHead pt = .nt UpperN ∧
      Flapjack.Misc.Grammar.validLptree cmlG pt ∧
      i0.map (Prod.map .tok id) =
        Flapjack.Misc.Grammar.realFringe pt ++ i.map (Prod.map .tok id) := by
  simp only [pegLinfix] at h
  rw [peg_eval_seq_SOME] at h
  obtain ⟨i1, r1, r2, eo1, hsym_eval, hrpt, hpts⟩ := h
  rw [peg_eval_rpt] at hrpt
  obtain ⟨i2, l, err, hlist, hrpt_eq⟩ := hrpt
  simp only [PegResult.success.injEq] at hrpt_eq
  obtain ⟨hi, hr2, heo⟩ := hrpt_eq
  subst hi
  subst hr2
  obtain ⟨pt_s, hr1, hpt_s_head, hpt_s_valid, hi0_fringe⟩ :=
    hsame i1 r1 sym eo1 (by simp) hsym_eval
  have hlen1 : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG sym i0 i1 r1 eo1 hnotpeg0 hsym_eval
  have claim : ∀ (acc : List PT) (err : Locs × MlStr) (i2 : List (Token × Locs))
      (i_start : List (Token × Locs)) (l : List (List PT)),
      i_start.length < i0.length →
      PegEvalList cmlPEG (i_start, .seq sepsym sym (fun a b => a ++ b)) (i2, l, err) →
      (∃ prods, cmlG.rules.lookup UpperN = some prods ∧
        prods (acc.map Flapjack.Misc.Grammar.treeHead)) →
      (∀ pt, pt ∈ acc → Flapjack.Misc.Grammar.validLptree cmlG pt) →
      ∃ pt, mkLinfix UpperN (mkNd UpperN acc) l.flatten = pt ∧
        Flapjack.Misc.Grammar.treeHead pt = .nt UpperN ∧
        Flapjack.Misc.Grammar.validLptree cmlG pt ∧
        Flapjack.Misc.Grammar.realFringe (mkNd UpperN acc) ++ i_start.map TK =
          Flapjack.Misc.Grammar.realFringe pt ++ i2.map TK := by
    intro acc err i2 i_start l hlen hlist hacc haccvalid
    induction l generalizing acc err i2 i_start hlen with
    | nil =>
      cases hlist with
      | listNil e s fl fe hfail =>
        refine ⟨mkNd UpperN acc, ?_, ?_, ?_, ?_⟩
        · simp only [List.flatten_nil, mkLinfix]
        · simp only [treeHead_mkNd]
        · rw [validLptree_mkNd]
          exact ⟨hacc, haccvalid⟩
        · rfl
    | cons pair rest ih =>
      cases hlist with
      | listCons e eo0 eo s0 s1 s2 c cs hcons htail =>
        rw [peg_eval_seq_SOME] at hcons
        obtain ⟨is1, rs1, rs2, eo_s, hsep_eval, hsym_eval2, hpair⟩ := hcons
        obtain ⟨sep_pt, hrs1, hsep_head, hsep_valid, hsep_fringe⟩ :=
          hshort i_start is1 rs1 sepsym eo_s (by simp) hlen hsep_eval
        have hlen_is1 : is1.length < i0.length := by
          have h := length_no_greater cmlPEG i_start sepsym is1 rs1 eo_s hsep_eval
          omega
        obtain ⟨sym_pt, hrs2, hsym_head, hsym_valid, hsym_fringe⟩ :=
          hshort is1 s1 rs2 sym eo0 (by simp) hlen_is1 hsym_eval2
        have hlen_s1 : s1.length < i0.length := by
          have h := not_peg0_LENGTH_decreases cmlPEG sym is1 s1 rs2 eo0 hnotpeg0 hsym_eval2
          omega
        have hacc' : ∃ prods, cmlG.rules.lookup UpperN = some prods ∧
            prods ((mkNd UpperN acc :: [sep_pt, sym_pt]).map
              Flapjack.Misc.Grammar.treeHead) := by
          obtain ⟨prods, hlook, hmem⟩ := hrule3 (Flapjack.Misc.Grammar.treeHead sep_pt)
            (Flapjack.Misc.Grammar.treeHead sym_pt) hsep_head hsym_head
          exact ⟨prods, hlook, by simpa [TK, treeHead_mkNd] using hmem⟩
        have hmkNd_valid : Flapjack.Misc.Grammar.validLptree cmlG (mkNd UpperN acc) := by
          rw [validLptree_mkNd]
          exact ⟨hacc, haccvalid⟩
        have haccvalid' : ∀ pt, pt ∈ (mkNd UpperN acc :: [sep_pt, sym_pt]) →
            Flapjack.Misc.Grammar.validLptree cmlG pt := by
          intro pt hpt
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
          rcases hpt with rfl | rfl | rfl
          · exact hmkNd_valid
          · exact hsep_valid
          · exact hsym_valid
        obtain ⟨pt, hpapply, hhead, hvalid, hfringe⟩ :=
          ih (mkNd UpperN acc :: [sep_pt, sym_pt]) err i2 s1 hlen_s1 htail hacc' haccvalid'
        refine ⟨pt, ?_, hhead, hvalid, ?_⟩
        · rw [hpair, hrs1, hrs2]
          simp only [List.singleton_append, List.flatten_cons]
          exact hpapply
        · rw [hsep_fringe, hsym_fringe, ← hfringe]
          simp only [realFringe_mkNd, List.map_cons, List.map_nil, List.flatten_cons,
            List.flatten_nil, List.append_nil, List.append_assoc]
  have hacc0 : ∃ prods, cmlG.rules.lookup UpperN = some prods ∧
      prods (([pt_s] : List PT).map Flapjack.Misc.Grammar.treeHead) := by
    obtain ⟨prods, hlook, hmem⟩ := hrule1 (Flapjack.Misc.Grammar.treeHead pt_s) hpt_s_head
    exact ⟨prods, hlook, by simpa [TK] using hmem⟩
  have haccvalid0 : ∀ pt, pt ∈ ([pt_s] : List PT) →
      Flapjack.Misc.Grammar.validLptree cmlG pt := by
    intro pt hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rw [hpt]
    exact hpt_s_valid
  obtain ⟨pt, hpapply, hhead, hvalid, hfringe⟩ :=
    claim [pt_s] err i i1 l hlen1 hlist hacc0 haccvalid0
  refine ⟨pt, ?_, hhead, hvalid, ?_⟩
  · have hpts_single : pts = [mkLinfix UpperN (mkNd UpperN [pt_s]) l.flatten] := by
      rw [hr1] at hpts
      exact hpts
    rw [hpts_single, hpapply]
  · rw [hi0_fringe, ← hfringe]
    simp only [realFringe_mkNd, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, List.append_nil]

end Flapjack.CakeParser
