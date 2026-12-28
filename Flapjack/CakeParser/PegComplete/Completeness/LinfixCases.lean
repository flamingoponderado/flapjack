module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes

@[expose] public section

/-! Completeness cases for the `pegLinfix` nonterminals of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Grammar

theorem complete_nTyVarList (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTyVarList) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTyVarList) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTyVarList)
    (hfringe : realFringe (mkNd (mkNT .nTyVarList) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTyVarList) id)
      (.success sfx [mkNd (mkNT .nTyVarList) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nTyVarList) =
      pegLinfix (mkNT .nTyVarList) (sym2peg (.nt (mkNT .nTyvarN)))
        (sym2peg (.tok .commaT)) := by
    rw [holFapply_of_lookup cmlPEG_rules_nTyVarList]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nTyVarList) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nTyVarList), .tok .commaT, .nt (mkNT .nTyvarN)] ∨
          rhs = [.nt (mkNT .nTyvarN)]) := by
    rw [cmlG_fapply_TyVarList]
    funext rhs
    exact propext (or_comm)
  exact complete_linfix_tok_case (sep := .commaT) (Cnt := .nTyvarN)
    (N := .nTyVarList)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomC := by complete_dom)
    (hsepNot := by operator_side)
    (hsepMem := by operator_side)
    (hsub := by operator_side)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nTyvarN)
    (hnotNullC := not_nullable_TyvarN)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nAndFDecls (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nAndFDecls) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nAndFDecls) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nAndFDecls)
    (hfringe : realFringe (mkNd (mkNT .nAndFDecls) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nAndFDecls) id)
      (.success sfx [mkNd (mkNT .nAndFDecls) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nAndFDecls) =
      pegLinfix (mkNT .nAndFDecls) (sym2peg (.nt (mkNT .nFDecl)))
        (sym2peg (.tok .andT)) := by
    rw [holFapply_of_lookup cmlPEG_rules_nAndFDecls]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nAndFDecls) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nAndFDecls), .tok .andT, .nt (mkNT .nFDecl)] ∨
          rhs = [.nt (mkNT .nFDecl)]) := by
    rw [cmlG_fapply_AndFDecls]
    funext rhs
    exact propext (or_comm)
  exact complete_linfix_tok_case (sep := .andT) (Cnt := .nFDecl)
    (N := .nAndFDecls)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomC := by complete_dom)
    (hsepNot := by operator_side)
    (hsepMem := andT_mem_stoppers_nFDecl)
    (hsub := stoppers_nAndFDecls_subset_nFDecl)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nFDecl)
    (hnotNullC := not_nullable_FDecl)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nEbefore (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbefore) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbefore) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEbefore)
    (hfringe : realFringe (mkNd (mkNT .nEbefore) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbefore) id)
      (.success sfx [mkNd (mkNT .nEbefore) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nEbefore) =
      pegLinfix (mkNT .nEbefore) (sym2peg (.nt (mkNT .nEcomp)))
        (sym2peg (.tok (.alphaT (ofString "before")))) := by
    rw [holFapply_of_lookup cmlPEG_rules_nEbefore]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nEbefore) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEbefore), .tok (.alphaT (ofString "before")),
          .nt (mkNT .nEcomp)] ∨
          rhs = [.nt (mkNT .nEcomp)]) := by
    simpa using cmlG_fapply_Ebefore
  exact complete_linfix_tok_case (sep := .alphaT (ofString "before"))
    (Cnt := .nEcomp) (N := .nEbefore)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomC := by complete_dom)
    (hsepNot := by operator_side)
    (hsepMem := before_mem_stoppers_nEcomp)
    (hsub := stoppers_nEbefore_subset_nEcomp)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEcomp)
    (hnotNullC := not_nullable_Ecomp)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nElogicAND (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nElogicAND) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nElogicAND) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nElogicAND)
    (hfringe : realFringe (mkNd (mkNT .nElogicAND) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nElogicAND) id)
      (.success sfx [mkNd (mkNT .nElogicAND) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nElogicAND) =
      pegLinfix (mkNT .nElogicAND) (sym2peg (.nt (mkNT .nEtyped)))
        (sym2peg (.tok .andalsoT)) := by
    rw [holFapply_of_lookup cmlPEG_rules_nElogicAND]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nElogicAND) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nElogicAND), .tok .andalsoT, .nt (mkNT .nEtyped)] ∨
          rhs = [.nt (mkNT .nEtyped)]) := by
    simpa using cmlG_fapply_ElogicAND
  exact complete_linfix_tok_case (sep := .andalsoT) (Cnt := .nEtyped)
    (N := .nElogicAND)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomC := by complete_dom)
    (hsepNot := by operator_side)
    (hsepMem := andalsoT_mem_stoppers_nEtyped)
    (hsub := stoppers_nElogicAND_subset_nEtyped)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEtyped)
    (hnotNullC := not_nullable_Etyped)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nElogicOR (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nElogicOR) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nElogicOR) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nElogicOR)
    (hfringe : realFringe (mkNd (mkNT .nElogicOR) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nElogicOR) id)
      (.success sfx [mkNd (mkNT .nElogicOR) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nElogicOR) =
      pegLinfix (mkNT .nElogicOR) (sym2peg (.nt (mkNT .nElogicAND)))
        (sym2peg (.tok .orelseT)) := by
    rw [holFapply_of_lookup cmlPEG_rules_nElogicOR]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nElogicOR) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nElogicOR), .tok .orelseT,
          .nt (mkNT .nElogicAND)] ∨
          rhs = [.nt (mkNT .nElogicAND)]) := by
    simpa using cmlG_fapply_ElogicOR
  exact complete_linfix_tok_case (sep := .orelseT) (Cnt := .nElogicAND)
    (N := .nElogicOR)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomC := by complete_dom)
    (hsepNot := by operator_side)
    (hsepMem := orelseT_mem_stoppers_nElogicAND)
    (hsub := stoppers_nElogicOR_subset_nElogicAND)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nElogicAND)
    (hnotNullC := not_nullable_ElogicAND)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nEmult (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEmult) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEmult) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEmult)
    (hfringe : realFringe (mkNd (mkNT .nEmult) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEmult) id)
      (.success sfx [mkNd (mkNT .nEmult) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nEmult) =
      pegLinfix (mkNT .nEmult) (sym2peg (.nt (mkNT .nEapp)))
        (sym2peg (.nt (mkNT .nMultOps))) := by
    rw [holFapply_of_lookup cmlPEG_rules_nEmult]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nEmult) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEmult), .nt (mkNT .nMultOps),
          .nt (mkNT .nEapp)] ∨
          rhs = [.nt (mkNT .nEapp)]) := by
    simpa using cmlG_fapply_Emult
  exact complete_linfix_nt_case (SepN := .nMultOps) (Cnt := .nEapp)
    (N := .nEmult)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomSep := by complete_dom) (hSepMemG := by ntsMem)
    (hSepStop := by simp [stoppers]) (hdomC := by complete_dom)
    (hfirst := fun _ ht => firstSet_nMultOps_notin_stoppers_nEmult ht)
    (hsepMemC := fun _ ht => firstSet_nMultOps_subset_stoppers_nEapp ht)
    (hsub := stoppers_nEmult_subset_nEapp)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEapp)
    (hnotNullC := not_nullable_Eapp)
    (hnotPeg0Sep := by simpa [sym2peg] using notPeg0_nMultOps)
    (hnotNullSep := not_nullable_MultOps)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nEadd (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEadd) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEadd) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEadd)
    (hfringe : realFringe (mkNd (mkNT .nEadd) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEadd) id)
      (.success sfx [mkNd (mkNT .nEadd) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nEadd) =
      pegLinfix (mkNT .nEadd) (sym2peg (.nt (mkNT .nEmult)))
        (sym2peg (.nt (mkNT .nAddOps))) := by
    rw [holFapply_of_lookup cmlPEG_rules_nEadd]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nEadd) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEadd), .nt (mkNT .nAddOps),
          .nt (mkNT .nEmult)] ∨
          rhs = [.nt (mkNT .nEmult)]) := by
    simpa using cmlG_fapply_Eadd
  exact complete_linfix_nt_case (SepN := .nAddOps) (Cnt := .nEmult)
    (N := .nEadd)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomSep := by complete_dom) (hSepMemG := by ntsMem)
    (hSepStop := by simp [stoppers]) (hdomC := by complete_dom)
    (hfirst := fun _ ht => firstSet_nAddOps_notin_stoppers_nEadd ht)
    (hsepMemC := fun _ ht => firstSet_nAddOps_subset_stoppers_nEmult ht)
    (hsub := stoppers_nEadd_subset_nEmult)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEmult)
    (hnotNullC := not_nullable_Emult)
    (hnotPeg0Sep := by simpa [sym2peg] using notPeg0_nAddOps)
    (hnotNullSep := not_nullable_AddOps)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nErel (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nErel) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nErel) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nErel)
    (hfringe : realFringe (mkNd (mkNT .nErel) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nErel) id)
      (.success sfx [mkNd (mkNT .nErel) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nErel) =
      pegLinfix (mkNT .nErel) (sym2peg (.nt (mkNT .nElistop)))
        (sym2peg (.nt (mkNT .nRelOps))) := by
    rw [holFapply_of_lookup cmlPEG_rules_nErel]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nErel) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nErel), .nt (mkNT .nRelOps),
          .nt (mkNT .nElistop)] ∨
          rhs = [.nt (mkNT .nElistop)]) := by
    simpa using cmlG_fapply_Erel
  exact complete_linfix_nt_case (SepN := .nRelOps) (Cnt := .nElistop)
    (N := .nErel)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomSep := by complete_dom) (hSepMemG := by ntsMem)
    (hSepStop := by simp [stoppers]) (hdomC := by complete_dom)
    (hfirst := fun _ ht => firstSet_nRelOps_notin_stoppers_nErel ht)
    (hsepMemC := fun _ ht => firstSet_nRelOps_subset_stoppers_nElistop ht)
    (hsub := stoppers_nErel_subset_nElistop)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nElistop)
    (hnotNullC := not_nullable_Elistop)
    (hnotPeg0Sep := by simpa [sym2peg] using notPeg0_nRelOps)
    (hnotNullSep := not_nullable_RelOps)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

theorem complete_nEcomp (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEcomp) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEcomp) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEcomp)
    (hfringe : realFringe (mkNd (mkNT .nEcomp) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEcomp) id)
      (.success sfx [mkNd (mkNT .nEcomp) subs] eo) := by
  have hruleF : holFapply cmlPEG.rules (mkNT .nEcomp) =
      pegLinfix (mkNT .nEcomp) (sym2peg (.nt (mkNT .nErel)))
        (sym2peg (.nt (mkNT .nCompOps))) := by
    rw [holFapply_of_lookup cmlPEG_rules_nEcomp]
    simp [sym2peg, pnt]
  have hFrule : holFapply cmlG.rules (mkNT .nEcomp) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEcomp), .nt (mkNT .nCompOps),
          .nt (mkNT .nErel)] ∨
          rhs = [.nt (mkNT .nErel)]) := by
    simpa using cmlG_fapply_Ecomp
  exact complete_linfix_nt_case (SepN := .nCompOps) (Cnt := .nErel)
    (N := .nEcomp)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hdomSep := by complete_dom) (hSepMemG := by ntsMem)
    (hSepStop := by simp [stoppers]) (hdomC := by complete_dom)
    (hfirst := fun _ ht => firstSet_nCompOps_notin_stoppers_nEcomp ht)
    (hsepMemC := fun _ ht => firstSet_nCompOps_subset_stoppers_nErel ht)
    (hsub := stoppers_nEcomp_subset_nErel)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nErel)
    (hnotNullC := not_nullable_Erel)
    (hnotPeg0Sep := by simpa [sym2peg] using notPeg0_nCompOps)
    (hnotNullSep := not_nullable_CompOps)
    (hFrule := hFrule) (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

end Flapjack.CakeParser
