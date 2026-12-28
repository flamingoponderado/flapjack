module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes

@[expose] public section

/-! Completeness cases for the `pegLinfix` nonterminals of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Grammar

private theorem isUpper_strsub_div :
    isUpperChar (strsub (ofString "div") 0) = false := by decide

private theorem isUpper_strsub_mod :
    isUpperChar (strsub (ofString "mod") 0) = false := by decide

private theorem isUpper_strsub_before :
    isUpperChar (strsub (ofString "before") 0) = false := by decide

private theorem isUpper_strsub_o :
    isUpperChar (strsub (ofString "o") 0) = false := by decide

private theorem ofString_o_ne_div : ofString "o" ≠ ofString "div" := by decide

private theorem ofString_o_ne_mod : ofString "o" ≠ ofString "mod" := by decide

private theorem ofString_before_ne_div : ofString "before" ≠ ofString "div" := by decide

private theorem ofString_before_ne_mod : ofString "before" ≠ ofString "mod" := by decide

private theorem ofString_before_ne_o : ofString "before" ≠ ofString "o" := by decide

private theorem validPrefix_colon_eq :
    validPrefixSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

private theorem validAdd_colon_eq :
    validAddSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

private theorem validList_colon_eq :
    validListSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

private theorem validRel_colon_eq :
    validRelSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

private theorem validMult_colon_eq :
    validMultSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

private theorem not_nullable_FDecl : ¬ nullable cmlG [.nt (mkNT .nFDecl)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  have hf : holFapply cmlG.rules (mkNT .nFDecl) = prods := holFapply_of_lookup hlook
  rw [cmlG_fapply_FDecl] at hf
  have hr' : r = [.nt (mkNT .nV), .nt (mkNT .nPbaseList1), .tok .equalsT,
      .nt (mkNT .nE)] := by
    have hmem' : (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nV), .nt (mkNT .nPbaseList1), .tok .equalsT,
          .nt (mkNT .nE)]) r := by
      rw [hf]
      exact hmem
    simpa using hmem'
  subst hr'
  exact not_nullable_cons_of (N := .nV) not_nullable_V
    [.nt (mkNT .nPbaseList1), .tok .equalsT, .nt (mkNT .nE)] hr

/-- A symbol token in `firstSet nEbase` must be a prefix symbol. -/
private theorem nEbase_mem_symbolT {s : MlString}
    (hb : (Token.symbolT s : Token) ∈ firstSet cmlG [.nt (mkNT .nEbase)]) :
    ∃ s', Token.symbolT s = Token.symbolT s' ∧
      validPrefixSym (MlString.explode s') = true := by
  rw [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName] at hb
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_range, or_assoc] at hb
  rcases hb with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 |
    h12 | h13 | h14
  · cases h1
  · cases h2
  · cases h3
  · cases h4
  · rcases h5 with ⟨s', _, _, _, _, _, _, hsym'⟩
    cases hsym'
  · rcases h6 with ⟨s', hsym', hpre⟩
    exact ⟨s', hsym', hpre⟩
  · rcases h7 with ⟨str, s', _, _, hsym'⟩
    cases hsym'
  · rcases h8 with ⟨i, hi⟩
    cases hi
  · rcases h9 with ⟨m, hm⟩
    cases hm
  · rcases h10 with ⟨c, hc⟩
    cases hc
  · rcases h11 with ⟨n, hn⟩
    cases hn
  · rcases h12 with ⟨m, hm⟩
    cases hm
  · rcases h13 with ⟨str, s', _, _, _, hsym'⟩
    cases hsym'
  · rcases h14 with ⟨s', _, _, hsym'⟩
    cases hsym'

private theorem firstSet_nMultOps_notin_nEbase {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
  intro hb
  rw [firstSet_nMultOps (rest := [])] at ht
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc] at ht
  rcases ht with h | h | h | ⟨s, hsym, hs⟩
  · rw [h] at hb
    simp [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName, isUpper_strsub_div] at hb
  · rw [h] at hb
    simp [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName, isUpper_strsub_mod] at hb
  · rw [h] at hb
    simp [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName] at hb
  · rw [hsym] at hb
    obtain ⟨s', hsym', hpre⟩ := nEbase_mem_symbolT hb
    have hs' : s = s' := Token.symbolT.inj hsym'
    subst s'
    have hinc := validSym_incompatibility (MlString.explode s)
    exact hinc.2.2.2.2.2.2.2.2.2 ⟨hpre, hs⟩

private theorem firstSet_nAddOps_notin_nEbase {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
  intro hb
  rw [firstSet_nAddOps (rest := [])] at ht
  simp only [Set.mem_ofPred_eq] at ht
  obtain ⟨s, hsym, hs⟩ := ht
  rw [hsym] at hb
  obtain ⟨s', hsym', hpre⟩ := nEbase_mem_symbolT hb
  have hs' : s = s' := Token.symbolT.inj hsym'
  subst s'
  have hinc := validSym_incompatibility (MlString.explode s)
  exact hinc.2.2.1 ⟨hs, hpre⟩

private theorem firstSet_nRelOps_notin_nEbase {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
  intro hb
  rw [firstSet_nRelOps (rest := [])] at ht
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at ht
  rcases ht with h | ⟨s, hsym, hs⟩
  · rw [h] at hb
    rw [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName] at hb
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, Set.mem_range, or_assoc] at hb
    rcases hb with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 |
      h12 | h13 | h14
    · cases h1
    · cases h2
    · cases h3
    · cases h4
    · rcases h5 with ⟨s', _, _, _, _, _, _, hsym'⟩
      cases hsym'
    · rcases h6 with ⟨s', hsym', hpre⟩
      cases hsym'
    · rcases h7 with ⟨str, s', _, _, hsym'⟩
      cases hsym'
    · rcases h8 with ⟨i, hi⟩
      cases hi
    · rcases h9 with ⟨m, hm⟩
      cases hm
    · rcases h10 with ⟨c, hc⟩
      cases hc
    · rcases h11 with ⟨n, hn⟩
      cases hn
    · rcases h12 with ⟨m, hm⟩
      cases hm
    · rcases h13 with ⟨str, s', _, _, _, hsym'⟩
      cases hsym'
    · rcases h14 with ⟨s', _, _, hsym'⟩
      cases hsym'
  · rw [hsym] at hb
    obtain ⟨s', hsym', hpre⟩ := nEbase_mem_symbolT hb
    have hs' : s = s' := Token.symbolT.inj hsym'
    subst s'
    have hinc := validSym_incompatibility (MlString.explode s)
    exact hinc.2.2.2.2.2.1 ⟨hs, hpre⟩

private theorem firstSet_nCompOps_notin_nEbase {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
  intro hb
  rw [firstSet_nCompOps (rest := [])] at ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with h | h
  · rw [h] at hb
    simp [firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName, isUpper_strsub_o] at hb
  · rw [h] at hb
    obtain ⟨s', hsym', hpre⟩ := nEbase_mem_symbolT hb
    have hs' : ofString ":=" = s' := Token.symbolT.inj hsym'
    subst s'
    simp [validPrefix_colon_eq] at hpre

private theorem firstSet_nAddOps_notin_nMultOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)])
    (hm : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) : False := by
  rw [firstSet_nAddOps (rest := [])] at ht
  rw [firstSet_nMultOps (rest := [])] at hm
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, or_assoc] at ht hm
  obtain ⟨s, hsym, hs⟩ := ht
  rw [hsym] at hm
  rcases hm with h | h | h | ⟨s', hsym', hmult⟩
  · cases h
  · cases h
  · cases h
  · have hs' : s = s' := Token.symbolT.inj hsym'
    subst s'
    have hinc := validSym_incompatibility (MlString.explode s)
    exact hinc.2.2.2.1 ⟨hs, hmult⟩

private theorem firstSet_nRelOps_notin_ops {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nMultOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nAddOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nListOps)] := by
  rw [firstSet_nRelOps (rest := [])] at ht
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at ht
  constructor
  · intro hm
    rw [firstSet_nMultOps (rest := [])] at hm
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, or_assoc] at hm
    rcases ht with h | ⟨s, hsym, hs⟩
    · rw [h] at hm
      rcases hm with h | h | h | ⟨s', hsym', hmult⟩
      · cases h
      · cases h
      · cases h
      · cases hsym'
    · rw [hsym] at hm
      rcases hm with h | h | h | ⟨s', hsym', hmult⟩
      · cases h
      · cases h
      · cases h
      · have hs' : s = s' := Token.symbolT.inj hsym'
        subst s'
        have hinc := validSym_incompatibility (MlString.explode s)
        exact hinc.2.2.2.2.2.2.1 ⟨hs, hmult⟩
  constructor
  · intro ha
    rw [firstSet_nAddOps (rest := [])] at ha
    simp only [Set.mem_ofPred_eq] at ha
    obtain ⟨s', hsym', hadd⟩ := ha
    rcases ht with h | ⟨s, hsym, hs⟩
    · rw [h] at hsym'
      cases hsym'
    · rw [hsym] at hsym'
      have hs' : s = s' := Token.symbolT.inj hsym'
      subst s'
      have hinc := validSym_incompatibility (MlString.explode s)
      exact hinc.1 ⟨hadd, hs⟩
  · intro hl
    rw [firstSet_nListOps (rest := [])] at hl
    simp only [Set.mem_ofPred_eq] at hl
    obtain ⟨s', hsym', hlist⟩ := hl
    rcases ht with h | ⟨s, hsym, hs⟩
    · rw [h] at hsym'
      cases hsym'
    · rw [hsym] at hsym'
      have hs' : s = s' := Token.symbolT.inj hsym'
      subst s'
      have hinc := validSym_incompatibility (MlString.explode s)
      exact hinc.2.2.2.2.1 ⟨hs, hlist⟩

private theorem firstSet_nCompOps_notin_nMultOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)])
    (hm : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) : False := by
  rw [firstSet_nCompOps (rest := [])] at ht
  rw [firstSet_nMultOps (rest := [])] at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_ofPred_eq, or_assoc] at ht hm
  rcases ht with h | h
  · rw [h] at hm
    rcases hm with h | h | h | ⟨s', hsym', hmult⟩
    · have h' := Token.alphaT.inj h
      exact ofString_o_ne_div h'
    · have h' := Token.alphaT.inj h
      exact ofString_o_ne_mod h'
    · cases h
    · cases hsym'
  · rw [h] at hm
    rcases hm with h | h | h | ⟨s', hsym', hmult⟩
    · cases h
    · cases h
    · cases h
    · have hs' : ofString ":=" = s' := Token.symbolT.inj hsym'
      subst s'
      simp [validMult_colon_eq] at hmult

private theorem firstSet_nCompOps_notin_nAddOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)])
    (ha : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)]) : False := by
  rw [firstSet_nCompOps (rest := [])] at ht
  rw [firstSet_nAddOps (rest := [])] at ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at ht ha
  obtain ⟨s', hsym', hadd⟩ := ha
  rcases ht with h | h
  · rw [h] at hsym'
    cases hsym'
  · rw [h] at hsym'
    have hs' : ofString ":=" = s' := Token.symbolT.inj hsym'
    subst s'
    simp [validAdd_colon_eq] at hadd

private theorem firstSet_nCompOps_notin_nListOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)])
    (hl : t ∈ firstSet cmlG [.nt (mkNT .nListOps)]) : False := by
  rw [firstSet_nCompOps (rest := [])] at ht
  rw [firstSet_nListOps (rest := [])] at hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at ht hl
  obtain ⟨s', hsym', hlist⟩ := hl
  rcases ht with h | h
  · rw [h] at hsym'
    cases hsym'
  · rw [h] at hsym'
    have hs' : ofString ":=" = s' := Token.symbolT.inj hsym'
    subst s'
    simp [validList_colon_eq] at hlist

private theorem firstSet_nCompOps_notin_nRelOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)])
    (hr : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)]) : False := by
  rw [firstSet_nCompOps (rest := [])] at ht
  rw [firstSet_nRelOps (rest := [])] at hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at ht hr
  rcases ht with h | h
  · rw [h] at hr
    rcases hr with h' | ⟨s', hsym', hrel⟩
    · cases h'
    · cases hsym'
  · rw [h] at hr
    rcases hr with h' | ⟨s', hsym', hrel⟩
    · cases h'
    · have hs' : ofString ":=" = s' := Token.symbolT.inj hsym'
      subst s'
      simp [validRel_colon_eq] at hrel

private theorem firstSet_nCompOps_notin_ops {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nMultOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nAddOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nListOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nRelOps)] :=
  ⟨fun h => firstSet_nCompOps_notin_nMultOps ht h,
    fun h => firstSet_nCompOps_notin_nAddOps ht h,
    fun h => firstSet_nCompOps_notin_nListOps ht h,
    fun h => firstSet_nCompOps_notin_nRelOps ht h⟩

private theorem andT_mem_stoppers_nFDecl :
    (.andT : Token) ∈ stoppers .nFDecl := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem stoppers_nAndFDecls_subset_nFDecl :
    stoppers .nAndFDecls ⊆ stoppers .nFDecl := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

private theorem before_mem_stoppers_nEcomp :
    (.alphaT (ofString "before") : Token) ∈ stoppers .nEcomp := by
  simp [stoppers, firstSet_nCompOps, firstSet_nRelOps, firstSet_nListOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    isUpper_strsub_before, ofString_before_ne_o, ofString_before_ne_div,
    ofString_before_ne_mod]

private theorem stoppers_nEbefore_subset_nEcomp :
    stoppers .nEbefore ⊆ stoppers .nEcomp := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

private theorem andalsoT_mem_stoppers_nEtyped :
    (.andalsoT : Token) ∈ stoppers .nEtyped := by
  simp [stoppers, firstSet_nCompOps, firstSet_nListOps, firstSet_nRelOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    firstSet_nTyOp]

private theorem stoppers_nElogicAND_subset_nEtyped :
    stoppers .nElogicAND ⊆ stoppers .nEtyped := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

private theorem orelseT_mem_stoppers_nElogicAND :
    (.orelseT : Token) ∈ stoppers .nElogicAND := by
  simp [stoppers, firstSet_nCompOps, firstSet_nListOps, firstSet_nRelOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    firstSet_nTyOp]

private theorem stoppers_nElogicOR_subset_nElogicAND :
    stoppers .nElogicOR ⊆ stoppers .nElogicAND := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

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
  exact complete_linfix_case (SEP := .tok .commaT) (Cnt := .nTyvarN)
    (N := .nTyVarList)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by intro n hn; cases hn)
    (hdomSEP := by intro n hn; cases hn)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers])
    (hCstop := by
      constructor <;> intro t ht <;> simp [stoppers])
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nTyvarN)
    (hnotNullC := not_nullable_TyvarN)
    (hnotPeg0SEP := by
      simpa [sym2peg] using (peg0_tokeq cmlPEG .commaT).mp)
    (hnotNullSEP := by simpa using nullable_CONS_TOK cmlG .commaT [])
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .tok .andT) (Cnt := .nFDecl)
    (N := .nAndFDecls)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by intro n hn; cases hn)
    (hdomSEP := by intro n hn; cases hn)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers])
    (hCstop := by
      constructor
      · intro t ht
        rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        subst t
        exact andT_mem_stoppers_nFDecl
      · exact stoppers_nAndFDecls_subset_nFDecl)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nFDecl)
    (hnotNullC := not_nullable_FDecl)
    (hnotPeg0SEP := by
      simpa [sym2peg] using (peg0_tokeq cmlPEG .andT).mp)
    (hnotNullSEP := by simpa using nullable_CONS_TOK cmlG .andT [])
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case
    (SEP := .tok (.alphaT (ofString "before"))) (Cnt := .nEcomp)
    (N := .nEbefore)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by intro n hn; cases hn)
    (hdomSEP := by intro n hn; cases hn)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers])
    (hCstop := by
      constructor
      · intro t ht
        rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        subst t
        exact before_mem_stoppers_nEcomp
      · exact stoppers_nEbefore_subset_nEcomp)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEcomp)
    (hnotNullC := not_nullable_Ecomp)
    (hnotPeg0SEP := by
      simpa [sym2peg] using
        (peg0_tokeq cmlPEG (.alphaT (ofString "before"))).mp)
    (hnotNullSEP := by
      simpa using nullable_CONS_TOK cmlG (.alphaT (ofString "before")) [])
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .tok .andalsoT) (Cnt := .nEtyped)
    (N := .nElogicAND)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by intro n hn; cases hn)
    (hdomSEP := by intro n hn; cases hn)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers])
    (hCstop := by
      constructor
      · intro t ht
        rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        subst t
        exact andalsoT_mem_stoppers_nEtyped
      · exact stoppers_nElogicAND_subset_nEtyped)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEtyped)
    (hnotNullC := not_nullable_Etyped)
    (hnotPeg0SEP := by
      simpa [sym2peg] using (peg0_tokeq cmlPEG .andalsoT).mp)
    (hnotNullSEP := by simpa using nullable_CONS_TOK cmlG .andalsoT [])
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .tok .orelseT) (Cnt := .nElogicAND)
    (N := .nElogicOR)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by intro n hn; cases hn)
    (hdomSEP := by intro n hn; cases hn)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers])
    (hCstop := by
      constructor
      · intro t ht
        rw [firstSet_TOK, Set.mem_singleton_iff] at ht
        subst t
        exact orelseT_mem_stoppers_nElogicAND
      · exact stoppers_nElogicOR_subset_nElogicAND)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nElogicAND)
    (hnotNullC := not_nullable_ElogicAND)
    (hnotPeg0SEP := by
      simpa [sym2peg] using (peg0_tokeq cmlPEG .orelseT).mp)
    (hnotNullSEP := by simpa using nullable_CONS_TOK cmlG .orelseT [])
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .nt (mkNT .nMultOps))
    (Cnt := .nEapp) (N := .nEmult)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact ⟨.nMultOps, rfl, by ntsMem, by simp [stoppers]⟩)
    (hdomSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      rw [← hn]
      complete_dom)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      have hmem : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)] := ht
      simp [stoppers]
      tauto)
    (hCstop := by
      constructor
      · intro t ht
        have hmem : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)] := ht
        simpa [stoppers] using firstSet_nMultOps_notin_nEbase hmem
      · intro t ht
        simp [stoppers] at ht ⊢
        tauto)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEapp)
    (hnotNullC := not_nullable_Eapp)
    (hnotPeg0SEP := by simpa [sym2peg] using notPeg0_nMultOps)
    (hnotNullSEP := not_nullable_MultOps)
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .nt (mkNT .nAddOps))
    (Cnt := .nEmult) (N := .nEadd)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact ⟨.nAddOps, rfl, by ntsMem, by simp [stoppers]⟩)
    (hdomSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      rw [← hn]
      complete_dom)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      have hmem : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)] := ht
      simp [stoppers]
      tauto)
    (hCstop := by
      constructor
      · intro t ht
        have hmem : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)] := ht
        have hbase := firstSet_nAddOps_notin_nEbase hmem
        have hmult := fun h => firstSet_nAddOps_notin_nMultOps hmem h
        simp [stoppers]
        tauto
      · intro t ht
        simp [stoppers] at ht ⊢
        tauto)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nEmult)
    (hnotNullC := not_nullable_Emult)
    (hnotPeg0SEP := by simpa [sym2peg] using notPeg0_nAddOps)
    (hnotNullSEP := not_nullable_AddOps)
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .nt (mkNT .nRelOps))
    (Cnt := .nElistop) (N := .nErel)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact ⟨.nRelOps, rfl, by ntsMem, by simp [stoppers]⟩)
    (hdomSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      rw [← hn]
      complete_dom)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      have hmem : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)] := ht
      simp [stoppers]
      tauto)
    (hCstop := by
      constructor
      · intro t ht
        have hmem : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)] := ht
        have hnot := firstSet_nRelOps_notin_ops hmem
        have hbase := firstSet_nRelOps_notin_nEbase hmem
        simp [stoppers]
        tauto
      · intro t ht
        simp [stoppers] at ht ⊢
        tauto)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nElistop)
    (hnotNullC := not_nullable_Elistop)
    (hnotPeg0SEP := by simpa [sym2peg] using notPeg0_nRelOps)
    (hnotNullSEP := not_nullable_RelOps)
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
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
  exact complete_linfix_case (SEP := .nt (mkNT .nCompOps))
    (Cnt := .nErel) (N := .nEcomp)
    (hdomN := by complete_dom) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact ⟨.nCompOps, rfl, by ntsMem, by simp [stoppers]⟩)
    (hdomSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      rw [← hn]
      complete_dom)
    (hdomC := by complete_dom)
    (hfirst := by
      intro t ht
      have hmem : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)] := ht
      simp [stoppers]
      tauto)
    (hCstop := by
      constructor
      · intro t ht
        have hmem : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)] := ht
        have hnot := firstSet_nCompOps_notin_ops hmem
        have hbase := firstSet_nCompOps_notin_nEbase hmem
        simp [stoppers]
        tauto
      · intro t ht
        simp [stoppers] at ht ⊢
        tauto)
    (hnotPeg0C := by simpa [sym2peg] using notPeg0_nErel)
    (hnotNullC := not_nullable_Erel)
    (hnotPeg0SEP := by simpa [sym2peg] using notPeg0_nCompOps)
    (hnotNullSEP := not_nullable_CompOps)
    (hFrule := hFrule)
    (hrankC := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe

end Flapjack.CakeParser
