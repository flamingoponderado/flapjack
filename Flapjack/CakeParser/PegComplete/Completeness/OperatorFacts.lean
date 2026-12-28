module

public import Flapjack.CakeParser.PegExt
public import Flapjack.CakeParser.PegComplete.Completeness.Lookups

@[expose] public section

/-! Shared operator-token facts for the completeness cases of
`pegCompleteScript.sml`.  HOL's `stoppers_def` and `validSym_incompatibility`
simp bundle is split here into the individual disjointness facts, so the case
files can close their stop-set obligations with `operator_side`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Grammar

theorem isUpper_strsub_div :
    isUpperChar (strsub (ofString "div") 0) = false := by decide

theorem isUpper_strsub_mod :
    isUpperChar (strsub (ofString "mod") 0) = false := by decide

theorem isUpper_strsub_before :
    isUpperChar (strsub (ofString "before") 0) = false := by decide

theorem isUpper_strsub_o :
    isUpperChar (strsub (ofString "o") 0) = false := by decide

theorem ofString_o_ne_div : ofString "o" ≠ ofString "div" := by decide

theorem ofString_o_ne_mod : ofString "o" ≠ ofString "mod" := by decide

theorem ofString_before_ne_div : ofString "before" ≠ ofString "div" := by decide

theorem ofString_before_ne_mod : ofString "before" ≠ ofString "mod" := by decide

theorem ofString_before_ne_o : ofString "before" ≠ ofString "o" := by decide

theorem validPrefix_colon_eq :
    validPrefixSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

theorem validAdd_colon_eq :
    validAddSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

theorem validList_colon_eq :
    validListSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

theorem validRel_colon_eq :
    validRelSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

theorem validMult_colon_eq :
    validMultSym [BitVec.ofNat 8 58, BitVec.ofNat 8 61] = false := by decide

theorem nEbase_mem_symbolT {s : MlString}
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

theorem firstSet_nMultOps_notin_nEbase {t : Token}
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

theorem firstSet_nAddOps_notin_nEbase {t : Token}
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

theorem firstSet_nRelOps_notin_nEbase {t : Token}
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

theorem firstSet_nListOps_notin_nEbase {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nListOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nEbase)] := by
  intro hb
  rw [firstSet_nListOps (rest := [])] at ht
  simp only [Set.mem_ofPred_eq] at ht
  obtain ⟨s, hsym, hs⟩ := ht
  rw [hsym] at hb
  obtain ⟨s', hsym', hpre⟩ := nEbase_mem_symbolT hb
  have hs' : s = s' := Token.symbolT.inj hsym'
  subst s'
  have hinc := validSym_incompatibility (MlString.explode s)
  exact hinc.2.2.2.2.2.2.2.1 ⟨hs, hpre⟩

theorem firstSet_nListOps_notin_nMultOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nListOps)])
    (hm : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) : False := by
  rw [firstSet_nListOps (rest := [])] at ht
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
    exact hinc.2.2.2.2.2.2.2.2.1 ⟨hs, hmult⟩

theorem firstSet_nListOps_notin_nAddOps {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nListOps)])
    (ha : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)]) : False := by
  rw [firstSet_nListOps (rest := [])] at ht
  rw [firstSet_nAddOps (rest := [])] at ha
  simp only [Set.mem_ofPred_eq] at ht ha
  obtain ⟨s, hsym, hs⟩ := ht
  obtain ⟨s', hsym', hadd⟩ := ha
  rw [hsym] at hsym'
  have hs' : s = s' := Token.symbolT.inj hsym'
  subst s'
  have hinc := validSym_incompatibility (MlString.explode s)
  exact hinc.2.1 ⟨hadd, hs⟩

theorem firstSet_nCompOps_notin_nEbase {t : Token}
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

theorem firstSet_nAddOps_notin_nMultOps {t : Token}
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

theorem firstSet_nRelOps_notin_ops {t : Token}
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

theorem firstSet_nCompOps_notin_nMultOps {t : Token}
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

theorem firstSet_nCompOps_notin_nAddOps {t : Token}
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

theorem firstSet_nCompOps_notin_nListOps {t : Token}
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

theorem firstSet_nCompOps_notin_nRelOps {t : Token}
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

theorem firstSet_nCompOps_notin_ops {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)]) :
    t ∉ firstSet cmlG [.nt (mkNT .nMultOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nAddOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nListOps)] ∧
      t ∉ firstSet cmlG [.nt (mkNT .nRelOps)] :=
  ⟨fun h => firstSet_nCompOps_notin_nMultOps ht h,
    fun h => firstSet_nCompOps_notin_nAddOps ht h,
    fun h => firstSet_nCompOps_notin_nListOps ht h,
    fun h => firstSet_nCompOps_notin_nRelOps ht h⟩

theorem not_nullable_FDecl : ¬ nullable cmlG [.nt (mkNT .nFDecl)] := by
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

theorem andT_mem_stoppers_nFDecl :
    (.andT : Token) ∈ stoppers .nFDecl := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

theorem stoppers_nAndFDecls_subset_nFDecl :
    stoppers .nAndFDecls ⊆ stoppers .nFDecl := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem before_mem_stoppers_nEcomp :
    (.alphaT (ofString "before") : Token) ∈ stoppers .nEcomp := by
  simp [stoppers, firstSet_nCompOps, firstSet_nRelOps, firstSet_nListOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    isUpper_strsub_before, ofString_before_ne_o, ofString_before_ne_div,
    ofString_before_ne_mod]

theorem stoppers_nEbefore_subset_nEcomp :
    stoppers .nEbefore ⊆ stoppers .nEcomp := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem andalsoT_mem_stoppers_nEtyped :
    (.andalsoT : Token) ∈ stoppers .nEtyped := by
  simp [stoppers, firstSet_nCompOps, firstSet_nListOps, firstSet_nRelOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    firstSet_nTyOp]

theorem stoppers_nElogicAND_subset_nEtyped :
    stoppers .nElogicAND ⊆ stoppers .nEtyped := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem orelseT_mem_stoppers_nElogicAND :
    (.orelseT : Token) ∈ stoppers .nElogicAND := by
  simp [stoppers, firstSet_nCompOps, firstSet_nListOps, firstSet_nRelOps,
    firstSet_nMultOps, firstSet_nAddOps, firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName,
    firstSet_nTyOp]

theorem stoppers_nElogicOR_subset_nElogicAND :
    stoppers .nElogicOR ⊆ stoppers .nElogicAND := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem firstSet_nMultOps_notin_stoppers_nEmult {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) :
    t ∉ stoppers .nEmult := by
  intro h
  simp [stoppers] at h
  tauto

theorem firstSet_nMultOps_subset_stoppers_nEapp {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nMultOps)]) :
    t ∈ stoppers .nEapp := by
  simp [stoppers, firstSet_nMultOps_notin_nEbase ht]

theorem stoppers_nEmult_subset_nEapp :
    stoppers .nEmult ⊆ stoppers .nEapp := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem firstSet_nAddOps_notin_stoppers_nEadd {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)]) :
    t ∉ stoppers .nEadd := by
  intro h
  simp [stoppers] at h
  tauto

theorem firstSet_nAddOps_subset_stoppers_nEmult {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nAddOps)]) :
    t ∈ stoppers .nEmult := by
  have h1 := firstSet_nAddOps_notin_nEbase ht
  have h2 := fun h => firstSet_nAddOps_notin_nMultOps ht h
  simp [stoppers]
  tauto

theorem stoppers_nEadd_subset_nEmult :
    stoppers .nEadd ⊆ stoppers .nEmult := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem firstSet_nRelOps_notin_stoppers_nErel {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)]) :
    t ∉ stoppers .nErel := by
  intro h
  simp [stoppers] at h
  tauto

theorem firstSet_nRelOps_subset_stoppers_nElistop {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nRelOps)]) :
    t ∈ stoppers .nElistop := by
  have h1 := firstSet_nRelOps_notin_nEbase ht
  have h2 := firstSet_nRelOps_notin_ops ht
  simp [stoppers]
  tauto

theorem stoppers_nErel_subset_nElistop :
    stoppers .nErel ⊆ stoppers .nElistop := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

theorem firstSet_nCompOps_notin_stoppers_nEcomp {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)]) :
    t ∉ stoppers .nEcomp := by
  intro h
  simp [stoppers] at h
  tauto

theorem firstSet_nCompOps_subset_stoppers_nErel {t : Token}
    (ht : t ∈ firstSet cmlG [.nt (mkNT .nCompOps)]) :
    t ∈ stoppers .nErel := by
  have h1 := firstSet_nCompOps_notin_nEbase ht
  have h2 := firstSet_nCompOps_notin_ops ht
  simp [stoppers]
  tauto

theorem stoppers_nEcomp_subset_nErel :
    stoppers .nEcomp ⊆ stoppers .nErel := by
  intro t ht
  simp [stoppers] at ht ⊢
  tauto

/-- Close the repeated stop-set side obligations of the operator cases in
`completeness`.  Token separators reduce to a singleton membership, while a
nonterminal separator uses the first-set unfolding and the operator
disjointness facts above. -/
macro "operator_side" : tactic => `(tactic| (
  first
  | (intro n hn
     cases hn
     done)
  | (simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nAddOps,
      firstSet_nRelOps, firstSet_nListOps, firstSet_nCompOps,
      firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName, firstSet_nTyOp, isUpper_strsub_div,
      isUpper_strsub_mod, isUpper_strsub_before, isUpper_strsub_o,
      ofString_o_ne_div, ofString_o_ne_mod, ofString_before_ne_div,
      ofString_before_ne_mod, ofString_before_ne_o, validPrefix_colon_eq,
      validAdd_colon_eq, validList_colon_eq, validRel_colon_eq,
      validMult_colon_eq]
     try tauto
     done)
  | (intro t ht
     simp [stoppers, nestoppers] at ht ⊢
     tauto
     done)
  | (intro t ht
     simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nAddOps,
       firstSet_nRelOps, firstSet_nListOps, firstSet_nCompOps,
       firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
       firstSet_nConstructorName, firstSet_nTyOp, firstSet_nUQTyOp,
       isUpper_strsub_div, isUpper_strsub_mod, isUpper_strsub_before,
       isUpper_strsub_o, ofString_o_ne_div, ofString_o_ne_mod,
       ofString_before_ne_div, ofString_before_ne_mod,
       ofString_before_ne_o, validPrefix_colon_eq, validAdd_colon_eq,
       validList_colon_eq, validRel_colon_eq, validMult_colon_eq] at ht ⊢
     tauto
     done)
  | (intro t ht
     simp only [firstSet_nMultOps, firstSet_nAddOps, firstSet_nRelOps,
       firstSet_nListOps, firstSet_nCompOps, firstSet_nEbase,
       Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
       Set.mem_ofPred_eq, Set.mem_range, or_assoc] at ht ⊢
     simp only [firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
       firstSet_nConstructorName, Set.mem_union, Set.mem_insert_iff,
       Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_range,
       or_assoc] at *
     try tauto
     done)
))

end Flapjack.CakeParser
