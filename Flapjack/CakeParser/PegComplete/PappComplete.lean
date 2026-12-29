module

public import Flapjack.CakeParser.PegComplete.CompletenessBasic
public import Flapjack.CakeParser.PegComplete.PatternCorollaries

@[expose] public section

/-! Counterpart for `papp_complete` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- Original `papp_complete` (`pegCompleteScript.sml:1670`): completeness for
    the `nPConApp` constructor-application spine.  Length note: HOL is 72 lines
    from the Theorem line through QED; Lean is 221 lines in this file plus the
    shared `CompletenessBasic` module (141 lines) and the separate
    `extend_Pbase_list` helper (44 lines in PatternCorollaries), 406 lines in
    total, about 5.6x HOL, disclosed per Q27. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "papp_complete"]
theorem papp_complete (master : List (Token × Locs))
    (h : (∀ (pt' : PT) (pfx' : List (Token × Locs)) (N : Nonterminal)
        (sfx' : List (Token × Locs)),
      pfx'.length < master.length ∧ validLptree cmlG pt' ∧
      mkNT N ∈ cmlPEG.rules.dom ∧ treeHead pt' = .nt (mkNT N) ∧
      realFringe pt' = pfx'.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers N) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (pfx' ++ sfx', .nt (mkNT N) id)
          (.success sfx' [pt'] eo)) ∧
    (∀ (pt' : PT) (sfx' : List (Token × Locs)),
      validLptree cmlG pt' ∧ treeHead pt' = .nt (mkNT .nConstructorName) ∧
      realFringe pt' = master.map (Prod.map Symbol.tok id) →
      ∃ eo : Option (Locs × List HolChar),
        PegEval cmlPEG (master ++ sfx', .nt (mkNT .nConstructorName) id)
          (.success sfx' [pt'] eo))) :
    ∀ (pfx : List (Token × Locs)) (accpt : PT) (sfx : List (Token × Locs)),
      pfx <+: master ∧ validLptree cmlG accpt ∧
      treeHead accpt = .nt (mkNT .nPConApp) ∧
      realFringe accpt = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPConApp) →
      ∃ (cpt : PT) (i : List (Token × Locs)) (bpts : List (List PT))
        (eo : Option (Locs × List HolChar)) (e : Locs × List HolChar),
        PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nConstructorName) id)
          (.success i [cpt] eo) ∧
        PegEvalList cmlPEG (i, .nt (mkNT .nPbase) id) (sfx, bpts, e) ∧
        accpt = List.foldl (fun pcpt bpt => bindNT0 .nPConApp [pcpt, bpt])
          (mkNd (mkNT .nPConApp) [cpt]) (List.flatten bpts) := by
  have key : ∀ (n : Nat) (pfx : List (Token × Locs)) (accpt : PT)
      (sfx : List (Token × Locs)),
      pfx.length = n →
      pfx <+: master ∧ validLptree cmlG accpt ∧
      treeHead accpt = .nt (mkNT .nPConApp) ∧
      realFringe accpt = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPConApp) →
      ∃ (cpt : PT) (i : List (Token × Locs)) (bpts : List (List PT))
        (eo : Option (Locs × List HolChar)) (e : Locs × List HolChar),
        PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nConstructorName) id)
          (.success i [cpt] eo) ∧
        PegEvalList cmlPEG (i, .nt (mkNT .nPbase) id) (sfx, bpts, e) ∧
        accpt = List.foldl (fun pcpt bpt => bindNT0 .nPConApp [pcpt, bpt])
          (mkNd (mkNT .nPConApp) [cpt]) (List.flatten bpts) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro pfx accpt sfx hlen hprem
      obtain ⟨hprefix, hvalid, hhead, hfringe, hstop⟩ := hprem
      obtain ⟨subs, hacc⟩ :=
        treeHead_nt_mkNode accpt .nPConApp pfx ⟨hhead, hvalid, hfringe⟩
      subst accpt
      rw [validLptree_mkNd] at hvalid
      obtain ⟨⟨prods, hlook, hprod⟩, hvalidChildren⟩ := hvalid
      rw [cmlG_lookup_PConApp] at hlook
      obtain rfl := Option.some.inj hlook
      rw [realFringe_mkNd] at hfringe
      have hprod' : subs.map treeHead =
          [.nt (mkNT .nConstructorName)] ∨
          subs.map treeHead =
            [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)] := by
        simpa using hprod
      rcases subs with _ | ⟨pcpt, rest1⟩
      · simp at hprod'
      rcases rest1 with _ | ⟨bpt, rest2⟩
      · simp only [List.map_cons, List.map_nil, List.cons.injEq,
          List.nil_eq] at hprod'
        rcases hprod' with hprodA | hprodB
        · obtain ⟨hheadC, -⟩ := hprodA
          have hvalidC : validLptree cmlG pcpt :=
            hvalidChildren pcpt (by simp)
          have hfrC : realFringe pcpt = pfx.map (Prod.map Symbol.tok id) := by
            simpa using hfringe
          have hparsename : ∃ eo : Option (Locs × List HolChar),
              PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nConstructorName) id)
                (.success sfx [pcpt] eo) := by
            by_cases hlt : pfx.length < master.length
            · have hmemCon : mkNT .nConstructorName ∈ cmlPEG.rules.dom := by
                rw [FDOM_cmlPEG]
                simp
              exact h.1 pcpt pfx .nConstructorName sfx
                ⟨hlt, hvalidC, hmemCon, hheadC, hfrC,
                  fun _ => by simp [stoppers]⟩
            · have hle : pfx.length ≤ master.length :=
                List.IsPrefix.length_le hprefix
              have heq : pfx.length = master.length := by omega
              have hpfxMaster : pfx = master := by
                rcases hprefix with ⟨tail, htail⟩
                have htlen : tail.length = 0 := by
                  have hl := congrArg List.length htail
                  simp only [List.length_append] at hl
                  omega
                have htail0 : tail = [] := List.eq_nil_of_length_eq_zero htlen
                rw [htail0, List.append_nil] at htail
                exact htail
              obtain ⟨eo, hpe⟩ := h.2 pcpt sfx
                ⟨hvalidC, hheadC, by
                  rw [← hpfxMaster]
                  exact hfrC⟩
              exact ⟨eo, by
                rw [hpfxMaster]
                exact hpe⟩
          have hstopP : sfx ≠ [] →
              (holHd sfx).1 ∉ firstSet cmlG [.nt (mkNT .nPbase)] := by
            intro hne
            have hm := hstop hne
            rw [stoppers_nPConApp_eq] at hm
            exact hm
          have hmemPbase : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
          obtain ⟨fl, fe, hfail⟩ :=
            nt_failure_of_notin .nPbase notPeg0_nPbase hmemPbase sfx hstopP
          obtain ⟨eo, hpe⟩ := hparsename
          refine ⟨pcpt, sfx, [], eo, (fl, fe), hpe, ?_, ?_⟩
          · exact PegEvalList.listNil (.nt (mkNT .nPbase) id) sfx fl fe hfail
          · simp
        · simp at hprodB
      rcases rest2 with _ | ⟨c3, rest3⟩
      · simp only [List.map_cons, List.map_nil, List.cons.injEq] at hprod'
        rcases hprod' with hprodA | hprodB
        · simp at hprodA
        · obtain ⟨hheadPc, hheadBp, -⟩ := hprodB
          have hvalidPc : validLptree cmlG pcpt :=
            hvalidChildren pcpt (by simp)
          have hvalidBp : validLptree cmlG bpt :=
            hvalidChildren bpt (by simp)
          have hfrAcc : realFringe pcpt ++ realFringe bpt =
              pfx.map (Prod.map Symbol.tok id) := by
            simpa using hfringe
          obtain ⟨pcf, bcf, hpfx, hfrPcM, hfrBpM⟩ :=
            map_eq_append_split (Prod.map Symbol.tok id) pfx
              (realFringe pcpt) (realFringe bpt) hfrAcc.symm
          have hfrPc : realFringe pcpt = pcf.map (Prod.map Symbol.tok id) :=
            hfrPcM.symm
          have hfrBp : realFringe bpt = bcf.map (Prod.map Symbol.tok id) :=
            hfrBpM.symm
          have hpcf_pos : 0 < pcf.length := by
            have hpos := rfringe_length_not_nullable cmlG
              (.nt (mkNT .nPConApp)) pcpt not_nullable_PConApp hheadPc hvalidPc
            rw [hfrPc, List.length_map] at hpos
            exact hpos
          have hbcf_pos : 0 < bcf.length := by
            have hpos := rfringe_length_not_nullable cmlG
              (.nt (mkNT .nPbase)) bpt not_nullable_Pbase hheadBp hvalidBp
            rw [hfrBp, List.length_map] at hpos
            exact hpos
          have hpfx_len : pfx.length = pcf.length + bcf.length := by
            rw [hpfx, List.length_append]
          have hpcf_lt_pfx : pcf.length < pfx.length := by omega
          have hpcf_lt_n : pcf.length < n := by omega
          have hbcf_lt_master : bcf.length < master.length := by
            have hle := List.IsPrefix.length_le hprefix
            omega
          have hpcf_prefix : pcf <+: master := by
            rcases hprefix with ⟨tail, htail⟩
            refine ⟨bcf ++ tail, ?_⟩
            rw [← htail, hpfx, List.append_assoc]
          obtain ⟨cpt, i, bpts, eo, e, hPCpe, hPClist, hPCeq⟩ :=
            ih pcf.length hpcf_lt_n pcf pcpt [] rfl
              ⟨hpcf_prefix, hvalidPc, hheadPc, hfrPc,
                fun hne => by simp at hne⟩
          have hstopPbase : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPbase := by
            intro _
            simp [stoppers]
          have hmemPbase : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
          have hmemPCon : mkNT .nPbase ∈ cmlPEG.rules.dom := by
            rw [FDOM_cmlPEG]
            simp
          obtain ⟨eoB, hBpe⟩ := h.1 bpt bcf .nPbase sfx
            ⟨hbcf_lt_master, hvalidBp, hmemPCon, hheadBp, hfrBp, hstopPbase⟩
          have hPCpe' : PegEval cmlPEG (pcf,
              .nt (mkNT .nConstructorName) id) (.success i [cpt] eo) := by
            simpa using hPCpe
          have hPcExt := nConstructorName_input_monotone pcf i [cpt] eo
            (bcf ++ sfx) hPCpe'
          have hPcExt' : PegEval cmlPEG (pfx ++ sfx,
              .nt (mkNT .nConstructorName) id)
              (.success (i ++ (bcf ++ sfx)) [cpt] eo) := by
            have heq : pfx ++ sfx = pcf ++ (bcf ++ sfx) := by
              rw [hpfx, List.append_assoc]
            rwa [heq]
          have hstopNotin : sfx ≠ [] →
              (holHd sfx).1 ∉ firstSet cmlG [.nt (mkNT .nPbase)] := by
            intro hne
            have hm := hstop hne
            rw [stoppers_nPConApp_eq] at hm
            exact hm
          obtain ⟨e', hlistExt⟩ :=
            extend_Pbase_list bpts i (bcf ++ sfx) sfx [bpt] e eoB
              ⟨hPClist, hBpe, hstopNotin⟩
          refine ⟨cpt, i ++ (bcf ++ sfx), bpts ++ [[bpt]], eo, e', hPcExt', ?_, ?_⟩
          · exact hlistExt
          · rw [List.flatten_append]
            simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
            rw [List.foldl_append, hPCeq]
            simp [List.foldl_cons, List.foldl_nil, bindNT0, mkNd]
      · simp only [List.map_cons, List.cons.injEq] at hprod'
        rcases hprod' with hprodA | hprodB
        · simp at hprodA
        · simp at hprodB
  intro pfx accpt sfx hprem
  exact key pfx.length pfx accpt sfx rfl hprem

end Flapjack.CakeParser
