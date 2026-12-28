module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes
public import Flapjack.CakeParser.PegComplete.DtypeComplete
public import Flapjack.CakeParser.PegComplete.EappComplete

@[expose] public section

/-! Completeness cases for the `nDType` and `nEapp` spines of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nDType (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nDType) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nDType) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType)
    (hfringe : realFringe (mkNd (mkNT .nDType) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDType) id)
      (.success sfx [mkNd (mkNT .nDType) subs] eo) := by
  have hstep : ∀ (pt' : PT) (pfx' sfx' : List (Token × Locs))
      (N : Nonterminal),
      pfx'.length < pfx.length ∧ validLptree cmlG pt' ∧
      mkNT N ∈ cmlPEG.rules.dom ∧ treeHead pt' = .nt (mkNT N) ∧
      realFringe pt' = pfx'.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers N) →
      ∃ eo, PegEval cmlPEG (pfx' ++ sfx', .nt (mkNT N) id)
        (.success sfx' [pt'] eo) := by
    intro pt' pfx' sfx' N hprem
    obtain ⟨hlt, hvalid', hdom', hhead', hfringe', hstop'⟩ := hprem
    have hrel : parsingRel pt' (mkNd (mkNT .nDType) subs) := by
      apply parsingRel_of_fringe_lt
      rw [hfringe', hfringe]
      simpa only [List.length_map] using hlt
    exact complete_child_auto (mkNd (mkNT .nDType) subs) pt' ih hrel N
      hdom' pfx' sfx' hvalid' hhead' hstop' hfringe'
  have hbase : ∀ (pt' : PT) (sfx' : List (Token × Locs)),
      validLptree cmlG pt' ∧ treeHead pt' = .nt (mkNT .nTbase) ∧
      realFringe pt' = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers .nEbase) →
      ∃ eo, PegEval cmlPEG (pfx ++ sfx', .nt (mkNT .nTbase) id)
        (.success sfx' [pt'] eo) := by
    intro pt' sfx' hprem
    obtain ⟨hvalid', hhead', hfringe', _⟩ := hprem
    have hrel : parsingRel pt' (mkNd (mkNT .nDType) subs) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringe', hfringe]
      · rw [hhead']
        have hpar : treeHead (mkNd (mkNT .nDType) subs) =
            .nt (mkNT .nDType) := treeHead_mkNd _ _
        rw [hpar]
        simp [parsingHeadRank, ntRank]
    exact complete_child_auto (mkNd (mkNT .nDType) subs) pt' ih hrel
      .nTbase (by complete_dom) pfx sfx' hvalid' hhead'
      (fun _ => by simp [stoppers]) hfringe'
  exact dtype_complete pfx ⟨hstep, hbase⟩ pfx (mkNd (mkNT .nDType) subs) sfx
    ⟨⟨[], by simp⟩, hvalid, treeHead_mkNd _ _,
      by simpa [CompleteTK] using hfringe, hstop⟩

theorem complete_nEapp (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEapp) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEapp) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEapp)
    (hfringe : realFringe (mkNd (mkNT .nEapp) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEapp) id)
      (.success sfx [mkNd (mkNT .nEapp) subs] eo) := by
  have hstep : ∀ (pt' : PT) (pfx' sfx' : List (Token × Locs))
      (N : Nonterminal),
      pfx'.length < pfx.length ∧ validLptree cmlG pt' ∧
      mkNT N ∈ cmlPEG.rules.dom ∧ treeHead pt' = .nt (mkNT N) ∧
      realFringe pt' = pfx'.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers N) →
      ∃ eo, PegEval cmlPEG (pfx' ++ sfx', .nt (mkNT N) id)
        (.success sfx' [pt'] eo) := by
    intro pt' pfx' sfx' N hprem
    obtain ⟨hlt, hvalid', hdom', hhead', hfringe', hstop'⟩ := hprem
    have hrel : parsingRel pt' (mkNd (mkNT .nEapp) subs) := by
      apply parsingRel_of_fringe_lt
      rw [hfringe', hfringe]
      simpa only [List.length_map] using hlt
    exact complete_child_auto (mkNd (mkNT .nEapp) subs) pt' ih hrel N
      hdom' pfx' sfx' hvalid' hhead' hstop' hfringe'
  have hbase : ∀ (pt' : PT) (sfx' : List (Token × Locs)),
      validLptree cmlG pt' ∧ treeHead pt' = .nt (mkNT .nEbase) ∧
      realFringe pt' = pfx.map (Prod.map Symbol.tok id) ∧
      (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers .nEbase) →
      ∃ eo, PegEval cmlPEG (pfx ++ sfx', .nt (mkNT .nEbase) id)
        (.success sfx' [pt'] eo) := by
    intro pt' sfx' hprem
    obtain ⟨hvalid', hhead', hfringe', hstop'⟩ := hprem
    have hrel : parsingRel pt' (mkNd (mkNT .nEapp) subs) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringe', hfringe]
      · rw [hhead']
        have hpar : treeHead (mkNd (mkNT .nEapp) subs) =
            .nt (mkNT .nEapp) := treeHead_mkNd _ _
        rw [hpar]
        simp [parsingHeadRank, ntRank]
    exact complete_child_auto (mkNd (mkNT .nEapp) subs) pt' ih hrel
      .nEbase (by complete_dom) pfx sfx' hvalid' hhead' hstop' hfringe'
  exact eapp_complete pfx ⟨hstep, hbase⟩ pfx (mkNd (mkNT .nEapp) subs) sfx
    ⟨⟨[], by simp⟩, hvalid, treeHead_mkNd _ _,
      by simpa [CompleteTK] using hfringe, hstop⟩

end Flapjack.CakeParser
