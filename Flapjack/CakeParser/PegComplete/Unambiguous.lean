module

public import Flapjack.CakeParser.PegComplete.CompletenessAssembly
public import Flapjack.Misc.GrammarTheory

@[expose] public section

/-! `cmlG_unambiguous` from `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem exists_map_eq_of_forall_mem {α β : Type} {f : α → β}
    (l : List β) (h : ∀ b ∈ l, ∃ a : α, f a = b) :
    ∃ l' : List α, l'.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons b t ih =>
    obtain ⟨a, ha⟩ := h b (by simp)
    obtain ⟨l', hl'⟩ := ih (fun x hx => h x (by simp [hx]))
    exact ⟨a :: l', by simp [ha, hl']⟩

private theorem exists_pfx_of_realFringe {pt : PT}
    (htokens : ∀ s, s ∈ treeFringe pt → ∃ t : Token, s = .tok t) :
    ∃ pfx : List (Token × Locs), realFringe pt = pfx.map CompleteTK := by
  have hm : ∀ x ∈ realFringe pt, ∃ y : Token × Locs, CompleteTK y = x := by
    intro x hx
    obtain ⟨x1, x2⟩ := x
    have hxfr : x1 ∈ treeFringe pt := by
      rw [ptree_fringe_real_fringe]
      exact List.mem_map_of_mem (f := Prod.fst) hx
    obtain ⟨t, ht⟩ := htokens x1 hxfr
    refine ⟨(t, x2), ?_⟩
    simp [CompleteTK, Prod.map, ht]
  obtain ⟨pfx, hpfx⟩ := exists_map_eq_of_forall_mem (realFringe pt) hm
  exact ⟨pfx, hpfx.symm⟩

/-- Original `cmlG_unambiguous` (`pegCompleteScript.sml:3567`): two valid
    parse trees with the same token head and fringe, one of whose fringes
    contains only tokens, are equal.  Length note: HOL is 23 lines from the
    Theorem line through QED; Lean is 76 lines including the pointwise map
    preimage helper, about 3.3x. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "cmlG_unambiguous"]
theorem cmlG_unambiguous (pt1 : PT) (N : Nonterminal) (pt2 : PT)
    (h : validLptree cmlG pt1 ∧ treeHead pt1 = .nt (mkNT N) ∧
      validLptree cmlG pt2 ∧ treeHead pt2 = .nt (mkNT N) ∧
      mkNT N ∈ cmlPEG.rules.dom ∧
      realFringe pt2 = realFringe pt1 ∧
      (∀ s, s ∈ treeFringe pt1 → ∃ t : Token, s = .tok t)) :
    pt1 = pt2 := by
  rcases h with ⟨hvalid1, hhead1, hvalid2, hhead2, hdom, hfrEq, htokens⟩
  obtain ⟨pfx, hfr1⟩ := exists_pfx_of_realFringe htokens
  have hfr2 : realFringe pt2 = pfx.map CompleteTK := by
    rw [hfrEq, hfr1]
  have hstop : ([] : List (Token × Locs)) ≠ [] →
      (holHd ([] : List (Token × Locs))).1 ∈ stoppers N := by
    intro h
    exact (h rfl).elim
  obtain ⟨eo1, h1⟩ := completeness pt1 N pfx []
    ⟨hvalid1, hhead1, hdom, hstop, hfr1⟩
  obtain ⟨eo2, h2⟩ := completeness pt2 N pfx []
    ⟨hvalid2, hhead2, hdom, hstop, hfr2⟩
  have h1' : PegEval cmlPEG (pfx, .nt (mkNT N) id)
      (.success [] [pt1] eo1) := by
    simpa using h1
  have h2' : PegEval cmlPEG (pfx, .nt (mkNT N) id)
      (.success [] [pt2] eo2) := by
    simpa using h2
  have hdet := ((peg_deterministic cmlPEG).1 pfx (.nt (mkNT N) id)
    (.success [] [pt1] eo1) h1' (.success [] [pt2] eo2)).mp h2'
  simp only [PegResult.success.injEq] at hdet
  obtain ⟨-, hpts, -⟩ := hdet
  simpa using hpts.symm

end Flapjack.CakeParser
