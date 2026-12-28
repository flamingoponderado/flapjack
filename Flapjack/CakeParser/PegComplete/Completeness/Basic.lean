module

public import Flapjack.CakeParser.PegComplete.CompletenessBasic
public import Flapjack.CakeParser.PegSimp

@[expose] public section

/-! Shared induction interface for `completeness` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- The token/parse-tree map used by the completeness statements. -/
abbrev CompleteTK :
    Token × Locs → Flapjack.Misc.Grammar.Symbol Token Nonterminal × Locs :=
  Prod.map Symbol.tok id

theorem completeTK_injective : Function.Injective CompleteTK := by
  intro a b h
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [CompleteTK, Prod.map, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  cases h1
  cases h2
  rfl

/-- The completeness proposition for one parse tree at an arbitrary head
    nonterminal, prefix and suffix.  This is the induction motive of the HOL
    `ho_match_mp_tac parsing_ind` proof. -/
noncomputable def CompleteAt (pt : PT) : Prop :=
  ∀ (N : Nonterminal) (pfx sfx : List (Token × Locs)),
    validLptree cmlG pt ∧ treeHead pt = .nt (mkNT N) ∧
    mkNT N ∈ cmlPEG.rules.dom ∧
    (sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) ∧
    realFringe pt = pfx.map CompleteTK →
    ∃ eo : Option (Locs × List HolChar),
      PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id) (.success sfx [pt] eo)

/-- The induction hypothesis available below one parse tree under in the
    lexicographic `parsing_ind` measure. -/
noncomputable def CompleteBelow (pt : PT) : Prop :=
  ∀ pt', parsingRel pt' pt → CompleteAt pt'

theorem completeAt_of_rel {pt pt' : PT} (ih : CompleteBelow pt)
    (h : parsingRel pt' pt) : CompleteAt pt' :=
  ih pt' h

macro "complete_dom" : tactic => `(tactic| (
  rw [FDOM_cmlPEG]
  simp))

/-- Apply the induction hypothesis to a child tree. -/
theorem complete_child (pt child : PT) (ih : CompleteBelow pt)
    (hrel : parsingRel child pt) (N : Nonterminal)
    (pfx sfx : List (Token × Locs))
    (hvalid : validLptree cmlG child) (hhead : treeHead child = .nt (mkNT N))
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe child = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [child] eo) :=
  ih child hrel N pfx sfx ⟨hvalid, hhead, hdom, hstop, hfringe⟩

theorem parsingRel_of_fringe_lt {child parent : PT}
    (h : (realFringe child).length < (realFringe parent).length) :
    parsingRel child parent :=
  Or.inl h

theorem parsingRel_of_fringe_eq {child parent : PT}
    (hfr : realFringe child = realFringe parent)
    (hrank : parsingHeadRank (treeHead child) < parsingHeadRank (treeHead parent)) :
    parsingRel child parent :=
  Or.inr ⟨hfr, hrank⟩

/-- Invert a one-token mapped fringe equality. -/
theorem map_CompleteTK_eq_singleton {pfx : List (Token × Locs)}
    {tk : Token} {l : Locs}
    (h : pfx.map CompleteTK = [(Symbol.tok tk, l)]) :
    pfx = [(tk, l)] := by
  obtain ⟨p, rfl, hp⟩ := List.map_eq_singleton_iff.mp h
  obtain ⟨tk', l'⟩ := p
  simp only [CompleteTK, Prod.map, Prod.mk.injEq] at hp
  obtain ⟨h1, h2⟩ := hp
  cases h1
  cases h2
  rfl

end Flapjack.CakeParser
