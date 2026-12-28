module

public import Flapjack.CakeParser.PegCompletePattern
public import Flapjack.CakeParser.PegComplete.TypeMonoCore

@[expose] public section

/-! Shared definitions and the lexicographic measure for
`Pattern_input_monotone0` (`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`). -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

def PatternMonoSet : Set Nonterminal :=
  {.nPbase, .nPtuple, .nPattern, .nPapp, .nPatternList, .nPas, .nPcons, .nV}

def PatternSuccClause (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  N ∈ PatternMonoSet →
    ∀ (i : List (Token × Locs)) (r : List CmlPT) (sfx : List (Token × Locs))
      (eo : Option (Locs × List HolChar)),
      (i ≠ [] → (holHd i).1 ∈ stoppers N) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) →
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo) →
      PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id) (.success (i ++ sfx) r eo)

def PatternListClause (i0 : List (Token × Locs)) (rlist : List (List CmlPT)) : Prop :=
  ∀ (i : List (Token × Locs)) (l : Locs) (sfx : List (Token × Locs))
    (res : List HolChar),
    (i ≠ [] → (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) →
    (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) →
    PegEvalList cmlPEG (i0, .nt (mkNT .nPbase) id) (i, rlist, (l, res)) →
    ∃ res' : Locs × List HolChar,
      PegEvalList cmlPEG (i0 ++ sfx, .nt (mkNT .nPbase) id)
        (i ++ sfx, rlist, res')

def PatternMonoAt (N : Nonterminal) (i0 : List (Token × Locs)) (b : Bool)
    (rlist : List (List CmlPT)) : Prop :=
  (b = false → PatternSuccClause N i0) ∧
    (b = true → N = .nPbase → PatternListClause i0 rlist)

abbrev PatKey := (((Nat × Nat) × Nat) × Nat)

def patKey (N : Nonterminal) (i0 : List (Token × Locs)) (b : Bool)
    (rlist : List (List CmlPT)) : PatKey :=
  (((i0.length, if b then 1 else 0), rlist.length), ntRank (mkNT N))

def PatKeyLt (x y : PatKey) : Prop :=
  Prod.Lex (Prod.Lex (Prod.Lex (fun a b : Nat => a < b)
      (fun a b : Nat => a < b)) (fun a b : Nat => a < b))
    (fun a b : Nat => a < b) x y

theorem patKeyLt_wf : WellFounded PatKeyLt := by
  have hnat : WellFounded (fun a b : Nat => a < b) := Nat.lt_wfRel.wf
  let hnatRel : WellFoundedRelation Nat := ⟨fun a b : Nat => a < b, hnat⟩
  have hinner : WellFounded (Prod.Lex (fun a b : Nat => a < b)
      (fun a b : Nat => a < b)) := (Prod.lex hnatRel hnatRel).wf
  let hinnerRel : WellFoundedRelation (Nat × Nat) :=
    ⟨Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b), hinner⟩
  have hmid : WellFounded (Prod.Lex
      (Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b))
      (fun a b : Nat => a < b)) := (Prod.lex hinnerRel hnatRel).wf
  let hmidRel : WellFoundedRelation ((Nat × Nat) × Nat) :=
    ⟨Prod.Lex (Prod.Lex (fun a b : Nat => a < b) (fun a b : Nat => a < b))
      (fun a b : Nat => a < b), hmid⟩
  exact (Prod.lex hmidRel hnatRel).wf

macro "pattern_side" : tactic => `(tactic| (
  first
  | (simp [ntRank]
     done)
  | (simp [PatternMonoSet]
     done)
  | (simp [TypeMonoSet]
     done)
  | (intro hh
     cases hh.1
     done)
  | (intro t ht
     simp [stoppers] at ht ⊢
     tauto
     done)
  | (intro _
     simp [holHd, stoppers, firstSet_nTyOp]
     done)
  | (omega
     done)
  | (simp [stoppers, firstSet_nTyOp]
     done)))

end Flapjack.CakeParser
