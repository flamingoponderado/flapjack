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

def PatternMonoBelow (N : Nonterminal) (i0 : List (Token × Locs)) (b : Bool)
    (rlist : List (List CmlPT)) : Prop :=
  ∀ (N' : Nonterminal) (i0' : List (Token × Locs)) (b' : Bool)
    (rlist' : List (List CmlPT)),
    PatKeyLt (patKey N' i0' b' rlist') (patKey N i0 b rlist) →
      PatternMonoAt N' i0' b' rlist'

theorem patKeyLt_of_input_lt {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} {b b' : Bool}
    {rlist rlist' : List (List CmlPT)} (h : i1.length < i0.length) :
    PatKeyLt (patKey N' i1 b' rlist') (patKey N i0 b rlist) := by
  unfold PatKeyLt patKey
  exact Prod.Lex.left _ _ (Prod.Lex.left _ _ (Prod.Lex.left _ _ (by simpa using h)))

theorem patKeyLt_of_bool_false {N N' : Nonterminal}
    {i0 : List (Token × Locs)} {rlist rlist' : List (List CmlPT)} :
    PatKeyLt (patKey N' i0 false rlist') (patKey N i0 true rlist) := by
  unfold PatKeyLt patKey
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Prod.Lex.left _ _
    (Prod.Lex.left _ _ (Prod.Lex.right _ (by decide)))

theorem patKeyLt_of_same_rank_lt {N N' : Nonterminal}
    {i0 : List (Token × Locs)} {b : Bool} {rlist : List (List CmlPT)}
    (hrank : ntRank (mkNT N') < ntRank (mkNT N)) :
    PatKeyLt (patKey N' i0 b rlist) (patKey N i0 b rlist) := by
  unfold PatKeyLt patKey
  exact Prod.Lex.right _ (by simpa using hrank)

theorem patKeyLt_of_len_le_rank_lt {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} {b : Bool} {rlist : List (List CmlPT)}
    (hle : i1.length ≤ i0.length)
    (hrank : ntRank (mkNT N') < ntRank (mkNT N)) :
    PatKeyLt (patKey N' i1 b rlist) (patKey N i0 b rlist) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact patKeyLt_of_input_lt hlt
  · unfold PatKeyLt patKey
    simp only [heq]
    exact Prod.Lex.right _ (by simpa using hrank)

theorem PatternMonoBelow.succ {N : Nonterminal} {i0 : List (Token × Locs)}
    {b : Bool} {rlist : List (List CmlPT)} (ih : PatternMonoBelow N i0 b rlist)
    {N' : Nonterminal} {i0' : List (Token × Locs)}
    (hlt : PatKeyLt (patKey N' i0' false rlist) (patKey N i0 b rlist)) :
    PatternSuccClause N' i0' :=
  (ih N' i0' false rlist hlt).1 rfl

theorem PatternMonoBelow.list {N : Nonterminal} {i0 : List (Token × Locs)}
    {b : Bool} {rlist : List (List CmlPT)} (ih : PatternMonoBelow N i0 b rlist)
    {i0' : List (Token × Locs)} {rlist' : List (List CmlPT)}
    (hlt : PatKeyLt (patKey .nPbase i0' true rlist') (patKey N i0 b rlist)) :
    PatternListClause i0' rlist' :=
  (ih .nPbase i0' true rlist' hlt).2 rfl rfl

theorem peg_failure_of_not_firstSet {N : Nonterminal} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnotin : tk ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (hnot : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, .nt (mkNT N) id) (.failure fl fe) :=
  peg_respects_firstSets (mkNT N) rest tk l ⟨hnotin, hnot, hmem⟩

theorem nPbase_failure_append
    (k sfx : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (hfail : PegEval cmlPEG (k, .nt (mkNT .nPbase) id) (.failure fl fe))
    (hst : k ≠ [] → (holHd k).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hstx : k = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) :
    ∃ fl' fe', PegEval cmlPEG (k ++ sfx, .nt (mkNT .nPbase) id)
      (.failure fl' fe') := by
  cases k with
  | nil =>
    cases sfx with
    | nil => exact ⟨fl, fe, by simpa using hfail⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
        simpa [holHd] using hstx ⟨rfl, by simp⟩
      have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
      exact peg_respects_firstSets (mkNT .nPbase) tl tk l
        ⟨hnot, notPeg0_nPbase, hmem⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      simpa [holHd] using hst (by simp)
    have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
    exact peg_respects_firstSets (mkNT .nPbase) (tl ++ sfx) tk l
      ⟨hnot, notPeg0_nPbase, hmem⟩

theorem pegEvalList_nPbase_append
    (sfx : List (Token × Locs))
    (P : List (Token × Locs) → Prop)
    (hmono : ∀ (j : List (Token × Locs)), P j →
      ∀ (k : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) →
        PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
          (.success (k ++ sfx) r eo))
    (hPres : ∀ (j k : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)), P j →
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) → P k)
    (j k : List (Token × Locs)) (pts : List (List CmlPT))
    (err : Locs × List HolChar)
    (hPj : P j)
    (hst : k ≠ [] → (holHd k).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hstx : k = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hlist : PegEvalList cmlPEG (j, .nt (mkNT .nPbase) id) (k, pts, err)) :
    ∃ err', PegEvalList cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
      (k ++ sfx, pts, err') := by
  revert j k err hPj hst hstx hlist
  induction pts with
  | nil =>
    intro j k err hPj hst hstx hlist
    cases hlist with
    | listNil e s fl fe hfail =>
      obtain ⟨fl', fe', hfail'⟩ :=
        nPbase_failure_append j sfx fl fe hfail hst hstx
      exact ⟨(fl', fe'), PegEvalList.listNil _ (j ++ sfx) fl' fe' hfail'⟩
  | cons pt pts ih =>
    intro j k err hPj hst hstx hlist
    cases hlist with
    | listCons e eo0 eo s0 s1 s2 c cs hstep hrest =>
      have hP1 : P s1 := hPres j s1 pt eo0 hPj hstep
      have hstep_ext := hmono j hPj s1 pt eo0 hstep
      obtain ⟨err', hrest_ext⟩ := ih s1 k err hP1 hst hstx hrest
      exact ⟨err', PegEvalList.listCons _ eo0 err' (j ++ sfx) (s1 ++ sfx)
        (k ++ sfx) pt pts hstep_ext hrest_ext⟩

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
