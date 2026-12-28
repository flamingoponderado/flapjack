module

public import Flapjack.CakeParser.PegFirstSets
public import Flapjack.CakeParser.PegCompleteNullable
public import Flapjack.CakeParser.PegCmlRules

@[expose] public section

/-! Counterpart for the input-monotonicity half of the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

`nTyOplist_input_monotone` (`:1105`) is the repetition-list monotonicity that
HOL proves by induction on the list of parsed type operators, using
`nTyOp_input_monotone'` for the head and the stop set `stoppers nDType` for the
empty-tail case.  The `Gexprs` membership HOL reads off its computed
`PEG_exprs` set comes from the ported `NTS_in_PEG_exprs` table.  The type
input-monotonicity case lemmas live in `PegComplete.TypeMonotone`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- Every grammar key's `Gexprs` membership, read off the ported
    `NTS_in_PEG_exprs` conjunction table. -/
macro "ntsMem" : tactic => `(tactic| (
  have hnts := NTS_in_PEG_exprs
  tauto))

/-- Original `nTyOplist_input_monotone` (`pegCompleteScript.sml:1105`): a
    repetition of `nTyOp` parses whose tail stops at `stoppers nDType` still
    parses the same type operators when the rest of the input is extended.
    HOL proves it by induction on the parse list: the empty list keeps its
    failure (`not_peg0_peg_eval_NIL_NONE` on empty input,
    `peg_respects_firstSets` when the extension starts with a stop token, and
    rule expansion otherwise), and the cons case replays the head through
    `nTyOp_input_monotone'` and the tail through the induction hypothesis. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nTyOplist_input_monotone"]
theorem nTyOplist_input_monotone
    (pts : List (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)))
    (res : Locs × List HolChar)
    (i0 i sfx : List (Token × Locs))
    (h1 : PegEvalList cmlPEG (i0, .nt (mkNT .nTyOp) id) (i, pts, res))
    (h2 : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType) :
    ∃ res', PegEvalList cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id) (i ++ sfx, pts, res') := by
  induction pts generalizing res i0 i sfx with
  | nil =>
    cases h1 with
    | listNil e s fl fe hpe =>
      cases i0 with
      | nil =>
        cases sfx with
        | nil =>
          obtain ⟨fl', fe', hf⟩ := notPeg0PegEvalNilNone (.nt (mkNT .nTyOp) id) cmlPEG
            ⟨notPeg0_nTyOp, by ntsMem, PEG_wellformed⟩
          exact ⟨(fl', fe'), PegEvalList.listNil _ [] fl' fe' hf⟩
        | cons hd tl =>
          obtain ⟨t, l⟩ := hd
          have hstop : (holHd ((t, l) :: tl)).1 ∈ stoppers .nDType := h2 ⟨rfl, by simp⟩
          have hns : t ∉ firstSet cmlG [Symbol.nt (mkNT .nTyOp)] := by
            simpa [holHd, stoppers] using hstop
          obtain ⟨fl', fe', hf⟩ := peg_respects_firstSets (Sum.inl .nTyOp) tl t l
            ⟨hns, notPeg0_nTyOp, by ntsMem⟩
          exact ⟨(fl', fe'), PegEvalList.listNil _ _ fl' fe' hf⟩
      | cons hd tl =>
        obtain ⟨h, l⟩ := hd
        exact ⟨(fl, fe), PegEvalList.listNil _ _ fl fe
          (nTyOp_failure_append h l tl sfx fl fe hpe)⟩
  | cons pt pts ih =>
    cases h1 with
    | listCons e eo0 eo s0 s1 s2 c cs hpe hrest =>
      have hmono := nTyOp_input_monotone' i0 s1 pt eo0 sfx hpe
      have hpe' : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id)
          (.success (s1 ++ sfx) pt eo0) := (hmono _).mpr rfl
      obtain ⟨res', hres'⟩ := ih res s1 i sfx hrest h2
      exact ⟨res', PegEvalList.listCons _ _ _ _ _ _ pt pts hpe' hres'⟩

/-- Original `peg_respects_firstSets'` (`pegCompleteScript.sml:996`): a
    successful non-`Peg0` reachable nonterminal parse puts its first token in
    its first set. HOL takes the contrapositive of `peg_respects_firstSets` and
    applies determinism; the Lean proof follows the same route. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_respects_firstSets'"]
theorem peg_respects_firstSets' (eo : Option (Locs × List HolChar))
    (res : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (sfx : List (Token × Locs)) (N : Sum Nonterminal Nat) (rest : List (Token × Locs))
    (l : Locs) (t : Token)
    (h : PegEval cmlPEG ((t, l) :: rest, .nt N id) (.success sfx res eo) ∧
      (.nt N id) ∈ Gexprs cmlPEG ∧ ¬ Peg0 cmlPEG (.nt N id)) :
    t ∈ firstSet cmlG [Symbol.nt N] := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hnot
  obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets N rest t l ⟨hnot, h3, h2⟩
  have hdet := (peg_deterministic cmlPEG).1 ((t, l) :: rest) (.nt N id)
    (.success sfx res eo) h1
  exact absurd ((hdet (.failure fl fe)).mp hf) (by simp)

/-- Original `peg_eval_TyOp_LparT[local,simp]` (`pegCompleteScript.sml:1131`):
    `nTyOp` cannot succeed on an input starting with `(`. HOL derives it from
    `peg_respects_firstSets'`; the Lean proof is the same argument with the
    ported `NTS_in_PEG_exprs` membership and `notPeg0_nTyOp`.  Length note:
    HOL is 5 lines from the Theorem line through QED (1 proof line); Lean
    statement and proof are 14 lines (8 proof lines), about 2.8x whole (8x
    proof against proof). -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_TyOp_LparT"]
theorem pegEvalTyOpLparT (loc : Locs) (i0 : List (Token × Locs))
    (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) :
    PegEval cmlPEG ((.lparT, loc) :: i0, .nt (mkNT .nTyOp) id) (.success i r eo) ↔
      False := by
  constructor
  · intro h
    have hmem : (.lparT : Token) ∈ firstSet cmlG [Symbol.nt (mkNT .nTyOp)] :=
      peg_respects_firstSets' eo r i (Sum.inl .nTyOp) i0 loc .lparT
        ⟨h, by ntsMem, notPeg0_nTyOp⟩
    simp [firstSet_nTyOp] at hmem
  · intro h
    exact False.elim h

/-- A list whose `map` is a concatenation splits into a preimage prefix and
    suffix, matching HOL's `MAP_EQ_APPEND` rewrites. -/
theorem map_eq_append_split {α β : Type} (f : α → β) :
    ∀ (l : List α) (a b : List β), l.map f = a ++ b →
      ∃ l1 l2, l = l1 ++ l2 ∧ l1.map f = a ∧ l2.map f = b := by
  intro l a
  induction a generalizing l with
  | nil =>
    intro b h
    exact ⟨[], l, by simp, rfl, h⟩
  | cons a0 a' ih =>
    intro b h
    cases l with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨l1, l2, hl, hl1, hl2⟩ := ih xs b h2
      exact ⟨x :: l1, l2, by simp [hl], by simp [h1, hl1], hl2⟩

/-- The grammar's `nEapp` production: an applied expression is an applied
    expression followed by a base expression, or a base expression. -/
theorem cmlG_lookup_Eapp :
    cmlG.rules.lookup (mkNT .nEapp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
          rhs = [.nt (mkNT .nEbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

end Flapjack.CakeParser
