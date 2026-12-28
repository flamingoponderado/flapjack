module

public import Flapjack.CakeParser.PegComplete
public import Flapjack.CakeParser.PegSoundMain

@[expose] public section

/-! The nullable-input results of the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml:271-298`, and
`not_peg0_peg_eval_NIL_NONE` (`:305`).

They live in their own module because `PegSoundMain` (through `PegEbaseParen`)
already imports `PegComplete`, so they cannot be stated beside the helpers in
`PegComplete.lean` without a cycle.

HOL's `nullableNT` overload is at the grammar's `num + nonterminal` symbol key,
so `nullableNT cmlG N` takes `N : Sum Nonterminal Nat` and the PEG symbol is
`.nt N id`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.Basis.Pure.MlString

/-- Original `peg_eval_NIL_NT` (`pegCompleteScript.sml:271-277`): a successful
`cmlPEG` parse of a nonterminal on empty input means the nonterminal is nullable
and nothing was consumed. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_NIL_NT"]
theorem pegEvalNilNt (eo : Option (Locs × List HolChar))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i : List (Token × Locs)) (N : Sum Nonterminal Nat)
    (h : PegEval cmlPEG ([], .nt N id) (.success i pts eo)) :
    nullableNT cmlG N ∧ i = [] := by
  obtain ⟨pt, rfl, hhead, hv, hfr⟩ := peg_sound N [] i pts eo h
  simp only [List.map_nil] at hfr
  have hsplit : realFringe pt = [] ∧ i = [] := by simpa using hfr.symm
  obtain ⟨hfrNil, hiNil⟩ := hsplit
  refine ⟨?_, hiNil⟩
  by_contra hnot
  have hpos := rfringe_length_not_nullable cmlG (.nt N) pt hnot hhead hv
  rw [hfrNil] at hpos
  simp at hpos

/-- Original `not_nullable_input_CONS` (`pegCompleteScript.sml:279-288`): a
non-nullable nonterminal consumes at most as much input as the tail after the
first symbol. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "not_nullable_input_CONS"]
theorem notNullableInputCons (eo : Option (Locs × List HolChar))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i i0 : List (Token × Locs)) (N : Sum Nonterminal Nat)
    (hnot : ¬ nullableNT cmlG N)
    (h : PegEval cmlPEG (i0, .nt N id) (.success i pts eo)) :
    ∃ ht l t, i0 = (ht, l) :: t ∧ i.length ≤ t.length := by
  cases i0 with
  | nil => exact absurd (pegEvalNilNt eo pts i N h).1 hnot
  | cons hd tl =>
    obtain ⟨ht, l⟩ := hd
    obtain ⟨pt, rfl, hhead, hv, hfr⟩ := peg_sound N ((ht, l) :: tl) i pts eo h
    refine ⟨ht, l, tl, rfl, ?_⟩
    have hpos := rfringe_length_not_nullable cmlG (.nt N) pt hnot hhead hv
    have hlen := congrArg List.length hfr
    simp only [List.length_map, List.length_cons, List.length_append] at hlen
    omega

/-- Original `not_nullable_seql_input_CONS` (`pegCompleteScript.sml:290-298`):
the same bound for a `seql` sequence whose head is a non-nullable nonterminal. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "not_nullable_seql_input_CONS"]
theorem notNullableSeqlInputCons (eo : Option (Locs × List HolChar))
    (pts : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (i : List (Token × Locs))
    (f : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs) →
      List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (rest : List (PegSym Token Nonterminal
      (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) (List HolChar)))
    (i0 : List (Token × Locs)) (N : Sum Nonterminal Nat)
    (hnot : ¬ nullableNT cmlG N)
    (h : PegEval cmlPEG (i0, seqlCml (.nt N id :: rest) f) (.success i pts eo)) :
    ∃ ht l t, i0 = (ht, l) :: t ∧ i.length ≤ t.length := by
  obtain ⟨r0, h0, hc⟩ := (pegEval_seqlCml_cons_all _ _ _ _ _ _).mp h
  rcases hc with ⟨fl, fe, rfl, hx⟩ | ⟨i1, rh, eo1, r2, rfl, h2, hc2⟩
  · cases hx
  rcases hc2 with ⟨fl, fe, rfl, hx⟩ | ⟨i2, rt, eopt2, rfl, hx⟩
  · cases hx
  obtain ⟨ht, l, t, hi0, hle⟩ := notNullableInputCons eo1 rh i1 i0 N hnot h0
  have hle2 := length_no_greater cmlPEG i1 (seqlCml rest id) i2 rt eopt2 h2
  obtain ⟨hiEq, -, -⟩ : i = i2 ∧ pts = f (rh ++ rt) ∧ eo = eopt2 := by
    simpa using hx
  subst hiEq
  exact ⟨ht, l, t, hi0, by omega⟩

/-- Original `not_peg0_peg_eval_NIL_NONE` (`pegCompleteScript.sml:305`): a
non-nullable expression reachable in a well-formed grammar cannot succeed on
empty input, so it must fail. HOL's free variables are bound in the typed
capture's order `sym, G`; the `[Nonempty γ]` instance renders HOL's always
inhabited result type, which the reviewed `Gexprs` applies through `holFrange`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "not_peg0_peg_eval_NIL_NONE"
  (total_function_inhabitants := [γ])]
theorem notPeg0PegEvalNilNone {α β γ ε : Type} [Nonempty γ] (sym : PegSym α β γ ε)
    (G : Peg α β γ ε) (h : ¬ Peg0 G sym ∧ sym ∈ Gexprs G ∧ wfG G) :
    ∃ fl fe, PegEval G ([], sym) (.failure fl fe) := by
  obtain ⟨h0, hmem, hwf⟩ := h
  obtain ⟨r, hr⟩ := peg_eval_total G hwf [] sym hmem
  cases r with
  | success i c eo =>
    have hlt := not_peg0_LENGTH_decreases G sym [] i c eo h0 hr
    simp at hlt
  | failure fl fe => exact ⟨fl, fe, hr⟩

end Flapjack.CakeParser
