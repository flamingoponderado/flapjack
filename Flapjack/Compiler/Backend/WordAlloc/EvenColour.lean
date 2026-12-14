module

public import Flapjack.Compiler.Backend.RegAlloc
public import Flapjack.Misc.Sptree

@[expose] public section

namespace Flapjack.WordAlloc

/-- Original `check_colouring_ok_alt_def` (`word_allocScript.sml:1579`): every
    interference component's assigned colours are distinct.  HOL's
    `ALL_DISTINCT` is Bool-valued, so Lean writes `decide (…).Nodup` (the
    `check_dup_ctors_def` convention); that carries the `DecidableEq` instance
    every HOL type has, the same rendering `findIndex_allDistinct_reverse`
    records.  HOL's two free type variables stay free. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "check_colouring_ok_alt_def"]
def checkColouringOkAlt {α β : Type} [DecidableEq α] (col : Nat → α) :
    List (Spt β) → Bool
  | [] => true
  | x :: xs =>
      decide ((sptToAList x).map (col ∘ Prod.fst)).Nodup && checkColouringOkAlt col xs

/-- The original physical-register constraint on the actual sparse-tree entries.
Virtual keys impose no constraint; no well-formedness or domain premise is added. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "every_even_colour_def"]
def everyEvenColour (colour : Spt Nat) : Bool :=
  (sptToAList colour).all fun (key, value) =>
    if isPhyVar key then value == key / 2 else true

end Flapjack.WordAlloc
