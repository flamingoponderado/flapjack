module

public import Flapjack.NamespaceHOL

@[expose] public section

/-!
# Instance irrelevance for namespace lookups

`NamespaceHOL` and `TypeSystemHOL.Environments` elaborate their `DecidableEq`
arguments from the global instances, while `TypeSoundInvariants` and
`TypeSysProps.Environment` open a local `Classical.typeDecidableEq`. A statement
that combines a hypothesis elaborated under one choice with a goal elaborated
under the other (for example `tenvValOk` from `typeSoundInvariantsScript.sml`
against `weakTenv`'s `nsSub`) needs to know that `nsLookup` does not depend on
which `DecidableEq` instance is used. Every instance decides equality the same
way, so the two lookups agree. HOL has a single equality and no such split, so
these are Flapjack helpers rather than counterparts of source declarations.
-/
namespace Flapjack.NamespaceHOL

/-- Two `Decidable` proofs of the same proposition decide it identically. -/
theorem decide_irrel {p : Prop} (d1 d2 : Decidable p) : @decide p d1 = @decide p d2 := by
  cases d1 with
  | isTrue h1 =>
    cases d2 with
    | isTrue _ => rfl
    | isFalse h2 => exact absurd h1 h2
  | isFalse h1 =>
    cases d2 with
    | isTrue h2 => exact absurd h2 h1
    | isFalse _ => rfl

/-- Every `BEq` derived from a `DecidableEq` instance compares the same way. -/
theorem beq_decEq_irrel {α : Type} (d1 d2 : DecidableEq α) :
    @instBEqOfDecidableEq α d1 = @instBEqOfDecidableEq α d2 := by
  have h : (@instBEqOfDecidableEq α d1).beq = (@instBEqOfDecidableEq α d2).beq := by
    funext a b
    exact decide_irrel _ _
  exact congrArg BEq.mk h

/-- `List.lookup` depends only on the `BEq` comparison, not on its identity. -/
theorem lookup_beq_irrel {α β : Type} {b1 b2 : BEq α} (h : b1 = b2)
    (l : List (α × β)) (x : α) :
    @List.lookup α β b1 x l = @List.lookup α β b2 x l := by
  subst h
  rfl

/-- `nsLookup` is independent of the `DecidableEq` instances chosen for module
    names and identifier names. -/
theorem nsLookup_decEq_irrel {M N V : Type} (dM1 dM2 : DecidableEq M) (dN1 dN2 : DecidableEq N)
    (e : Namespace M N V) (id : Ident M N) :
    @nsLookup M N V dM1 dN1 e id = @nsLookup M N V dM2 dN2 e id := by
  induction id generalizing e with
  | short n =>
    cases e with
    | bind v _ =>
      exact lookup_beq_irrel (beq_decEq_irrel dN1 dN2) v n
  | long mn inner ih =>
    cases e with
    | bind _ m =>
      simp only [nsLookup]
      rw [lookup_beq_irrel (beq_decEq_irrel dM1 dM2) m mn]
      split
      · rfl
      · exact ih _

end Flapjack.NamespaceHOL
