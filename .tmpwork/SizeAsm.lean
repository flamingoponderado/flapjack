module

public import Flapjack.Misc.List.Size
public import Flapjack.Misc.GeneratedSize
public import Flapjack.Misc.AsmWriteBytearray
public import Mathlib.Tactic

@[expose] public section

namespace Flapjack

example {α β : Type} (f : α → Nat) (g : β → Nat) (ls : List (α × β)) :
    listSizeHOL (pairSizeHOL f g) ls =
      listSizeHOL f (ls.map Prod.fst) + listSizeHOL g (ls.map Prod.snd) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨a, b⟩ := p
      simp only [List.map_cons, listSizeHOL, pairSizeHOL, ih]
      omega

example {width : Nat} [NeZero width] (a : BitVec width) (bs : List (BitVec 8))
    (m1 : BitVec width → BitVec 8) (k : BitVec width) (m2 : BitVec width → BitVec 8)
    (h : m1 k = m2 k) :
    asmWriteBytearrayHOL a bs m1 k = asmWriteBytearrayHOL a bs m2 k := by
  induction bs generalizing a m1 m2 with
  | nil => exact h
  | cons x xs ih =>
      simp only [asmWriteBytearrayHOL]
      by_cases hk : k = a
      · simp only [if_pos hk]
      · simp only [if_neg hk]
        exact ih _ _ _ h
