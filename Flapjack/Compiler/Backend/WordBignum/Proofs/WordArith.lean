module

public import Flapjack.Compiler.Backend.WordBignum.Proofs.Semantics
public import Flapjack.Misc.GeneratedSize
public import Flapjack.Misc.List.Size
public import Flapjack.Pancake.WordLang.GeneratedSize
public import Flapjack.Pancake.PanLang.Exp

@[expose] public section

/-! Small arithmetic and list facts used by the bignum generator's correctness
proof, ported from `cakeml/compiler/backend/proofs/word_bignumProofScript.sml`. -/
namespace Flapjack.Compiler.Backend.WordBignum

open Flapjack
open Flapjack.Misc.Multiword

/-- The boolean-to-word embedding is the source's two-value case split. -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "b2w_if"
  (words_as_type_indexed_bitvec)]
theorem b2w_if {width : Nat} [NeZero width] (b : Bool) :
    b2w b = if b then (1 : BitVec width) else 0 := by
  cases b
  · rfl
  · rfl

/-- The boolean-to-natural embedding is the source's two-value case split. -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "b2n_if"]
theorem b2n_if (b : Bool) : b2n b = if !b then 0 else 1 := by
  cases b
  · rfl
  · rfl

/-- HOL's generated `address_size`: every address constructor is nullary, so
the size is `0` (pinned by `address_size_def_typed`). -/
def addressSizeHOL (_ : Address) : Nat := 0

/-- HOL's generated `reg_imm_size` over `WordRegImm (BitVec width)`: the register
constructor contributes `1 + n` and the immediate contributes `1 + w2n w`
(pinned by `reg_imm_size_def_typed`) and the size parameter `f` is unused. -/
def regImmSizeHOL {width : Nat} [NeZero width] (_f : BitVec width → Nat) :
    WordRegImm (BitVec width) → Nat
  | .reg name => 1 + name
  | .imm value => 1 + value.toNat

/-- HOL's generated `mini_size` over the exact mini-language carrier
(`mini_size_def_typed` in `word_bignum_proof_typed_probe.out`), with the
generated `exp_size`, `address_size`, `cmp_size`, `reg_imm_size`, `list_size`
and `bool_size` functions of the source datatypes. -/
def miniSizeHOL {width : Nat} [NeZero width] (f : BitVec width → Nat) :
    Mini (BitVec width) → Nat
  | .skip => 0
  | .assign destination value => 1 + (destination + wordExpSizeHOL f value)
  | .delete registers => 1 + listSizeHOL (fun x : Nat => x) registers
  | .seq first second => 1 + (miniSizeHOL f first + miniSizeHOL f second)
  | .load first second address => 1 + (first + (second + addressSizeHOL address))
  | .store first second => 1 + (first + second)
  | .ite operator first right yes no =>
      1 + (Flapjack.Pancake.PanLang.cmpSizeHOL operator +
        (first + (regImmSizeHOL f right + (miniSizeHOL f yes + miniSizeHOL f no))))
  | .swap => 0
  | .add out carry left right carryIn =>
      1 + (out + (carry + (left +
        (regImmSizeHOL f right + regImmSizeHOL f carryIn))))
  | .sub out carry left right carryIn =>
      1 + (out + (carry + (left +
        (regImmSizeHOL f right + regImmSizeHOL f carryIn))))
  | .mul out carry left right => 1 + (out + (carry + (left + right)))
  | .div out carry left right divisor =>
      1 + (out + (carry + (left + (right + divisor))))
  | .loop recursiveCalls live body =>
      1 + (boolSizeHOL recursiveCalls +
        (listSizeHOL (fun x : Nat => x) live + miniSizeHOL f body))
  | .continue => 0
  | .recurse save names =>
      1 + (listSizeHOL (fun x : Nat => x) save +
        listSizeHOL (fun x : Nat => x) names)
  | .loopBody body => 1 + miniSizeHOL f body

/-- HOL `single_add_word_imp_0_1` (`word_bignumProofScript.sml:1895`): the
carry word of `single_add_word`, being a `b2w` Boolean embedding, is `0` or `1`.
Length note: HOL is 6 lines (1895-1900). Lean is 11 lines (about 1.8x). -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "single_add_word_imp_0_1"
  (words_as_type_indexed_bitvec)]
theorem single_add_word_imp_0_1 {width : Nat} [NeZero width]
    (x1 x2 x3 y1 y2 : BitVec width) :
    singleAddWord x1 x2 x3 = (y1, y2) → y2 ≠ 0 → y2 = 1 := by
  intro h hne
  rw [singleAddWord] at h
  rcases hsingle : singleAdd x1 x2 (decide (x3 ≠ 0)) with ⟨z, carry⟩
  rw [hsingle] at h
  simp only at h
  rcases h with ⟨rfl, rfl⟩
  cases carry
  all_goals simp [b2w, b2n] at hne ⊢

/-- A list position below the length splits the list as a prefix of exactly that
length, one element and a suffix. -/
@[hol "cakeml/compiler/backend/proofs/word_bignumProofScript.sml" "LESS_LENGTH_IMP_APPEND"]
theorem lessLengthImpAppend {α : Type} :
    ∀ (xs : List α) (n : Nat), n < xs.length →
      ∃ ys z zs, xs = ys ++ z :: zs ∧ ys.length = n := by
  intro xs
  induction xs with
  | nil =>
    intro n hn
    simp at hn
  | cons x xs ih =>
    intro n hn
    cases n with
    | zero =>
      exact ⟨[], x, xs, rfl, rfl⟩
    | succ n =>
      simp only [List.length_cons] at hn
      obtain ⟨ys, z, zs, hsplit, hlen⟩ := ih n (by omega)
      refine ⟨x :: ys, z, zs, ?_, ?_⟩
      · simp only [List.cons_append, hsplit]
      · simp only [List.length_cons, hlen]

end Flapjack.Compiler.Backend.WordBignum
