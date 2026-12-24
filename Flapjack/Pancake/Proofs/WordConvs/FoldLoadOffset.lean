module

public import Flapjack.Compiler.Backend.WordInst.Proofs.FoldLoadOffset
public import Flapjack.Pancake.WordConvs.FullInstOkLess
public import Flapjack.Pancake.WordConvs.NotCreated

@[expose] public section

/-!
# `foldLoadOffset` keeps the syntactic conventions

`foldLoadOffset` (`WordInst.lean`) only rewrites an assignment and the sub-word load
after it, so labels, handlers and created sub-programs are untouched; the new load
carries an offset that `foldLoadPair` checked against the configuration. Flapjack
extension, no HOL counterpart.
-/

namespace Flapjack.WordConvs
open Flapjack Flapjack.Compiler.Backend.WordInst Flapjack.Compiler.Encoders.Asm

variable {width : Nat} [NeZero width] (c : AsmConfigExact width)

/-- The common proof: `foldLoadOffset` does not change a quantity that ignores
assignments and instructions; `$defn` is the quantity's defining equation. -/
local macro "fold_load_conv" defn:ident : tactic => `(tactic| (
  intro program
  induction program using
      (measure (fun p : WordLangProgHOL (BitVec width) => sizeOf p)).wf.induction with
  | h program ih =>
    fun_cases foldLoadOffset c program
    case case1 q a b a' b' hp =>
      obtain ⟨t, e, w, m, h1, h2, h3, h4, -⟩ := foldLoadPair_some c _ _ _ _ hp
      subst h1 h2 h3 h4
      simp only [$defn:ident]
      rw [ih q (by change sizeOf _ < sizeOf _; simp <;> omega)]
    case case2 q a b hp =>
      simp only [$defn:ident]
      rw [ih (.seq q a) (by change sizeOf _ < sizeOf _; simp <;> omega),
        ih b (by change sizeOf _ < sizeOf _; simp <;> omega)]
      simp only [$defn:ident]
    case case3 a b hs a' b' hp =>
      obtain ⟨t, e, w, m, h1, h2, h3, h4, -⟩ := foldLoadPair_some c _ _ _ _ hp
      subst h1 h2 h3 h4
      simp only [$defn:ident]
    case case4 a b hs hp =>
      simp only [$defn:ident]
      rw [ih a (by change sizeOf _ < sizeOf _; simp <;> omega),
        ih b (by change sizeOf _ < sizeOf _; simp <;> omega)]
    case case5 p1 =>
      simp only [$defn:ident]
      rw [ih p1 (by change sizeOf _ < sizeOf _; simp <;> omega)]
    case case6 c1 c2 =>
      simp only [$defn:ident]
      rw [ih c1 (by change sizeOf _ < sizeOf _; simp <;> omega),
        ih c2 (by change sizeOf _ < sizeOf _; simp <;> omega)]
    case case7 ret dest args handler retsel handlersel =>
      rcases ret with _ | ⟨n, names, rh, l1, l2⟩ <;>
        rcases handler with _ | ⟨hn, hb, hl1, hl2⟩ <;>
        simp +zetaDelta only [$defn:ident] <;>
        (try rw [ih rh (by change sizeOf _ < sizeOf _; simp <;> omega)]) <;>
        (try rw [ih hb (by change sizeOf _ < sizeOf _; simp <;> omega)])
    case case8 names body exitNames =>
      simp only [$defn:ident]
      rw [ih body (by change sizeOf _ < sizeOf _; simp <;> omega)]
    case case9 => rfl))

theorem foldLoadOffset_labPres :
    ∀ program : WordLangProgHOL (BitVec width),
      extractLabels (foldLoadOffset c program) = extractLabels program := by
  fold_load_conv extractLabels

theorem foldLoadOffset_goodHandlers (n : Nat) :
    ∀ program : WordLangProgHOL (BitVec width),
      goodHandlersHOL n (foldLoadOffset c program) = goodHandlersHOL n program := by
  fold_load_conv goodHandlersHOL

theorem foldLoadOffset_notCreated (P : WordLangProgHOL (BitVec width) → Bool) :
    ∀ program : WordLangProgHOL (BitVec width),
      notCreatedSubprogsHOL P (foldLoadOffset c program) = notCreatedSubprogsHOL P program := by
  fold_load_conv notCreatedSubprogsHOL

/-- Instructions stay valid: the only new instruction is a sub-word load whose offset
passed `addrOffsetOk` or `byteOffsetOk`. -/
theorem foldLoadOffset_everyInstOkLess :
    ∀ program : WordLangProgHOL (BitVec width),
      everyInst (fun i => instOkLessExact c (HolInst.ofWordLangInst i)) program = true →
      everyInst (fun i => instOkLessExact c (HolInst.ofWordLangInst i))
        (foldLoadOffset c program) = true := by
  intro program
  induction program using
      (measure (fun p : WordLangProgHOL (BitVec width) => sizeOf p)).wf.induction with
  | h program ih =>
    intro source
    fun_cases foldLoadOffset c program
    case case1 q a b a' b' hp =>
      obtain ⟨t, e, w, m, rfl, rfl, rfl, rfl, hm⟩ := foldLoadPair_some c _ _ _ _ hp
      simp only [everyInst, Bool.and_eq_true] at source ⊢
      refine ⟨⟨ih q (by change sizeOf _ < sizeOf _; simp <;> omega) source.1.1, trivial⟩, ?_⟩
      rcases hm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;>
        simpa [HolInst.ofWordLangInst, HolAddr.ofWordLangAddr, instOkLessExact,
          asmAddrOffsetOkExact, asmByteOffsetOkExact, addrOffsetOk, byteOffsetOk] using hm
    case case2 q a b hp =>
      simp only [everyInst, Bool.and_eq_true] at source ⊢
      exact ⟨ih (.seq q a) (by change sizeOf _ < sizeOf _; simp <;> omega)
          (by simp only [everyInst, Bool.and_eq_true]; exact source.1),
        ih b (by change sizeOf _ < sizeOf _; simp <;> omega) source.2⟩
    case case3 a b hs a' b' hp =>
      obtain ⟨t, e, w, m, rfl, rfl, rfl, rfl, hm⟩ := foldLoadPair_some c _ _ _ _ hp
      simp only [everyInst, Bool.and_eq_true]
      refine ⟨trivial, ?_⟩
      rcases hm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;>
        simpa [HolInst.ofWordLangInst, HolAddr.ofWordLangAddr, instOkLessExact,
          asmAddrOffsetOkExact, asmByteOffsetOkExact, addrOffsetOk, byteOffsetOk] using hm
    case case4 a b hs hp =>
      simp only [everyInst, Bool.and_eq_true] at source ⊢
      exact ⟨ih a (by change sizeOf _ < sizeOf _; simp <;> omega) source.1,
        ih b (by change sizeOf _ < sizeOf _; simp <;> omega) source.2⟩
    case case5 p1 =>
      simp only [everyInst] at source ⊢
      exact ih p1 (by change sizeOf _ < sizeOf _; simp <;> omega) source
    case case6 c1 c2 =>
      simp only [everyInst, Bool.and_eq_true] at source ⊢
      exact ⟨ih c1 (by change sizeOf _ < sizeOf _; simp <;> omega) source.1,
        ih c2 (by change sizeOf _ < sizeOf _; simp <;> omega) source.2⟩
    case case7 ret dest args handler retsel handlersel =>
      rcases ret with _ | ⟨n, names, rh, l1, l2⟩ <;>
        rcases handler with _ | ⟨hn, hb, hl1, hl2⟩ <;>
        simp +zetaDelta only [everyInst, Bool.and_eq_true, and_true] at source ⊢
      · exact ih rh (by change sizeOf _ < sizeOf _; simp <;> omega) source
      · exact ⟨ih rh (by change sizeOf _ < sizeOf _; simp <;> omega) source.1,
          ih hb (by change sizeOf _ < sizeOf _; simp <;> omega) source.2⟩
    case case8 names body exitNames =>
      simp only [everyInst] at source ⊢
      exact ih body (by change sizeOf _ < sizeOf _; simp <;> omega) source
    case case9 => exact source

end Flapjack.WordConvs
