module

public import Flapjack.Pancake.WordConvs

@[expose] public section

namespace Flapjack
open Flapjack.Compiler.Encoders.Asm

/-- Entire original full_inst_ok_less program lifting at exact positive-word
and assembler-configuration carriers. Instruction validity uses reviewed exact
HolInst conversion; ShareInst uses precisely the source four/two/remaining memop
partition and exact address extraction. The recursive traversal is the shared
policy-parameterized `fullInstOkLessWith` (Flapjack infrastructure with no HOL
counterpart of its own); the tagged definition supplies the exact instruction
and address policies.
The original backend defines this guard in semantics/wordConvsScript.sml and
uses it in proofs, rather than invoking it from executable compiler passes.
Native WordToStack naming and assembler-convention theorems use this exact
guard, as does the executed WordLangFullInstOkLessParity runner. This caller
disposition does not establish the broader production encoder/carrier bridge. -/
@[hol "cakeml/compiler/backend/semantics/wordConvsScript.sml" "full_inst_ok_less_def"
  (words_as_type_indexed_bitvec)]
def fullInstOkLessExact {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (program : WordLangProgHOL (BitVec width)) : Bool :=
  fullInstOkLessWith (fun i => instOkLessExact config (HolInst.ofWordLangInst i))
    (fun operator offset =>
      if operator == .load || operator == .store ||
          operator == .load32 || operator == .store32 then
        asmAddrOffsetOkExact config offset
      else if operator == .load16 || operator == .store16 then
        asmHwOffsetOkExact config offset
      else asmByteOffsetOkExact config offset) program

/-- Flapjack-only unconditional equation interface for the shared recursive
implementation. HOL supplies these clauses inside the tagged definition, not
as a separately named theorem. No validity predicate is assumed as a premise. -/
theorem fullInstOkLessExactSeq {width : Nat} [NeZero width]
    (config : AsmConfigExact width) (first second : WordLangProgHOL (BitVec width)) :
    fullInstOkLessExact config (.seq first second) =
      (fullInstOkLessExact config first && fullInstOkLessExact config second) := by
  simp only [fullInstOkLessExact, fullInstOkLessWith]

/-! ## `full_imp_inst_ok_less`

HOL `loop_to_wordProofScript.sml:2269`: the program-level validity guard implies
that every instruction reachable through the program's structural positions
passes the instruction guard.  The induction follows the recursion of the
guard itself, which is why `fullInstOkLessWith.induct` is used rather than
`induction prog` (the `Call` return/handler programs live inside `Option`s and
are not direct structural fields of the program). -/

/-- Flapjack infrastructure: the shared traversal's validity implies `every_inst`
    at the same instruction policy, given the one policy fact `OpCurrHeap` needs
    (its synthetic `Arith` instruction is not reached by the traversal). -/
private theorem fullInstOkLessWith_everyInst {width : Nat}
    (instructionOk : WordLangInst (BitVec width) → Bool)
    (addressOk : HolMemop → BitVec width → Bool)
    (hOp : ∀ (bop : BinOp) (r1 r2 : Nat),
      instructionOk (.arith (.binop bop r1 r2 (.reg r2))) = true) :
    ∀ prog : WordLangProgHOL (BitVec width),
      fullInstOkLessWith instructionOk addressOk prog = true →
        everyInst instructionOk prog = true := by
  intro prog
  induction prog using fullInstOkLessWith.induct with
  | case1 value =>
      intro h
      exact h
  | case2 first second ih1 ih2 =>
      intro h
      simp only [fullInstOkLessWith, everyInst, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | case3 liveIn body liveOut ih =>
      intro h
      simp only [fullInstOkLessWith, everyInst] at h ⊢
      exact ih h
  | case4 operator condition right thenBranch elseBranch ih1 ih2 =>
      intro h
      simp only [fullInstOkLessWith, everyInst, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 h.1, ih2 h.2⟩
  | case5 body ih =>
      intro h
      simp only [fullInstOkLessWith, everyInst] at h ⊢
      exact ih h
  | case6 target arguments handler =>
      intro _
      rfl
  | case7 target arguments handler fst fst_1 returnHandler fst_2 snd ih1 ih2 =>
      intro h
      rcases handler with _ | ⟨hfst, handlerProg, hfst2, hsnd⟩
      · simp only [fullInstOkLessWith, everyInst, Bool.and_eq_true] at h ⊢
        exact ⟨ih1 h.1, trivial⟩
      · simp only [fullInstOkLessWith, everyInst, Bool.and_eq_true] at h ⊢
        exact ⟨ih1 h.1, ih2 h.2⟩
  | case8 operator name address base offset heq =>
      intro _
      simp only [everyInst]
  | case9 operator name address heq =>
      intro h
      simp only [fullInstOkLessWith, heq] at h
      exact absurd h (by decide)
  | case10 t h1 h2 h3 h4 h5 h6 h7 =>
      intro _
      cases t with
      | opCurrHeap bop r1 r2 => exact hOp bop r1 r2
      | inst i => exact absurd rfl (h1 i)
      | seq a b => exact absurd rfl (h2 a b)
      | loop a b c => exact absurd rfl (h3 a b c)
      | ite a b c d e => exact absurd rfl (h4 a b c d e)
      | mustTerminate b => exact absurd rfl (h5 b)
      | call r t a h => exact absurd rfl (h6 r t a h)
      | shareInst o n a => exact absurd rfl (h7 o n a)
      | _ => rfl

/-- Original `full_imp_inst_ok_less` (`loop_to_wordProofScript.sml:2269`):
    `!c prog. full_inst_ok_less c prog ==> every_inst (inst_ok_less c) prog`.
    HOL's `inst_ok_less c` applies to a `wordLang$inst`; Lean states
    `instOkLessExact config` over the exact `HolInst` carrier, so `every_inst`'s
    policy is the composition with the reviewed `HolInst.ofWordLangInst`, the
    same composition `fullInstOkLessExact` itself uses. -/
@[hol "cakeml/pancake/proofs/loop_to_wordProofScript.sml" "full_imp_inst_ok_less"
  (words_as_type_indexed_bitvec)]
theorem fullImpInstOkLess {width : Nat} [NeZero width] (config : AsmConfigExact width)
    (prog : WordLangProgHOL (BitVec width)) :
    fullInstOkLessExact config prog = true →
      everyInst (fun i => instOkLessExact config (HolInst.ofWordLangInst i)) prog = true := by
  intro h
  rw [fullInstOkLessExact] at h
  refine fullInstOkLessWith_everyInst _ _ ?_ prog h
  intro bop r1 r2
  simp [HolInst.ofWordLangInst, HolArith.ofWordLangArith, HolRegImm.ofWordRegImm,
    instOkLessExact]

end Flapjack
