module

public import Flapjack.Compiler.Backend.WordAlloc.Proofs.SSASemanticRegisterWrites

@[expose] public section

namespace Flapjack.Compiler.Backend.WordAlloc

namespace SemanticInstLoadUWitnesses

/-- Canonical imported native WordSem finite-map roundtrip. -/
theorem holFmapAsFiniteSupportRelationWitness_WordSemStateFiniteExact
    {width : Nat} [NeZero width] {C F : Type} :
    (∀ (state : WordSemStateBroad width C F) (h : state.FiniteSupport),
      (WordSemStateBroad.ofBroad state h).toBroad = state) ∧
    (∀ state : WordSemStateFiniteExact width C F,
      WordSemStateBroad.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  WordSemStateExact.holFmapAsFiniteSupportWitness

end SemanticInstLoadUWitnesses

/-- The `loadU` case: as `load32`, with the bytes of a whole word at any address. -/
theorem ssaCcTransCorrectInstLoadU {width : Nat} [NeZero width] {C F : Type}
    (source target : WordSemStateFiniteExact width C F)
    (ssa : Spt Nat) (next dst base : Nat) (offset : BitVec width)
    (tables : List (Spt Nat × Spt Unit × Spt Unit))
    (h : Flapjack.WordAlloc.wordStateEqRel source target ∧
      ssaLocalsRel next ssa source.locals target.locals ∧ isAllocVar next ∧
      everyVarHOL (fun x => decide (x < next)) (.inst (.mem .loadU dst (.addr base offset))) = true ∧
      ssaMapOK next ssa ∧ ltOK tables) :
    ssaSimulation (.inst (.mem .loadU dst (.addr base offset))) source target ssa next tables := by
  have bound : dst < next := by
    have occurrences := h.2.2.2.1
    simp only [everyVarHOL, everyVarInstHOL, Bool.and_eq_true] at occurrences
    exact of_decide_eq_true occurrences.1
  let permuted := {source with permute := target.permute}
  have frame : Flapjack.WordAlloc.wordStateEqRel permuted target := by
    simpa [permuted, Flapjack.WordAlloc.wordStateEqRel] using h.1
  let expr : WordLangExpHOL (BitVec width) := .op .add [.var base, .const offset]
  refine ⟨target.permute, ?_⟩
  cases found : WordSemStateFiniteExact.wordExp permuted expr with
  | none =>
    have absent : WordSemStateFiniteExact.wordExp {source with permute := target.permute}
        (.op .add [.var base, .const offset]) = none := found
    simp [WordSemStateFiniteExact.evaluate, WordSemStateFiniteExact.inst, absent]
  | some address =>
    cases address with
    | loc label off =>
      have wrong : WordSemStateFiniteExact.wordExp {source with permute := target.permute}
          (.op .add [.var base, .const offset]) = some (.loc label off) := found
      simp [WordSemStateFiniteExact.evaluate, WordSemStateFiniteExact.inst, wrong]
    | word word =>
      have targetExpr := ssaCcTransExpCorrect permuted expr target ssa next (.word word) ⟨found, frame, h.2.1⟩
      have sameLoad : memLoadUExact target.memory target.mdomain word = memLoadUExact permuted.memory permuted.mdomain word := by
        simp_all [Flapjack.WordAlloc.wordStateEqRel]
      cases loaded : memLoadUExact permuted.memory permuted.mdomain word with
      | none =>
        have absent : memLoadUExact source.memory source.mdomain word = none := loaded
        have sourceExpr : WordSemStateFiniteExact.wordExp {source with permute := target.permute}
            (.op .add [.var base, .const offset]) = some (.word word) := found
        simp [WordSemStateFiniteExact.evaluate, WordSemStateFiniteExact.inst, sourceExpr, absent]
      | some value =>
        have locals := ssaLocalsRelSetVar next ssa source.locals target.locals dst (.word value)
          ⟨h.2.1, h.2.2.2.2.1, bound⟩
        simp_all [WordSemStateFiniteExact.evaluate, WordSemStateFiniteExact.inst,
          WordSemStateFiniteExact.setVar, ssaCcTrans, ssaCcTransInst, nextVarRename,
          ssaCcTransExp, Flapjack.WordAlloc.wordStateEqRel, permuted, expr]

end Flapjack.Compiler.Backend.WordAlloc
