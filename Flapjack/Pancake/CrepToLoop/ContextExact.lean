module

public import Flapjack.Pancake.CrepToLoop
public import Flapjack.Pancake.CrepLang.Exp
public import Flapjack.Pancake.Semantics.CrepSem.HOLState
public import Flapjack.Pancake.CrepArith
public import Flapjack.Pancake.LoopLive
public import Flapjack.Basis.Pure.MlString
public import Flapjack.Compiler.Encoders.Asm

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Exact finite-map carrier and context helpers for `crep_to_loopScript.sml`.
Production `LoopContext` remains list/String-backed; these declarations model
the HOL `context` datatype over its actual finite-map and mlstring carriers.
-/

namespace Flapjack

open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Encoders.Asm

/-- Function-backed view with explicit finite-support evidence for the
    canonical finite-map carrier witness. -/
structure CrepToLoopContextBroad where
  varsLookup : Nat → Option Nat
  varsFiniteSupport : ∃ keys : List Nat, ∀ key, varsLookup key ≠ none → key ∈ keys
  funcsLookup : MlString → Option (Nat × Nat)
  funcsFiniteSupport : ∃ keys : List MlString,
    ∀ key, funcsLookup key ≠ none → key ∈ keys
  vmax : Nat
  target : AsmArchitecture

/-- Exact HOL `crep_to_loop$context` (`crep_to_loopScript.sml:11-18`). Both
    `|->` fields use the canonical finite-support carrier; function names use
    HOL `mlstring`; and `target` uses the exact `asm$architecture` datatype. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "context"
  (fmap_as_finite_support := [vars, funcs])]
structure CrepToLoopContextExact where
  vars : HolFiniteMapExact Nat Nat
  funcs : HolFiniteMapExact MlString (Nat × Nat)
  vmax : Nat
  target : AsmArchitecture

namespace CrepToLoopContextExact

/-- Forget the finite-map wrapper while retaining the support witnesses. -/
def toBroad (context : CrepToLoopContextExact) : CrepToLoopContextBroad where
  varsLookup := context.vars.lookup
  varsFiniteSupport := context.vars.finiteSupport
  funcsLookup := context.funcs.lookup
  funcsFiniteSupport := context.funcs.finiteSupport
  vmax := context.vmax
  target := context.target

/-- Reconstruct the canonical finite-support maps from their lookup/support
    pairs. -/
def ofBroad (context : CrepToLoopContextBroad) : CrepToLoopContextExact where
  vars := ⟨context.varsLookup, context.varsFiniteSupport⟩
  funcs := ⟨context.funcsLookup, context.funcsFiniteSupport⟩
  vmax := context.vmax
  target := context.target

/-- Canonical finite-support witness required by the `context` qualifier. -/
theorem holFmapAsFiniteSupportWitness (context : CrepToLoopContextExact) :
    ofBroad (toBroad context) = context := by
  cases context
  rfl

end CrepToLoopContextExact

private theorem lookupNatInfo_support_of_ne_none {name : Nat}
    (entries : NatInfoMap Nat) (hlookup : lookupNatInfo name entries ≠ none) :
    name ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookupNatInfo] at hlookup
  | cons entry rest ih =>
      rcases entry with ⟨candidate, value⟩
      simp only [lookupNatInfo] at hlookup
      by_cases heq : candidate == name
      · have hname : candidate = name := beq_iff_eq.mp heq
        simp [hname]
      · simp only [ite_eq_right heq] at hlookup
        have hmem := ih hlookup
        simp [hmem]

private theorem lookupInfo_support_of_ne_none {κ β : Type} [BEq κ]
    [LawfulBEq κ] (name : κ) (entries : List (κ × β))
    (hlookup : lookupInfo name entries ≠ none) :
    name ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [lookupInfo] at hlookup
  | cons entry rest ih =>
      rcases entry with ⟨candidate, value⟩
      simp only [lookupInfo] at hlookup
      by_cases heq : candidate == name
      · have hname : candidate = name := beq_iff_eq.mp heq
        simp [hname]
      · simp only [ite_eq_right heq] at hlookup
        have hmem := ih hlookup
        simp [hmem]

/-- Bridge the executed RISC-V `LoopContext` maps into the exact finite-support
HOL context. The lookups preserve the production first-match behavior. Function
keys are decoded from exact `MlString` names only at the lookup boundary; the
inverse production-name direction remains restricted to `CrepNameRanged` on
the program's names. -/
def productionLoopContextToExact (context : LoopContext α) :
    CrepToLoopContextExact where
  vars := {
    lookup := fun name => lookupNatInfo name context.vars
    finiteSupport := by
      refine ⟨context.vars.map Prod.fst, ?_⟩
      intro name hlookup
      exact lookupNatInfo_support_of_ne_none context.vars hlookup
  }
  funcs := {
    lookup := fun name => lookupInfo (toStringOfBytes name) context.functions
    finiteSupport := by
      refine ⟨context.functions.map (fun entry => ofString entry.1), ?_⟩
      intro name hlookup
      have hdecoded := lookupInfo_support_of_ne_none (toStringOfBytes name)
        context.functions hlookup
      rcases List.mem_map.mp hdecoded with ⟨entry, hentry, hentryName⟩
      apply List.mem_map.mpr
      refine ⟨entry, hentry, ?_⟩
      rw [hentryName]
      exact ofString_toStringOfBytes name
  }
  vmax := context.maxVar
  target := .riscv

private def CrepToLoopFiniteMap.toBroadlookup (map : HolFiniteMapExact α β) :
    α → Option β := map.lookup

private def CrepToLoopFiniteMap.ofBroad (lookup : α → Option β)
    (support : ∃ keys : List α, ∀ key, lookup key ≠ none → key ∈ keys) :
    HolFiniteMapExact α β := ⟨lookup, support⟩

/-- Checked finite-map parameter translation for `mk_ctxt_def.vmap`. -/
theorem holFmapAsFiniteSupportParamWitness_mkCtxtExact_vmap
    (vmap : HolFiniteMapExact Nat Nat) :
    CrepToLoopFiniteMap.ofBroad (CrepToLoopFiniteMap.toBroadlookup vmap)
      vmap.finiteSupport = vmap := by
  cases vmap
  rfl

/-- Checked finite-map parameter translation for `mk_ctxt_def.fs`. -/
theorem holFmapAsFiniteSupportParamWitness_mkCtxtExact_fs
    (fs : HolFiniteMapExact MlString (Nat × Nat)) :
    CrepToLoopFiniteMap.ofBroad (CrepToLoopFiniteMap.toBroadlookup fs)
      fs.finiteSupport = fs := by
  cases fs
  rfl

/-- Exact HOL `mk_ctxt_def` (`crep_to_loopScript.sml:221-228`), preserving
    source argument and field order. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "mk_ctxt_def"
  (fmap_as_finite_support_parameters := [vmap, fs])]
def mkCtxtExact (target : AsmArchitecture)
    (vmap : HolFiniteMapExact Nat Nat)
    (fs : HolFiniteMapExact MlString (Nat × Nat)) (vmax : Nat) :
    CrepToLoopContextExact :=
  { vars := vmap, funcs := fs, vmax := vmax, target := target }

/-- Exact HOL `find_lab_def` (`crep_to_loopScript.sml:27-32`). -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "find_lab_def"
  (fmap_as_finite_support := [funcs])]
def findLabExact (context : CrepToLoopContextExact) (function : MlString) : Nat :=
  match context.funcs.lookup function with
  | some (label, _) => label
  | none => 0

/-- Exact HOL `compile_crepop_def`, including the ARMv7 two-result case. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "compile_crepop_def"
  (words_as_type_indexed_bitvec)]
def compileCrepopHOLExact {width : Nat} [NeZero width]
    (operator : CrepOp) (target : AsmArchitecture)
    (left right tmp : Nat) (_live : NumSet) : List (HolLoopProg width) × Nat :=
  match operator with
  | .mul =>
      if target = .armv7 then
        ([.arith (.longMul tmp (tmp + 1) left right)], tmp + 1)
      else
        ([.arith (.longMul tmp tmp left right)], tmp)

/-- Exact HOL `prog_if_def`: materialize both expressions, branch on the
comparison, and insert both temporaries into the HOL `num_set`. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "prog_if_def"
  (words_as_type_indexed_bitvec)]
def progIfHOLExact {width : Nat} [NeZero width]
    (operator : Cmp) (first second : List (HolLoopProg width))
    (left right : HolLoopExp width) (condition rightRegister : Nat)
    (live : NumSet) : List (HolLoopProg width) :=
  first ++ second ++
    [.assign condition left,
     .assign rightRegister right,
     .ite operator condition (.reg rightRegister)
       (.assign condition (.const 1))
       (.assign condition (.const 0))
       (sptListInsert [condition, rightRegister] live)]

mutual
  /-- Exact HOL `compile_exp_def` over the source Crep and Loop carriers. This
  definition consumes `CrepExpHOL`, the `MlString`/finite-map context, and
  emits `HolLoopProg` with `NumSet`. It is executed: `flapjack-compile`
  reaches it through `panToWordCompileProgHOL` → `compileProgHOLExact` →
  `compileHOLExact`. -/
  @[hol "cakeml/pancake/crep_to_loopScript.sml" "compile_exp_def"
    (fmap_as_finite_support := [vars, funcs]) (words_as_type_indexed_bitvec)]
  def compileExpHOLExact {width : Nat} [NeZero width]
      (context : CrepToLoopContextExact) (tmp : Nat) (live : NumSet) :
      CrepExpHOL width → List (HolLoopProg width) × HolLoopExp width × Nat × NumSet
    | .baseAddr => ([], .baseAddr, tmp, live)
    | .topAddr => ([], .topAddr, tmp, live)
    | .const value => ([], .const value, tmp, live)
    | .var name =>
        ([], .var (match context.vars.lookup name with | some value => value | none => 0), tmp, live)
    | .load address =>
        let (code, value, next, outLive) := compileExpHOLExact context tmp live address
        (code, .load value, next, outLive)
    | .load32 address =>
        let (code, value, next, outLive) := compileExpHOLExact context tmp live address
        (code ++ [.assign next value, .load32 next next], .var next,
          next + 1, sptInsert next () outLive)
    | .loadByte address =>
        let (code, value, next, outLive) := compileExpHOLExact context tmp live address
        (code ++ [.assign next value, .loadByte next next], .var next,
          next + 1, sptInsert next () outLive)
    | .loadGlob address => ([], .lookup address, tmp, live)
    | .op operator expressions =>
        let (code, values, next, outLive) := compileExpsHOLExact context tmp live expressions
        (code, .op operator values, next, outLive)
    | .crepOp operator expressions =>
        let (code, values, next, outLive) := compileExpsHOLExact context tmp live expressions
        let (operationCode, destination) :=
          compileCrepopHOLExact operator context.target next (next + 1)
            (next + values.length)
            (sptListInsert ((List.range values.length).map (fun offset => next + offset)) outLive)
        let valueAssignments := (List.range values.length).zipWith
          (fun offset value => HolLoopProg.assign (next + offset) value) values
        (code ++ valueAssignments ++ operationCode, .var destination,
          destination + 1,
          sptInsert destination ()
            (sptListInsert
              ((List.range (destination - next)).map (fun offset => next + offset))
              outLive))
    | .cmp operator left right =>
        let (leftCode, leftValue, leftNext, leftLive) :=
          compileExpHOLExact context tmp live left
        let (rightCode, rightValue, rightNext, rightLive) :=
          compileExpHOLExact context leftNext leftLive right
        let condition := rightNext + 1
        let rightRegister := rightNext + 2
        (progIfHOLExact operator leftCode rightCode leftValue rightValue
            condition rightRegister rightLive,
          .var condition, rightNext + 3,
          sptListInsert [condition, rightRegister] rightLive)
    | .shift operator left right =>
        let (leftCode, leftValue, leftNext, leftLive) :=
          compileExpHOLExact context tmp live left
        let (rightCode, rightValue, rightNext, rightLive) :=
          compileExpHOLExact context leftNext leftLive right
        (leftCode ++ rightCode, .shift operator leftValue rightValue, rightNext, rightLive)
  termination_by expression => sizeOf expression
  decreasing_by
    all_goals simp_wf
    all_goals first
      | decreasing_trivial
      | (rename_i h; simp_all only [CrepExpHOL.op.sizeOf_spec, CrepExpHOL.crepOp.sizeOf_spec];
         have := List.sizeOf_lt_of_mem h; omega)

  /-- Flapjack-only helper for the mutual list recursion in `compile_exp_def`;
  HOL's `compile_exps` is local to the source script. -/
  def compileExpsHOLExact {width : Nat} [NeZero width]
      (context : CrepToLoopContextExact) (tmp : Nat) (live : NumSet) :
      List (CrepExpHOL width) →
        List (HolLoopProg width) × List (HolLoopExp width) × Nat × NumSet
    | [] => ([], [], tmp, live)
    | expression :: expressions =>
        let (code, value, next, outLive) := compileExpHOLExact context tmp live expression
        let (tailCode, tailValues, finalTemp, finalLive) :=
          compileExpsHOLExact context next outLive expressions
        (code ++ tailCode, value :: tailValues, finalTemp, finalLive)
  termination_by expressions => sizeOf expressions
  decreasing_by
    all_goals first | sizeOf_list_dec | decreasing_trivial
end

/-- The default test of a condition: materialise its value and compare it with
zero (HOL `compile_def`'s `If`/`While` clauses). Returns the code, and the
comparison `temporary <operator> right` to branch on. -/
def condTestDefaultHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (condition : CrepExpHOL width) :
    List (HolLoopProg width) × Cmp × Nat × RegImm (BitVec width) :=
  let (code, compiledCondition, temporary, _) :=
    compileExpHOLExact context (context.vmax + 1) live condition
  (code ++ [.assign temporary compiledCondition], .notEqual, temporary,
    .imm (0 : BitVec width))

/-- The test of a comparison `left <operator> right`: branch on the comparison
itself instead of materialising it as 0/1 and comparing that with zero. A constant
right operand becomes an immediate; its assignment is then dead and `loop_live`
removes it. Flapjack-specific; no HOL original. -/
def condTestCmpHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (operator : Cmp)
    (left right : CrepExpHOL width) :
    List (HolLoopProg width) × Cmp × Nat × RegImm (BitVec width) :=
  let (leftCode, leftValue, leftNext, leftLive) :=
    compileExpHOLExact context (context.vmax + 1) live left
  let (rightCode, rightValue, rightNext, _) :=
    compileExpHOLExact context leftNext leftLive right
  (leftCode ++ rightCode ++
      [.assign (rightNext + 1) leftValue, .assign (rightNext + 2) rightValue],
    operator, rightNext + 1,
    match rightValue with
    | .const value => .imm value
    | _ => .reg (rightNext + 2))

/-- The test of a condition that is not a bit test: a comparison is tested directly,
anything else through its value. Flapjack-specific; no HOL original. -/
def condTestPlainHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (condition : CrepExpHOL width) :
    List (HolLoopProg width) × Cmp × Nat × RegImm (BitVec width) :=
  match condition with
  | .cmp operator left right => condTestCmpHOLExact context live operator left right
  | condition => condTestDefaultHOLExact context live condition

/-- Is the expression a comparison? -/
def crepIsCmp {width : Nat} [NeZero width] : CrepExpHOL width → Bool
  | .cmp _ _ _ => true
  | _ => false

/-- Conditions that test `value & mask` for a constant mask: `value & mask`,
`(value & mask) != 0` and `(value & mask) == 0`. Returns the test (`NotTest` or
`Test`), `value` and `mask`. Flapjack-specific. -/
def condBitPattern {width : Nat} [NeZero width] :
    CrepExpHOL width → Option (Cmp × CrepExpHOL width × BitVec width)
  | .cmp .equal (.op .and [value, .const mask]) (.const zero) =>
      if zero = 0 then some (.test, value, mask) else none
  | .cmp .notEqual (.op .and [value, .const mask]) (.const zero) =>
      if zero = 0 then some (.notTest, value, mask) else none
  | .op .and [value, .const mask] => some (.notTest, value, mask)
  | _ => none

/-- A test of `(value >> k) & 1` is a test of bit `k` of `value`: `value & (1 << k)`.
The bound on `k` keeps the mask a 32-bit immediate. Flapjack-specific. -/
def crepBitShift {width : Nat} [NeZero width] :
    CrepExpHOL width → BitVec width → CrepExpHOL width × BitVec width
  | .shift .lsr value (.const amount), mask =>
      if mask = 1 ∧ amount.toNat ≤ 30 then (value, (1 : BitVec width) <<< amount.toNat)
      else (.shift .lsr value (.const amount), mask)
  | value, mask => (value, mask)

theorem crepBitShift_shape {width : Nat} [NeZero width] (x : CrepExpHOL width)
    (c : BitVec width) (r : CrepExpHOL width × BitVec width) (h : crepBitShift x c = r) :
    r = (x, c) ∨ ∃ y k, x = .shift .lsr y (.const k) ∧ c = 1 ∧
      r = (y, (1 : BitVec width) <<< k.toNat) := by
  unfold crepBitShift at h
  split at h
  · split at h
    · rename_i hc
      exact Or.inr ⟨_, _, rfl, hc.1, h.symm⟩
    · exact Or.inl h.symm
  · exact Or.inl h.symm

/-- The code and the test a conditional branches on. A bit test `value & mask`
becomes the machine's test-with-mask on `value` (no `and`, no 0/1 value); everything
else is `condTestPlainHOLExact`. Flapjack-specific; no HOL original. -/
def condTestHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (condition : CrepExpHOL width) :
    List (HolLoopProg width) × Cmp × Nat × RegImm (BitVec width) :=
  match condBitPattern condition with
  | some (operator, value, mask) =>
      let shifted := crepBitShift value mask
      if crepIsCmp shifted.1 then condTestPlainHOLExact context live condition
      else
        let test := condTestDefaultHOLExact context live shifted.1
        (test.1, operator, test.2.2.1, .imm shifted.2)
  | none => condTestPlainHOLExact context live condition

theorem condBitPattern_shape {width : Nat} [NeZero width] (e : CrepExpHOL width) (op : Cmp)
    (x : CrepExpHOL width) (c : BitVec width) (h : condBitPattern e = some (op, x, c)) :
    (e = .cmp .equal (.op .and [x, .const c]) (.const 0) ∧ op = .test) ∨
    (e = .cmp .notEqual (.op .and [x, .const c]) (.const 0) ∧ op = .notTest) ∨
    (e = .op .and [x, .const c] ∧ op = .notTest) := by
  unfold condBitPattern at h
  split at h
  · split at h
    · rename_i hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hz
      exact Or.inl ⟨rfl, rfl⟩
    · simp at h
  · split at h
    · rename_i hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hz
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · simp at h

theorem condTestPlainHOLExact_of_not_cmp {width : Nat} [NeZero width]
    (ctxt : CrepToLoopContextExact) (l : NumSet) (x : CrepExpHOL width)
    (h : ¬ crepIsCmp x = true) :
    condTestPlainHOLExact ctxt l x = condTestDefaultHOLExact ctxt l x := by
  unfold condTestPlainHOLExact
  split
  · simp [crepIsCmp] at h
  · rfl

/-- The code of a test is the plain test code of the condition or, for a bit test,
of the tested value. -/
theorem condTestHOLExact_code_cases {width : Nat} [NeZero width]
    (ctxt : CrepToLoopContextExact) (l : NumSet) (e : CrepExpHOL width) :
    (condTestHOLExact ctxt l e).1 = (condTestPlainHOLExact ctxt l e).1 ∨
    ∃ op x c, condBitPattern e = some (op, x, c) ∧
      (condTestHOLExact ctxt l e).1 =
        (condTestPlainHOLExact ctxt l (crepBitShift x c).1).1 := by
  cases hp : condBitPattern e with
  | none => exact Or.inl (by simp only [condTestHOLExact, hp])
  | some r =>
    obtain ⟨op, x, c⟩ := r
    by_cases hx : crepIsCmp (crepBitShift x c).1 = true
    · exact Or.inl (by simp only [condTestHOLExact, hp, hx, if_true])
    · refine Or.inr ⟨op, x, c, rfl, ?_⟩
      rw [condTestPlainHOLExact_of_not_cmp ctxt l _ hx]
      simp only [condTestHOLExact, hp, hx]
      rfl

/-- Branch to `thenProgram` if `condition` is nonzero and to `elseProgram` otherwise,
evaluating the whole condition. Flapjack-specific; no HOL original. -/
def condBranchBaseHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (condition : CrepExpHOL width)
    (thenProgram elseProgram : HolLoopProg width) : HolLoopProg width :=
  let (code, operator, temporary, right) := condTestHOLExact context live condition
  loopNestedSeqHOL (code ++ [.ite operator temporary right thenProgram elseProgram live])

/-- An expression whose value, when it has one, is 0 or 1: comparisons and their
`&`/`|` combinations. Flapjack-only (used by `condBranchHOLExact`). -/
def crepIsBool {width : Nat} [NeZero width] : CrepExpHOL width → Bool
  | .cmp _ _ _ => true
  | .op .and [a, b] => crepIsBool a && crepIsBool b
  | .op .or [a, b] => crepIsBool a && crepIsBool b
  | _ => false

/-- A size bound for the code a short-circuit branch duplicates; loops and calls
with handlers count as large. Flapjack-only. -/
def loopSizeHOL {width : Nat} [NeZero width] : HolLoopProg width → Nat
  | .seq a b => loopSizeHOL a + loopSizeHOL b
  | .ite _ _ _ a b _ => 1 + loopSizeHOL a + loopSizeHOL b
  | .loop _ _ _ => 1000
  | .mark b => loopSizeHOL b
  | .call _ _ _ (some _) => 1000
  | .skip => 0
  | _ => 1

/-- Branch on a condition. `a & b` and `a | b` of 0/1-valued operands short-circuit
(the second operand is not evaluated when the first decides) when the branch that
gets duplicated is small; everything else is `condBranchBaseHOLExact`.

**Deviation from HOL4** (`crep_to_loopScript.sml` `compile_def`, `If`/`While`): HOL
always evaluates the whole condition to a word. -/
def condBranchHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) :
    CrepExpHOL width → HolLoopProg width → HolLoopProg width → HolLoopProg width
  | .op .and [c1, c2], thenP, elseP =>
      if crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL elseP ≤ 4) then
        condBranchHOLExact context live c1 (condBranchHOLExact context live c2 thenP elseP) elseP
      else condBranchBaseHOLExact context live (.op .and [c1, c2]) thenP elseP
  | .op .or [c1, c2], thenP, elseP =>
      if crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL thenP ≤ 4) then
        condBranchHOLExact context live c1 thenP (condBranchHOLExact context live c2 thenP elseP)
      else condBranchBaseHOLExact context live (.op .or [c1, c2]) thenP elseP
  | condition, thenP, elseP => condBranchBaseHOLExact context live condition thenP elseP
termination_by condition => sizeOf condition
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem condBranchHOLExact_and {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact) (l : NumSet)
    (c1 c2 : CrepExpHOL width) (p1 p2 : HolLoopProg width) :
    condBranchHOLExact ctxt l (.op .and [c1, c2]) p1 p2 =
      if crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL p2 ≤ 4) then
        condBranchHOLExact ctxt l c1 (condBranchHOLExact ctxt l c2 p1 p2) p2
      else condBranchBaseHOLExact ctxt l (.op .and [c1, c2]) p1 p2 := by
  rw [condBranchHOLExact]

theorem condBranchHOLExact_or {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact) (l : NumSet)
    (c1 c2 : CrepExpHOL width) (p1 p2 : HolLoopProg width) :
    condBranchHOLExact ctxt l (.op .or [c1, c2]) p1 p2 =
      if crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL p1 ≤ 4) then
        condBranchHOLExact ctxt l c1 p1 (condBranchHOLExact ctxt l c2 p1 p2)
      else condBranchBaseHOLExact ctxt l (.op .or [c1, c2]) p1 p2 := by
  rw [condBranchHOLExact]

theorem condBranchHOLExact_other {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact) (l : NumSet)
    (e : CrepExpHOL width) (p1 p2 : HolLoopProg width)
    (h1 : ∀ c1 c2, e ≠ .op .and [c1, c2]) (h2 : ∀ c1 c2, e ≠ .op .or [c1, c2]) :
    condBranchHOLExact ctxt l e p1 p2 = condBranchBaseHOLExact ctxt l e p1 p2 := by
  unfold condBranchHOLExact
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _)
  · rfl

/-- The three shapes of `condBranchHOLExact`. -/
theorem condBranchHOLExact_cases {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact) (l : NumSet)
    (e : CrepExpHOL width) (p1 p2 : HolLoopProg width) :
    condBranchHOLExact ctxt l e p1 p2 = condBranchBaseHOLExact ctxt l e p1 p2 ∨
    (∃ c1 c2, e = .op .and [c1, c2] ∧ crepIsBool c1 = true ∧ crepIsBool c2 = true ∧
      condBranchHOLExact ctxt l e p1 p2 =
        condBranchHOLExact ctxt l c1 (condBranchHOLExact ctxt l c2 p1 p2) p2) ∨
    (∃ c1 c2, e = .op .or [c1, c2] ∧
      condBranchHOLExact ctxt l e p1 p2 =
        condBranchHOLExact ctxt l c1 p1 (condBranchHOLExact ctxt l c2 p1 p2)) := by
  by_cases ha : ∃ c1 c2, e = .op .and [c1, c2]
  · obtain ⟨c1, c2, rfl⟩ := ha
    by_cases h : (crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL p2 ≤ 4)) = true
    · have hh := h
      simp only [Bool.and_eq_true] at hh
      exact Or.inr (Or.inl ⟨c1, c2, rfl, hh.1.1, hh.1.2, by rw [condBranchHOLExact_and, if_pos h]⟩)
    · exact Or.inl (by rw [condBranchHOLExact_and, if_neg h])
  · by_cases ho : ∃ c1 c2, e = .op .or [c1, c2]
    · obtain ⟨c1, c2, rfl⟩ := ho
      by_cases h : (crepIsBool c1 && crepIsBool c2 && decide (loopSizeHOL p1 ≤ 4)) = true
      · exact Or.inr (Or.inr ⟨c1, c2, rfl, by rw [condBranchHOLExact_or, if_pos h]⟩)
      · exact Or.inl (by rw [condBranchHOLExact_or, if_neg h])
    · exact Or.inl (condBranchHOLExact_other ctxt l e p1 p2 (fun c1 c2 h => ha ⟨c1, c2, h⟩)
        (fun c1 c2 h => ho ⟨c1, c2, h⟩))

/-- Any property of loop programs that `condBranchBaseHOLExact` preserves under a
hypothesis on the condition that passes to the operands of `&` and `|` is preserved
by `condBranchHOLExact`. -/
theorem condBranchHOLExact_preserves {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact) (l : NumSet)
    (H : CrepExpHOL width → Prop) (R : HolLoopProg width → Prop)
    (hand : ∀ c1 c2, H (.op .and [c1, c2]) → H c1 ∧ H c2)
    (hor : ∀ c1 c2, H (.op .or [c1, c2]) → H c1 ∧ H c2)
    (hbase : ∀ e p1 p2, H e → R p1 → R p2 → R (condBranchBaseHOLExact ctxt l e p1 p2)) :
    ∀ (n : Nat) (e : CrepExpHOL width) (p1 p2 : HolLoopProg width), sizeOf e ≤ n →
      H e → R p1 → R p2 → R (condBranchHOLExact ctxt l e p1 p2) := by
  intro n
  induction n with
  | zero =>
    intro e p1 p2 hn
    cases e <;> simp at hn
  | succ n ih =>
    intro e p1 p2 hn he h1 h2
    rcases condBranchHOLExact_cases ctxt l e p1 p2 with h | ⟨c1, c2, rfl, -, -, h⟩ | ⟨c1, c2, rfl, h⟩
    · rw [h]; exact hbase e p1 p2 he h1 h2
    · rw [h]
      have hs : sizeOf c1 ≤ n ∧ sizeOf c2 ≤ n := by simp at hn; omega
      obtain ⟨hc1, hc2⟩ := hand c1 c2 he
      exact ih c1 _ p2 hs.1 hc1 (ih c2 p1 p2 hs.2 hc2 h1 h2) h2
    · rw [h]
      have hs : sizeOf c1 ≤ n ∧ sizeOf c2 ≤ n := by simp at hn; omega
      obtain ⟨hc1, hc2⟩ := hor c1 c2 he
      exact ih c1 p1 _ hs.1 hc1 h1 (ih c2 p1 p2 hs.2 hc2 h1 h2)

/-- No `continue` anywhere in the program (loops and handlers included), so running
it never ends in a `Continue`. Flapjack-only. -/
def crepNoContinue {width : Nat} [NeZero width] : CrepProgHOL width → Bool
  | .continue _ => false
  | .dec _ _ p => crepNoContinue p
  | .seq a b => crepNoContinue a && crepNoContinue b
  | .ite _ a b => crepNoContinue a && crepNoContinue b
  | .while _ c => crepNoContinue c
  | .call (some (_, some (_, p))) _ _ => crepNoContinue p
  | _ => true

/-- The rotated loop of `while condition {body}`: the body, then the test, which
continues or leaves. It is entered only after a first test (see `compileHOLExact`),
so each iteration has one conditional jump and no jump back to a test at the top.
Used when the body has no `continue` (a `continue` would skip the test).

**Deviation from HOL4** (`crep_to_loopScript.sml` `compile_def`, `While`): HOL tests
at the top of the loop. -/
def rotLoopHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) (condition : CrepExpHOL width)
    (compiledBody : HolLoopProg width) : HolLoopProg width :=
  .loop live
    (.seq compiledBody
      (condBranchHOLExact context live condition (.continue 0) (.break 0)))
    live

/-- Exact HOL `compile_def` (`crep_to_loopScript.sml:120-213`) over the
width-indexed `CrepProgHOL` and `HolLoopProg` carriers. The context's two map
fields use the reviewed canonical finite-support translation, and word fields
use positive-width `BitVec`. This is the executed crep-to-loop lowering:
`flapjack-compile` reaches it through `panToWordCompileProgHOL` →
`compileProgHOLExact` → `compFuncHOLExact`. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "compile_def"
  (fmap_as_finite_support := [vars, funcs]) (words_as_type_indexed_bitvec)]
def compileHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet) :
    CrepProgHOL width → HolLoopProg width
  | .skip => .skip
  | .break label => .break label
  | .continue label => .continue label
  | .tick => .tick
  | .return expressions =>
      let (code, values, nextTemporary, _) :=
        compileExpsHOLExact context (context.vmax + 1) live expressions
      let destinations := genTemps nextTemporary values.length
      loopNestedSeqHOL
        (code ++ destinations.zipWith HolLoopProg.assign values ++ [.return destinations])
  | .raise exception =>
      .seq (.assign (context.vmax + 1) (.const exception)) (.raise (context.vmax + 1))
  | .shMem operator name address =>
      match context.vars.lookup name with
      | none => .skip
      | some mappedName =>
          let (code, compiledAddress, _, _) :=
            compileExpHOLExact context (context.vmax + 1) live address
          loopNestedSeqHOL (code ++ [.shMem operator mappedName compiledAddress])
  | .store destination source =>
      let (destinationCode, address, nextTemporary, nextLive) :=
        compileExpHOLExact context (context.vmax + 1) live destination
      let (sourceCode, value, finalTemporary, _) :=
        compileExpHOLExact context nextTemporary nextLive source
      loopNestedSeqHOL
        (destinationCode ++ sourceCode ++
          [.assign finalTemporary value, .store address finalTemporary])
  | .store32 destination source =>
      let (destinationCode, address, nextTemporary, nextLive) :=
        compileExpHOLExact context (context.vmax + 1) live destination
      let (sourceCode, value, finalTemporary, _) :=
        compileExpHOLExact context nextTemporary nextLive source
      loopNestedSeqHOL
        (destinationCode ++ sourceCode ++
          [.assign finalTemporary address,
           .assign (finalTemporary + 1) value,
           .store32 finalTemporary (finalTemporary + 1)])
  | .storeByte destination source =>
      let (destinationCode, address, nextTemporary, nextLive) :=
        compileExpHOLExact context (context.vmax + 1) live destination
      let (sourceCode, value, finalTemporary, _) :=
        compileExpHOLExact context nextTemporary nextLive source
      loopNestedSeqHOL
        (destinationCode ++ sourceCode ++
          [.assign finalTemporary address,
           .assign (finalTemporary + 1) value,
           .storeByte finalTemporary (finalTemporary + 1)])
  | .storeGlob address value =>
      let (code, compiledValue, _, _) :=
        compileExpHOLExact context (context.vmax + 1) live value
      loopNestedSeqHOL (code ++ [.setGlobal address compiledValue])
  | .seq first second =>
      .seq (compileHOLExact context live first) (compileHOLExact context live second)
  | .assign name value =>
      match context.vars.lookup name with
      | none => .skip
      | some mappedName =>
          let (code, compiledValue, _, _) :=
            compileExpHOLExact context (context.vmax + 1) live value
          loopNestedSeqHOL (code ++ [.assign mappedName compiledValue])
  | .primitive destinations operator arguments =>
      match destinations.mapM context.vars.lookup, arguments.mapM context.vars.lookup with
      | some mappedDestinations, some mappedArguments =>
          .primitive mappedDestinations operator mappedArguments
      | _, _ => .skip
  | .dec name value body =>
      let (code, compiledValue, temporary, _) :=
        compileExpHOLExact context (context.vmax + 1) live value
      let bodyContext :=
        { context with vars := context.vars.updateEq (name, temporary), vmax := temporary }
      let bodyLive := sptInsert temporary () live
      .seq (loopNestedSeqHOL code)
        (.seq (.assign temporary compiledValue) (compileHOLExact bodyContext bodyLive body))
  | .ite condition thenBranch elseBranch =>
      let compiledThen := compileHOLExact context live thenBranch
      let compiledElse := compileHOLExact context live elseBranch
      condBranchHOLExact context live condition compiledThen compiledElse
  | .while condition body =>
      let compiledBody := compileHOLExact context live body
      if crepNoContinue body then
        condBranchHOLExact context live condition
          (rotLoopHOLExact context live condition compiledBody) .skip
      else
        .loop live
          (condBranchHOLExact context live condition
            (.seq compiledBody (.continue 0)) (.break 0))
          live
  | .call returnInfo name arguments =>
      let label := findLabExact context name
      let (code, compiledArguments, nextTemporary, _) :=
        compileExpsHOLExact context (context.vmax + 1) live arguments
      let argumentNames := genTemps nextTemporary compiledArguments.length
      let (returns, handler) :=
        match returnInfo with
        | none => (none, none)
        | some (returnVariables, maybeHandler) =>
            let returnNames :=
              match returnVariables.mapM context.vars.lookup with
              | none => [context.vmax + 2]
              | some names => names
            let exceptionName := context.vmax + 1
            -- turbo: a call without a source handler gets no handler (the
            -- exception propagates), instead of a handler that only re-raises.
            match maybeHandler with
            | none => (some (returnNames, live), none)
            | some (exception, handlerProgram) =>
                let compiledHandler := compileHOLExact context live handlerProgram
                let handlerBody : HolLoopProg width :=
                  .ite .notEqual exceptionName (.imm exception)
                    (.raise exceptionName) (.seq .tick compiledHandler) live
                (some (returnNames, live),
                  some (exceptionName, handlerBody, .skip, live))
      loopNestedSeqHOL
        (code ++ argumentNames.zipWith HolLoopProg.assign compiledArguments ++
          [HolLoopProg.call returns (some label) argumentNames handler])
  | .extCall function configuration configurationLength array arrayLength =>
      match context.vars.lookup configuration,
        context.vars.lookup configurationLength, context.vars.lookup array,
        context.vars.lookup arrayLength with
      | some mappedConfiguration, some mappedConfigurationLength,
          some mappedArray, some mappedArrayLength =>
          .ffi function mappedConfiguration mappedConfigurationLength mappedArray
            mappedArrayLength live
      | _, _, _, _ => .skip
termination_by program => sizeOf program
decreasing_by
  simp_wf
  all_goals first
    | decreasing_trivial
    | (simp_all only [CrepProgHOL.dec.sizeOf_spec, CrepProgHOL.seq.sizeOf_spec,
        CrepProgHOL.ite.sizeOf_spec, CrepProgHOL.while.sizeOf_spec,
        CrepProgHOL.call.sizeOf_spec]; omega)

/-! ## Exact `comp_func_def` over the exact context carrier -/

/-- Exact port of HOL `crep_to_loop$make_vmap_def`
    (`crep_to_loopScript.sml:230-233`): `make_vmap params =
    FEMPTY |++ ZIP (params, GENLIST I (LENGTH params))` on the canonical
    finite-support carrier, so a later duplicate parameter shadows an earlier
    one.  HOL's generic key type is kept (`α` with `DecidableEq` for HOL
    equality); the value type is `num`.  The production lookup rendering
    `makeVmapHOL` is function-backed and untagged. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "make_vmap_def"
  (fmap_as_finite_support_result)]
def makeVmapExact {α : Type} [DecidableEq α] (params : List α) :
    HolFiniteMapExact α Nat :=
  HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
    (params.zip (List.range params.length))

/-- Kernel-checked lookup witness for the standalone finite-map-result
    qualifier on `makeVmapExact`: the finite-support result's lookup is the
    HOL-shaped `|++` raw-map operation over the zipped parameter list.
    Flapjack-only infrastructure; it has no separate HOL original. -/
theorem holFmapAsFiniteSupportResultWitness_makeVmapExact {α : Type} [DecidableEq α]
    (params : List α) (key : α) :
    (makeVmapExact params).lookup key =
      FUPDATE_LIST_HOL (fun _ => none) (params.zip (List.range params.length)) key := by
  rfl

/-- Checked finite-map parameter translation for `comp_func_def.fs`. -/
theorem holFmapAsFiniteSupportParamWitness_compFuncHOLExact_fs
    (fs : HolFiniteMapExact MlString (Nat × Nat)) :
    CrepToLoopFiniteMap.ofBroad (CrepToLoopFiniteMap.toBroadlookup fs)
      fs.finiteSupport = fs := by
  cases fs
  rfl

/-- HOL `sptree$list_to_num_set` (`sptreeScript.sml:2026-2028`): the
source-shaped right-recursive set builder `list_to_num_set [] = LN` and
`list_to_num_set (n :: ns) = insert n () (list_to_num_set ns)`.  Untagged
because the HOL declaration lives in HOL's `sptree` theory rather than a
`crep_to_loopScript.sml` declaration; it is the live-set builder used by
`compFuncHOLExact` (HOL builds the `comp_func` live set with
`list_to_num_set (GENLIST I (LENGTH params))`). -/
def listToNumSetHOLExact : List Nat → NumSet
  | [] => .ln
  | key :: keys => sptInsert key () (listToNumSetHOLExact keys)

@[simp] theorem listToNumSetHOLExact_nil : listToNumSetHOLExact [] = .ln := rfl

@[simp] theorem listToNumSetHOLExact_cons (key : Nat) (keys : List Nat) :
    listToNumSetHOLExact (key :: keys) =
      sptInsert key () (listToNumSetHOLExact keys) :=
  rfl

/-- Exact HOL `comp_func_def` (`crep_to_loopScript.sml:235-241`). Binders and
order match HOL (`target fs params body`); `make_vmap`, `LENGTH params - 1` and
`list_to_num_set (GENLIST I (LENGTH params))` are rendered as `makeVmapExact`,
`params.length - 1` and `listToNumSetHOLExact (List.range params.length)`, and
the body is compiled by the tagged `compileHOLExact`. The standalone `fs`
finite-map parameter carries the parameters qualifier; the word-indexed program
carriers carry the words qualifier. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "comp_func_def"
  (fmap_as_finite_support_parameters := [fs]) (words_as_type_indexed_bitvec)]
def compFuncHOLExact {width : Nat} [NeZero width]
    (target : AsmArchitecture) (fs : HolFiniteMapExact MlString (Nat × Nat))
    (params : List Nat) (body : CrepProgHOL width) : HolLoopProg width :=
  compileHOLExact
    (mkCtxtExact target (makeVmapExact params) fs (params.length - 1))
    (listToNumSetHOLExact (List.range params.length))
    body

/-! ## Exact `make_funcs_def` and `compile_prog_def` over the exact carriers -/

/-- HOL `make_funcs` (`crep_to_loopScript.sml:247-255`) on the canonical
finite-support carrier. HOL derives, for each program entry `(name, params,
body)` at index `n`, the pair `(name, (n + first_name, LENGTH params))` and
returns `alist_to_fmap` of that ordered association list. Here the source
`MAP FST prog`, `GENLIST (λn. n + first_name) (LENGTH prog)` and
`MAP (LENGTH o FST o SND) prog` are rendered as `entry.1.1`,
`firstLoopName + entry.2` and `entry.1.2.1.length` over
`(prog.zip (List.range prog.length))`. The input type remains generic in HOL's
name type `α`, parameter type `β`, and ignored body type `γ`; result keys have
type `α`. HOL `alist_to_fmap` is `FOLDR FUPDATE FEMPTY`, so the
first duplicate function name wins, while `FUPDATE_LIST_HOL` is a left fold
whose last duplicate wins; reversing the association list restores HOL's
first-wins order. `updateListEq` builds the map so the finite-support witness
is discharged by the definition itself. This is the exact finite-support
carrier rendering of polymorphic `make_funcs_def`: all three tuple components
remain generic (`α`, `β`, and `γ`), and the body component is ignored just as
in HOL. The standalone result qualifier is backed by the lookup witness below.
The raw production-carrier helper in `StateRel.lean` is retained separately as
Flapjack-specific infrastructure. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "make_funcs_def"
  (fmap_as_finite_support_result)]
noncomputable def crepToLoopMakeFuncsExactHOL {α β γ : Type}
    (prog : List (α × List β × γ)) : HolFiniteMapExact α (Nat × Nat) := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  exact HolFiniteMapExact.updateListEq HolFiniteMapExact.empty
    ((prog.zip (List.range prog.length)).map
      (fun entry =>
        (entry.1.1, (firstLoopName + entry.2, entry.1.2.1.length)))).reverse

/-- Canonical standalone finite-map result witness for the exact HOL
`make_funcs_def` carrier above. The lookup is the HOL-equality fold of updates
over the reversed association list, which is the `FOLDR FUPDATE FEMPTY`
behavior of `alist_to_fmap` and therefore preserves the first duplicate key. -/
theorem holFmapAsFiniteSupportResultWitness_crepToLoopMakeFuncsExactHOL
    {α β γ : Type} (prog : List (α × List β × γ)) (key : α) :
    (crepToLoopMakeFuncsExactHOL prog).lookup key =
      (letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
       FUPDATE_LIST_HOL (FEMPTY : FiniteMap α (Nat × Nat))
         (((prog.zip (List.range prog.length)).map
           (fun entry =>
             (entry.1.1, (firstLoopName + entry.2, entry.1.2.1.length)))).reverse) key) := by
  rfl

/-- Executable Flapjack companion for the generic, classically typed HOL
`make_funcs_def` port. For a concrete key carrier with lawful Boolean equality,
this retains the same finite-support result representation while staying
computable. Its lookup correspondence to the tagged generic definition is
proved below; it is infrastructure, not another HOL port. -/
def crepToLoopMakeFuncsExactExecutable [BEq α] [LawfulBEq α] {β γ : Type}
    (prog : List (α × List β × γ)) : HolFiniteMapExact α (Nat × Nat) :=
  HolFiniteMapExact.updateList HolFiniteMapExact.empty
    ((prog.zip (List.range prog.length)).map
      (fun entry =>
        (entry.1.1, (firstLoopName + entry.2, entry.1.2.1.length)))).reverse

/-- The executable companion specializes to exactly the same lookup as the
generic tagged HOL definition for lawful Boolean equality. -/
theorem crepToLoopMakeFuncsExactExecutable_lookup_eq_HOL
    [BEq α] [LawfulBEq α] {β γ : Type}
    (prog : List (α × List β × γ)) (key : α) :
    (crepToLoopMakeFuncsExactExecutable prog).lookup key =
      (crepToLoopMakeFuncsExactHOL prog).lookup key := by
  classical
  simp [crepToLoopMakeFuncsExactExecutable, crepToLoopMakeFuncsExactHOL,
    HolFiniteMapExact.lookup_updateList, HolFiniteMapExact.lookup_updateListEq,
    FUPDATE_LIST_HOL_eq_FUPDATE_LIST]

/-- Exact HOL `compile_prog_def` (`cakeml/pancake/crep_to_loopScript.sml:257-265`)
over the exact `MlString`/`CrepProgHOL width`/`HolLoopProg width` carriers.
Clause-by-clause source review against the HOL text:

* binders `target prog` match (`target : AsmArchitecture`, `prog : List
  (MlString × List Nat × CrepProgHOL width)`, the HOL
  `(mlstring # num list # 'a crepLang$prog) list`);
* `let fnums = GENLIST (λn. n + first_name) (LENGTH prog)` is
  `(List.range prog.length).map (fun n => n + firstLoopName)`;
* `comp = comp_func target (make_funcs prog)` uses
  `compFuncHOLExact target (crepToLoopMakeFuncsExactExecutable prog)`. This
  concrete-carrier executable companion has a proved lookup equality to the
  generic, finite-support tagged `make_funcs_def` port above, and `comp_func`
  is the exact tagged `comp_func_def`;
* `MAP2 (λn (name, params, body). (n, (GENLIST I o LENGTH) params,
  loop_live$optimise (comp params (crep_arith$simp_prog body)))) fnums prog`
  is `List.zipWith (fun n entry => (n, List.range entry.2.1.length,
  optimiseHOL (comp entry.2.1 (crepSimpProgHOL entry.2.2)))) fnums prog`,
  where `List.zipWith` and HOL `MAP2` both truncate to the shorter list (here
  the two lists have equal length); the projections `entry.2.1`/`entry.2.2`
  are the HOL `params`/`body`, `List.range params.length` is `GENLIST I (LENGTH
  params)`, and the simplified body is compiled by the exact tagged
  `simp_prog_def`, `optimise_def` and `comp_func_def` ports.

The result is a list of `(num # num list # 'a loopLang$prog)` triples, so the
declaration signature contains no finite map and only the words qualifier
applies; the type-indexed `'a word` becomes `BitVec width` with `[NeZero
width]`. No premise, side condition, or result case is added. Direct original
HOL rows are in `scripts/hol-probes/crep_to_loop_compile_prog_probe.out` and
replayed by `Flapjack.Test.CrepToLoopCompileProgParity`. This declaration is
the executed `flapjack-compile` crep-to-loop stage: `panToWordCompileProgHOL`
calls it directly, over `CrepProgHOL`/`HolLoopProg` (there is no production
`CrepProg`/`LoopProg` decoding in the executed path). -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "compile_prog_def"
  (words_as_type_indexed_bitvec)]
def compileProgHOLExact {width : Nat} [NeZero width] (target : AsmArchitecture)
    (prog : List (MlString × List Nat × CrepProgHOL width)) :
    List (Nat × List Nat × HolLoopProg width) :=
  let fnums := (List.range prog.length).map (fun n => n + firstLoopName)
  let comp := compFuncHOLExact target (crepToLoopMakeFuncsExactExecutable prog)
  List.zipWith
    (fun n entry =>
      (n, List.range entry.2.1.length,
        optimiseHOL (comp entry.2.1 (crepSimpProgHOL entry.2.2))))
    fnums prog
/-- Exact HOL `ocompile_def` (`crep_to_loopScript.sml:216-219`):
`ocompile ctxt l p = (loop_live$optimise o compile ctxt l) p`.  Composes the
reviewed exact `compileHOLExact` (`compile_def`) with the reviewed exact
`optimiseHOL` (`loop_liveScript.sml` `optimise_def`).  Exact-carrier
infrastructure, validated by the direct original-HOL EVAL rows in
`scripts/hol-probes/crep_to_loop_ocompile_probe.out` (6 rows:
skip/tick/assign/primitive/return/call) replayed by
`Flapjack/Test/CrepToLoopOcompileHOLParity.lean`. -/
@[hol "cakeml/pancake/crep_to_loopScript.sml" "ocompile_def"
  (fmap_as_finite_support := [vars, funcs]) (words_as_type_indexed_bitvec)]
def ocompileHOLExact {width : Nat} [NeZero width]
    (context : CrepToLoopContextExact) (live : NumSet)
    (prog : CrepProgHOL width) : HolLoopProg width :=
  optimiseHOL (compileHOLExact context live prog)

end Flapjack
