module

public import Flapjack.Compiler.Backend.Semantics.BvlSem.ApplyCode
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-! Code replacement for BVL primitive application. -/
namespace Flapjack.Compiler.Backend.BvlProps
open Flapjack.Compiler.Backend.BvlSem Flapjack.SemanticPrimitivesHOL

namespace CodeCarrier
/-- Canonical BVL reference-map state representation roundtrip. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : StateBroad C F, (State.ofBroad s).toBroad = s) ∧
      (∀ s : Flapjack.Compiler.Backend.BvlSem.State C F, State.ofBroad s.toBroad = s) :=
  BvlSem.holFmapAsFiniteSupportWitness
end CodeCarrier

/-- Replace code and compiler fields in a successful optional primitive result. -/
def setCodeOption {C F : Type} (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C) (result : Option (BvlSem.Value × State C F)) :
    Option (BvlSem.Value × State C F) :=
  result.map fun (value, state) => (value, { state with code := code, compile := compiler, compileOracle := oracle })

/-- Global primitives commute with replacing code and compiler fields. -/
theorem applyGlobal_setCode {C F : Type} (op : ClosLang.GlobOp) (args : List BvlSem.Value)
    (state : State C F) (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C) :
    applyGlobal op args { state with code := code, compile := compiler, compileOracle := oracle } =
      setCodeOption code compiler oracle (applyGlobal op args state) := by
  unfold applyGlobal setCodeOption
  repeat' split
  all_goals simp_all [Function.comp_def]

/-- Block primitives commute with replacing code and compiler fields. -/
theorem applyBlock_setCode {C F : Type} (op : ClosLang.BlockOp) (args : List BvlSem.Value)
    (state : State C F) (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C) :
    applyBlock op args { state with code := code, compile := compiler, compileOracle := oracle } =
      setCodeOption code compiler oracle (applyBlock op args state) := by
  unfold applyBlock setCodeOption
  repeat' split
  all_goals simp_all [Option.map_bind, Function.comp_def]

/-- Numeric primitives commute with replacing code and compiler fields. -/
theorem applyNumeric_setCode {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state : State C F) (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C) :
    applyNumeric op args { state with code := code, compile := compiler, compileOracle := oracle } =
      setCodeOption code compiler oracle (applyNumeric op args state) := by
  cases op <;> simp [applyNumeric, setCodeOption, Option.map_map, Function.comp_def]


/-- Memory primitives commute with replacing code and compiler fields. -/
theorem applyMemory_setCode {C F : Type} (op : ClosLang.MemOp) (args : List BvlSem.Value)
    (state : State C F) (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C) :
    applyMemory op args { state with code := code, compile := compiler, compileOracle := oracle } =
      setCodeOption code compiler oracle (applyMemory op args state) := by
  unfold applyMemory setCodeOption
  repeat' split
  all_goals simp_all [Option.map_bind, Function.comp_def]
  all_goals try omega
  all_goals (repeat' (congr 1; funext value; cases value <;>
    simp [Option.map_bind, Function.comp_def]))



/-- A successful non-install operation remains successful when the code
domain is extended and the compiler fields are replaced. -/
theorem doApp_withCode {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state next : State C F) (value : BvlSem.Value) (code : Spt (Nat × Bvl.Exp))
    (compiler : Compiler C) (oracle : CompileOracle C)
    (run : doApp op args state = .val (value, next)) (notInstall : op ≠ .install)
    (domain : ∀ key, sptDomain state.code key → sptDomain code key) :
    doApp op args { state with code := code, compile := compiler, compileOracle := oracle } =
      .val (value, { next with code := code, compile := compiler, compileOracle := oracle }) := by
  cases op with
  | globOp operation =>
    simp only [doApp] at run
    case_eqs at run
    simp [doApp, applyGlobal_setCode, setCodeOption,
      ‹applyGlobal operation args state = some _›]
  | blockOp operation =>
    simp only [doApp] at run
    case_eqs at run
    simp [doApp, applyBlock_setCode, setCodeOption,
      ‹applyBlock operation args state = some _›]
  | memOp operation =>
    simp only [doApp] at run
    case_eqs at run
    simp [doApp, applyMemory_setCode, setCodeOption,
      ‹applyMemory operation args state = some _›]
  | intOp operation =>
    simp only [doApp] at run
    case_eqs at run
    simp [doApp, applyNumeric_setCode, setCodeOption,
      ‹applyNumeric (.intOp operation) args state = some _›]
  | wordOp operation =>
    simp only [doApp] at run
    case_eqs at run
    simp [doApp, applyNumeric_setCode, setCodeOption,
      ‹applyNumeric (.wordOp operation) args state = some _›]
  | label index =>
    simp only [doApp] at run
    case_eqs at run
    have hlookup := ‹sptLookup index state.code = some _›
    have hpresent := domain index (by simp [sptDomain, hlookup])
    cases hnew : sptLookup index code with
    | none => simp [sptDomain, hnew] at hpresent
    | some entry => simp [doApp, hnew]
  | install => exact (notInstall rfl).elim
  | ffi | thunkOp =>
    simp only [doApp] at run ⊢
    case_eqs at run ⊢

/-- A non-install error is preserved when the new code domain is contained
in the old one, or the error is not a type error. -/
theorem doApp_withCodeErr {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state : State C F) (error : ErrorResult BvlSem.Value) (code : Spt (Nat × Bvl.Exp))
    (compiler : Compiler C) (oracle : CompileOracle C)
    (run : doApp op args state = .err error) (notInstall : op ≠ .install)
    (guard : (∀ key, sptDomain code key → sptDomain state.code key) ∨ error ≠ .abort .typeError) :
    doApp op args { state with code := code, compile := compiler, compileOracle := oracle } = .err error := by
  cases op with
  | globOp operation =>
    cases found : applyGlobal operation args state <;>
      simp_all [doApp, applyGlobal_setCode, setCodeOption]
  | blockOp operation =>
    cases found : applyBlock operation args state <;>
      simp_all [doApp, applyBlock_setCode, setCodeOption]
  | memOp operation =>
    cases found : applyMemory operation args state <;>
      simp_all [doApp, applyMemory_setCode, setCodeOption]
  | intOp operation =>
    cases found : applyNumeric (.intOp operation) args state <;>
      simp_all [doApp, applyNumeric_setCode, setCodeOption]
  | wordOp operation =>
    cases found : applyNumeric (.wordOp operation) args state <;>
      simp_all [doApp, applyNumeric_setCode, setCodeOption]
  | label index =>
    cases args with
    | cons a rest => simp_all [doApp]
    | nil =>
      cases found : sptLookup index state.code with
      | some entry => simp [doApp, found] at run
      | none =>
        simp [doApp, found] at run
        subst error
        have subset := guard.resolve_right (by simp)
        cases newFound : sptLookup index code with
        | none => simp [doApp, newFound]
        | some entry =>
          have present := subset index (by simp [sptDomain, newFound])
          simp [sptDomain, found] at present
  | install => exact (notInstall rfl).elim
  | ffi | thunkOp =>
    simp only [doApp] at run ⊢
    repeat' split at run
    all_goals simp_all

/-- Successful non-install application is preserved when the code domain grows. -/
@[hol "cakeml/compiler/backend/semantics/bvlPropsScript.sml" "do_app_with_code"
  (fmap_as_finite_support := [refs])]
theorem doAppWithCode {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state : Flapjack.Compiler.Backend.BvlSem.State C F) (value : BvlSem.Value)
    (next : Flapjack.Compiler.Backend.BvlSem.State C F) (code : Spt (Nat × Bvl.Exp))
    (compiler : Compiler C) (oracle : CompileOracle C)
    (h : doApp op args state = .val (value, next) ∧ op ≠ .install)
    (domain : ∀ key, sptDomain state.code key → sptDomain code key) :
    doApp op args { state with code := code, compile := compiler, compileOracle := oracle } =
      .val (value, { next with code := code, compile := compiler, compileOracle := oracle }) :=
  doApp_withCode op args state next value code compiler oracle h.1 h.2 domain

/-- Non-install errors persist under the original code-domain condition. -/
@[hol "cakeml/compiler/backend/semantics/bvlPropsScript.sml" "do_app_with_code_err_not_Install"
  (fmap_as_finite_support := [refs])]
theorem doAppWithCodeErr {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state : Flapjack.Compiler.Backend.BvlSem.State C F) (error : ErrorResult BvlSem.Value)
    (code : Spt (Nat × Bvl.Exp)) (compiler : Compiler C) (oracle : CompileOracle C)
    (h : doApp op args state = .err error ∧ op ≠ .install)
    (guard : (∀ key, sptDomain code key → sptDomain state.code key) ∨ error ≠ .abort .typeError) :
    doApp op args { state with code := code, compile := compiler, compileOracle := oracle } = .err error :=
  doApp_withCodeErr op args state error code compiler oracle h.1 h.2 guard


/-- Flapjack helper: an installation error persists when the replacement
code has the same domain. Installation errors are always type errors, so the
second disjunct of the domain guard is impossible. -/
private theorem installErrorCodeEq {C F : Type} (args : List BvlSem.Value)
    (state : Flapjack.Compiler.Backend.BvlSem.State C F)
    (error : ErrorResult BvlSem.Value) (code : Spt (Nat × Bvl.Exp))
    (run : doInstall args state = .err error)
    (guard : sptDomain code = sptDomain state.code ∨ error ≠ .abort .typeError) :
    doInstall args { state with code := code } = .err error := by
  have errType : error = .abort .typeError := by
    unfoldSplit doInstall
    aesop
  subst error
  rcases guard with same | notType
  · have lookupNone (key : Nat) :
        sptLookup key code = none ↔ sptLookup key state.code = none := by
      have hdom : sptDomain code key ↔ sptDomain state.code key := by
        rw [same]
      unfold sptDomain at hdom
      cases h1 : sptLookup key code with
      | none =>
        cases h2 : sptLookup key state.code with
        | none => simp
        | some _ => simp [h1, h2] at hdom
      | some _ =>
        cases h2 : sptLookup key state.code with
        | none => simp [h1, h2] at hdom
        | some _ => simp
    cases args with
    | nil => simp [doInstall]
    | cons v1 rest =>
      cases rest with
      | nil => simp [doInstall]
      | cons v2 rest2 =>
        cases rest2 with
        | cons v3 rest3 => simp [doInstall]
        | nil =>
          cases hbytes : valueToBytes v1 with
          | none => simp [doInstall, hbytes]
          | some bytes =>
            cases hwords : valueToWords v2 with
            | none => simp [doInstall, hbytes, hwords]
            | some data =>
              cases horacle : state.compileOracle 0 with
              | mk cfg progs =>
                simp only [doInstall, hbytes, hwords, horacle] at run ⊢
                have disjEq :
                    ((∀ entry ∈ progs, sptLookup entry.1 code = none) ∧
                      (progs.map Prod.fst).Nodup) ↔
                    ((∀ entry ∈ progs, sptLookup entry.1 state.code = none) ∧
                      (progs.map Prod.fst).Nodup) := by
                  constructor
                  · intro h
                    exact ⟨fun entry hm => (lookupNone entry.1).1 (h.1 entry hm), h.2⟩
                  · intro h
                    exact ⟨fun entry hm => (lookupNone entry.1).2 (h.1 entry hm), h.2⟩
                simp only [disjEq]
                by_cases disjState :
                    (∀ entry ∈ progs, sptLookup entry.1 state.code = none) ∧
                      (progs.map Prod.fst).Nodup
                · simp only [disjState] at run ⊢
                  cases hcompile : state.compile cfg progs with
                  | none => simp [hcompile] at run ⊢
                  | some comp =>
                    obtain ⟨bytes', data', cfg'⟩ := comp
                    cases progs with
                    | nil => simp [hcompile] at run ⊢
                    | cons progsHead progsTail =>
                      obtain ⟨key, entry⟩ := progsHead
                      simp only [hcompile] at run ⊢
                      by_cases ok : bytes = bytes' ∧ data = data' ∧
                          (state.compileOracle (0 + 1)).fst = cfg'
                      · simp [ok] at run ⊢
                        exact run
                      · simp [ok] at run ⊢
                · simp only [disjState] at run ⊢
                  exact run
  · exact (notType rfl).elim

/-- Errors persist when the replacement code has the same domain, including
installation. Length note: HOL is 21 lines (135-155), Lean theorem is 20 lines
plus the 78-line private installation helper (98 total, about 4.7x, disclosed
over 2x). -/
@[hol "cakeml/compiler/backend/semantics/bvlPropsScript.sml" "do_app_with_code_err"
  (fmap_as_finite_support := [refs])]
theorem doAppWithCodeErrDomain {C F : Type} (op : ClosLang.Op) (args : List BvlSem.Value)
    (state : Flapjack.Compiler.Backend.BvlSem.State C F) (error : ErrorResult BvlSem.Value)
    (code : Spt (Nat × Bvl.Exp)) (run : doApp op args state = .err error)
    (guard : sptDomain code = sptDomain state.code ∨ error ≠ .abort .typeError) :
    doApp op args { state with code := code } = .err error := by
  by_cases install : op = .install
  · subst op
    simp only [doApp] at run ⊢
    exact installErrorCodeEq args state error code run guard
  · have guard' : (∀ key, sptDomain code key → sptDomain state.code key) ∨
        error ≠ .abort .typeError := by
        rcases guard with same | notType
        · left
          intro key present
          rw [← same]
          exact present
        · exact Or.inr notType
    have preserved := doApp_withCodeErr op args state error code state.compile
      state.compileOracle run install guard'
    simpa using preserved

end Flapjack.Compiler.Backend.BvlProps
