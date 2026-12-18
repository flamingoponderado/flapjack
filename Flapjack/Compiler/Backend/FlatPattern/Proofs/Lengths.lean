module

public import Flapjack.Compiler.Backend.FlatPattern.CompileTotal

@[expose] public section

/-! Length preservation of the pattern compiler. -/
namespace Flapjack.Compiler.Backend.FlatPattern
open Flapjack.Compiler.Backend.FlatLang
open Flapjack.Basis.Pure.MlString

/-- The compiler's third component keeps the length of the input expression
list and of the input match-row list. -/
private theorem lengthCompileExpsSnd (cfg : Config) :
    (∀ _ : Exp, True) ∧
    (∀ _ : List (MlString × MlString × Exp), True) ∧
    (∀ es : List Exp, (compileExps cfg es).2.2.length = es.length) ∧
    (∀ ps : List (Pat × Exp), (compileMatch cfg ps).2.2.length = ps.length) := by
  apply compileExp.mutual_induct cfg
  all_goals intros
  all_goals simp_all [compileExps, compileMatch]

/-- The tuple form of length preservation: whenever the compiler returns
`(index, flag, output)`, the output has the length of the input. -/
@[hol "cakeml/compiler/backend/flat_patternScript.sml" "LENGTH_compile_exps_IMP"]
theorem lengthCompileExpsImp :
    (∀ (_ : Config) (_ : Exp), True) ∧
    (∀ (cfg : Config) (expressions : List Exp) (index : Nat) (flag : Bool)
      (output : List Exp), compileExps cfg expressions = (index, flag, output) →
      output.length = expressions.length) ∧
    (∀ (cfg : Config) (rows : List (Pat × Exp)) (index : Nat) (flag : Bool)
      (output : List (Pat × Exp)), compileMatch cfg rows = (index, flag, output) →
      output.length = rows.length) := by
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro cfg expressions index flag output compiled
    have outputEq : output = (compileExps cfg expressions).2.2 := by
      simpa using (congrArg (fun t : Nat × Bool × List Exp => t.2.2) compiled).symm
    rw [outputEq]
    exact (lengthCompileExpsSnd cfg).2.2.1 expressions
  · intro cfg rows index flag output compiled
    have outputEq : output = (compileMatch cfg rows).2.2 := by
      simpa using (congrArg (fun t : Nat × Bool × List (Pat × Exp) => t.2.2) compiled).symm
    rw [outputEq]
    exact (lengthCompileExpsSnd cfg).2.2.2 rows

/-- The projection form of length preservation. -/
@[hol "cakeml/compiler/backend/flat_patternScript.sml" "LENGTH_SND_compile_exps"]
theorem lengthSndCompileExps (cfg : Config) (expressions : List Exp)
    (rows : List (Pat × Exp)) :
    (compileExps cfg expressions).2.2.length = expressions.length ∧
    (compileMatch cfg rows).2.2.length = rows.length :=
  ⟨(lengthCompileExpsSnd cfg).2.2.1 expressions, (lengthCompileExpsSnd cfg).2.2.2 rows⟩

end Flapjack.Compiler.Backend.FlatPattern
