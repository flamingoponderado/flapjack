module

public import Flapjack.SemanticPrimitivesHOL
public import Flapjack.HolArb

@[expose] public section

/-! backendProofScript.sml: `the_EvalDecs_def`, the projection out of HOL's
`EvalDecs` constructor of `eval_state`. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack Flapjack.SemanticPrimitivesHOL

/-- Flapjack infrastructure: a concrete inhabitant of `EvalDecsState`, so that
HOL's `ARB` completion of `the_EvalDecs` at the `EvalOracle` clause has a value.
Not a HOL declaration. -/
instance : Nonempty EvalDecsState :=
  ⟨{ compiler := fun _ => none
     compilerState := .conv none []
     envIdCounter := (0, 0, 0)
     decodeDecs := fun _ => none }⟩

/-- Original `the_EvalDecs_def` (`backendProofScript.sml:4482`):
`the_EvalDecs (EvalDecs x) = x`. HOL's `Definition` supplies only the
`EvalDecs` clause and completes `EvalOracle` with `ARB`; that unspecified value
is the shared opaque `holArb`. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "the_EvalDecs_def"]
noncomputable def theEvalDecs : EvalState → EvalDecsState
  | .evalDecs x => x
  | .evalOracle _ => holArb EvalDecsState

end Flapjack.Compiler.Backend.BackendProof
