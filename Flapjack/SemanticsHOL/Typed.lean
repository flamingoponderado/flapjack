module

public import Flapjack.SemanticsHOL
public import Flapjack.PrimTypesHOL.Types
public import Flapjack.PrimSemEnv
public import Flapjack.CakeParser.CmlGrammar
public import Flapjack.CakeParser.LexerHOL
public import Flapjack.CakeParser.PtreeConversion.Exact
public import Flapjack.CakeParser.PtreeConversion.Decls
public import Flapjack.Misc.Grammar
public import Flapjack.Misc.Option

@[expose] public section

/-! Source semantics state, parser relation, top-level source semantics and
typeability. -/
namespace Flapjack.SemanticsHOL
open Flapjack.TypeSystemHOL Flapjack.SemanticPrimitivesHOL Flapjack.AstHOL
open Flapjack.Basis.Pure.MlString Flapjack.CakeParser Flapjack.Misc.Grammar
  Flapjack.Misc.Location Flapjack.CakeParser.PtreeConversion.Exact

@[hol "cakeml/semantics/semanticsScript.sml" "state"]
structure SourceState (σ : Type) where
  tenv : TypeEnv
  typeIds : TypeIds
  semSt : SemanticPrimitivesHOL.State σ
  semEnv : SemEnv Value

@[hol "cakeml/semantics/semanticsScript.sml" "semantics"]
inductive SourceSemantics where
  | cannotParse
  | illTyped
  | execute : (HolBehaviour → Prop) → SourceSemantics

/-- Original `parse_def` (`semanticsScript.sml:10`): choose a valid top-level
parse tree whose fringe is the token stream, then convert it to declarations. -/
@[hol "cakeml/semantics/semanticsScript.sml" "parse_def"]
noncomputable def parse (toks : List (Token × Locs)) : Option (List Dec) :=
  match holOptionSome (fun pt : Mlptree =>
      validLptree Flapjack.CakeParser.cmlG pt ∧
      treeHead pt = .nt (.inl .nTopLevelDecs) ∧
      realFringe pt = toks.map (fun entry => (Symbol.tok entry.1, entry.2))) with
  | none => none
  | some p => ptreeTopLevelDecsHOL p

/-- A program is typeable if it declares a disjoint set of fresh type IDs. -/
@[hol "cakeml/semantics/semanticsScript.sml" "can_type_prog_def"]
def canTypeProg {σ : Type} (st : SourceState σ) (prog : List Dec) : Prop :=
  ∃ newIds newEnv, disjointTypeIds st.typeIds newIds ∧ TypeDs true st.tenv prog newIds newEnv

open Classical in
/-- Original `semantics_def` (`semanticsScript.sml:78`): parse the source,
check typeability of the prelude followed by the parsed program, and run the
type-soundness-checked source semantics. -/
@[hol "cakeml/semantics/semanticsScript.sml" "semantics_def"]
noncomputable def semantics {σ : Type} (state : SourceState σ) (prelude : List Dec)
    (input : List HolChar) : SourceSemantics :=
  match parse (Flapjack.CakeParser.LexerHOL.lexerFunHOL input) with
  | none => .cannotParse
  | some prog =>
      if canTypeProg state (prelude ++ prog) then
        .execute (semanticsProg state.semSt state.semEnv (prelude ++ prog))
      else .illTyped

/-- Original `semantics_init_def` (`semanticsScript.sml:88`): the source
semantics initialized with the primitive type environment and semantic state. -/
@[hol "cakeml/semantics/semanticsScript.sml" "semantics_init_def"]
noncomputable def semanticsInit {σ : Type} (ffi : HolFfiState σ) :
    List Dec → List HolChar → SourceSemantics :=
  semantics
    { tenv := Flapjack.PrimTypesHOL.primTenv
      typeIds := Flapjack.PrimTypesHOL.primTypeIds
      semSt := (Flapjack.PrimSemEnv.primSemEnvThe ffi).1
      semEnv := (Flapjack.PrimSemEnv.primSemEnvThe ffi).2 }

end Flapjack.SemanticsHOL
