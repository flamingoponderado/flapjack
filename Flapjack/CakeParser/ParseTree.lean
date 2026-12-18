module

public import Flapjack.CakeParser.Nonterminal
public import Flapjack.CakeParser.Tokens
public import Flapjack.Misc.Location

@[expose] public section

/-! CakeML's instantiated grammar parse trees. These declarations specialize
HOL's polymorphic grammar carrier to CakeML and are infrastructure rather
than claims to port its polymorphic datatype or helper theorems. -/
namespace Flapjack.CakeParser
open Flapjack.Misc.Location

/-- HOL's `MMLnonT inf`, with generated nonterminals and numeric auxiliaries. -/
abbrev Rule := Sum Nonterminal Nat

/-- A CakeML grammar tree, retaining terminal or nonterminal leaves and
source spans on every node. -/
inductive ParseTree where
  | leaf : Sum Rule Token → Locs → ParseTree
  | node : Rule → Locs → List ParseTree → ParseTree
  deriving BEq

namespace ParseTree

def location : ParseTree → Locs
  | .leaf _ loc => loc
  | .node _ loc _ => loc

def token : ParseTree → Option Token
  | .leaf (.inr token) _ => some token
  | _ => none

/-- Empty lists have unknown location; otherwise use the first and last
child's source endpoints, including sentinel positions. -/
def listLocation : List ParseTree → Locs
  | [] => unknownLoc
  | first :: rest =>
      let .locs start _ := first.location
      let .locs _ stop := (rest.getLast?.getD first).location
      .locs start stop

def mkNode (rule : Rule) (children : List ParseTree) : ParseTree :=
  .node rule (listLocation children) children

/-- HOL's `valid_locs` (`grammarScript.sml:135`) instantiated at the CakeML
    parse-tree carrier: every node span is the span of its children. -/
def validLocs : ParseTree → Prop
  | .leaf _ _ => True
  | .node _ loc children =>
    loc = listLocation children ∧ ∀ child, child ∈ children → validLocs child
termination_by tree => sizeOf tree
decreasing_by
  have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf
  omega

end ParseTree
end Flapjack.CakeParser
