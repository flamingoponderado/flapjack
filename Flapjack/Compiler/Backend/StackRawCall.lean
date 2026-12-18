module

public import Flapjack.Compiler.Backend.StackLang.Prog
public import Flapjack.Misc.Sptree

@[expose] public section

/-! Native Stack raw-call transformation. Production routing is a separate
obligation: the broad fuelled StackRawCall helper is not this definition. -/
namespace Flapjack.Compiler.Backend.StackRawCall
open Flapjack Flapjack.Compiler.Backend.StackLang

/-- Original entry-allocation recognition. A bare StackAlloc is not an entry. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "seq_stack_alloc_def"
  (words_as_type_indexed_bitvec)]
def seqStackAlloc {width : Nat} [NeZero width] : HolProg width → Option Nat
  | .seq (.stackAlloc k) _ => some k
  | _ => none

/-- Original `seq_stack_alloc_pmatch`: the first-order pattern-match form of
    the entry-allocation recognizer (HOL's `PMATCH` renders as a Lean `match`). -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "seq_stack_alloc_pmatch"
  (words_as_type_indexed_bitvec)]
theorem seqStackAlloc_pmatch {width : Nat} [NeZero width] (p : HolProg width) :
    seqStackAlloc p = (match p with
      | .seq (.stackAlloc k) _ => some k
      | _ => none) := by
  rfl

/-- Original left-to-right information collection; later duplicate keys win. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "collect_info_def"
  (words_as_type_indexed_bitvec)]
def collectInfo {width : Nat} [NeZero width] :
    List (Nat × HolProg width) → Spt Nat → Spt Nat
  | [], info => info
  | (n, body) :: rest, info =>
      collectInfo rest (match seqStackAlloc body with
        | none => info
        | some k => sptInsert n k info)

/-- Original recognition of a stack release followed by a direct tail call. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "dest_case_def"
  (words_as_type_indexed_bitvec)]
def destCase {width : Nat} [NeZero width] (first second : HolProg width) :
    Option (Nat × Nat) :=
  match first, second with
  | .stackFree k, .call none (.inl dest) none => some (k, dest)
  | _, _ => none

/-- Original `dest_case_pmatch`: the first-order pattern-match form of the
    stack-release/direct-call recognizer (HOL's `PMATCH` renders as `match`). -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "dest_case_pmatch"
  (words_as_type_indexed_bitvec)]
theorem destCase_pmatch {width : Nat} [NeZero width] (p1 p2 : HolProg width) :
    destCase p1 p2 = (match p1 with
      | .stackFree k => (match p2 with
        | .call none (.inl dest) none => some (k, dest)
        | _ => none)
      | _ => none) := by
  cases p1 with
  | stackFree k =>
    cases p2 with
    | call handler target tail =>
      cases handler
      all_goals cases target
      all_goals cases tail
      all_goals rfl
    | _ => rfl
  | _ => rfl

/-- Original raw-call substitution, retaining the supplied default tree. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "comp_seq_def"
  (words_as_type_indexed_bitvec)]
def compSeq {width : Nat} [NeZero width] (first second : HolProg width)
    (info : Spt Nat) (fallback : HolProg width) : HolProg width :=
  match destCase first second with
  | none => fallback
  | some (k, dest) =>
      match sptLookup dest info with
      | none => fallback
      | some l =>
          if l = k then .rawCall dest
          else if l < k then .seq (.stackFree (k - l)) (.rawCall dest)
          else .seq .tick (.seq (.stackAlloc (l - k)) (.rawCall dest))

/-- Original recursive compiler. NONE-return calls are unchanged, including
populated handlers; only returning continuations are recursively compiled. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "comp_def"
  (words_as_type_indexed_bitvec)]
def comp {width : Nat} [NeZero width] (info : Spt Nat) : HolProg width → HolProg width
  | .seq first second => compSeq first second info (.seq (comp info first) (comp info second))
  | .ite op r ri first second => .ite op r ri (comp info first) (comp info second)
  | .loop body => .loop (comp info body)
  | .call (some (body, lr, l1, l2)) dest none =>
      .call (some (comp info body, lr, l1, l2)) dest none
  | .call (some (body, lr, l1, l2)) dest (some (handler, k1, k2)) =>
      .call (some (comp info body, lr, l1, l2)) dest (some (comp info handler, k1, k2))
  | other => other

/-- Original `comp_pmatch`: the first-order pattern-match form of the recursive
    compiler (HOL's `PMATCH` renders as a Lean `match`). -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "comp_pmatch"
  (words_as_type_indexed_bitvec)]
theorem comp_pmatch {width : Nat} [NeZero width] (i : Spt Nat) (p : HolProg width) :
    comp i p = (match p with
      | .seq p1 p2 => compSeq p1 p2 i (.seq (comp i p1) (comp i p2))
      | .ite c r ri p1 p2 => .ite c r ri (comp i p1) (comp i p2)
      | .loop body => .loop (comp i body)
      | .call (some (body, lr, l1, l2)) dest none =>
          .call (some (comp i body, lr, l1, l2)) dest none
      | .call (some (body, lr, l1, l2)) dest (some (handler, k1, k2)) =>
          .call (some (comp i body, lr, l1, l2)) dest (some (comp i handler, k1, k2))
      | other => other) := by
  cases p with
  | call handler dest tail =>
    cases handler with
    | none => rfl
    | some triple =>
      obtain ⟨body, lr, l1, l2⟩ := triple
      cases tail with
      | none => rfl
      | some pair =>
        obtain ⟨handler, k1, k2⟩ := pair
        rfl
  | _ => rfl

/-- Original top-level compiler preserves the first Seq node without applying
compSeq there, so a function entry allocation remains at the entry. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "comp_top_def"
  (words_as_type_indexed_bitvec)]
def compTop {width : Nat} [NeZero width] (info : Spt Nat) : HolProg width → HolProg width
  | .seq first second => .seq (comp info first) (comp info second)
  | other => comp info other

/-- Original `comp_top_pmatch`: the first-order pattern-match form of the
    top-level compiler (HOL's `PMATCH` renders as a Lean `match`). -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "comp_top_pmatch"
  (words_as_type_indexed_bitvec)]
theorem compTop_pmatch {width : Nat} [NeZero width] (i : Spt Nat) (p : HolProg width) :
    compTop i p = (match p with
      | .seq p1 p2 => .seq (comp i p1) (comp i p2)
      | _ => comp i p) := by
  cases p with
  | seq p1 p2 => rfl
  | _ => rfl

/-- Original whole-program wrapper collects frame sizes from the complete input
before compiling any body. Keys, list order and duplicate entries are retained.
This native definition is not yet the executed broad compiler route. -/
@[hol "cakeml/compiler/backend/stack_rawcallScript.sml" "compile_def"
  (words_as_type_indexed_bitvec)]
def compile {width : Nat} [NeZero width]
    (programs : List (Nat × HolProg width)) : List (Nat × HolProg width) :=
  let info := collectInfo programs .ln
  programs.map fun (name, body) => (name, compTop info body)

end Flapjack.Compiler.Backend.StackRawCall
