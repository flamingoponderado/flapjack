module

public import Flapjack.Pancake.PanLang.Decl
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.Basis.Pure.MlString.Order
public import Flapjack.Basis.Pure.MlList
public import Flapjack.Basis.Pure.MlInt
public import Flapjack.Misc.ListLookup
public import Flapjack.FiniteMap.AlistExact.Lookup
public import Flapjack.FiniteMap.AlistExact.Delete
public import Flapjack.Compiler.Encoders.Asm
public import Flapjack.Misc.ErrorLogMonad
public import Flapjack.Basis.Pure.Mlmap

@[expose] public section

/-!
Faithful HOL-shaped carriers and helper definitions for CakeML's `panStatic`
theory (`cakeml/pancake/panStaticScript.sml`).

The production `Flapjack.Pancake.PanStatic` module keeps a `String`-backed
identifier carrier and a cache-augmented `StructInfo`, so it cannot be tagged
against HOL.  This module carries the exact HOL shapes instead: identifiers are
the tagged `MlString` aliases (`MlS`), shapes are the tagged `ShapeHOL`, struct
information is the tagged `StructInfoHOLExact`, and every identifier payload of
the panStatic datatypes is an `MlS`.

This batch covers the twelve map-free datatypes (lines 75-204 of the script)
and the shape/basedness, exit-ness and message helpers that need no `context`
(the `context`/`prog_return` records hold CakeML `mlmap`s, whose carrier is the
separate `balanced_map`/`mlmap` port, so they are not part of this module).

`strlit "..."` renders as `MlString.ofString`, HOL's `^` on `mlstring` as the
tagged `MlString.strcat` (`strcat_def`), HOL's `concat` as the tagged
`MlString.concat` (`concat_def`), `OPT_MMAP` as `List.mapM` (the reviewed
rendering used throughout `PanItree`), `LLOOKUP` as the tagged `llookup`,
`ALOOKUP` as the tagged `holALookup`, `ZIP`/`UNZIP` as `List.zip`/`List.unzip`,
and `num_to_str` as the tagged `numToStr`.  -/

namespace Flapjack.Pancake.PanStaticHOL

/-- The faithful Cake `mlstring` carrier, local abbreviation. -/
abbrev MlS := Flapjack.Basis.Pure.MlString.MlString

open Flapjack.Basis.Pure.MlString (ofString strcat)
open Flapjack.Basis.Pure.MlString.MlString (concat)
open Flapjack.Pancake.PanLang
open Flapjack.Misc
open Flapjack.Misc.ErrorLogMonad

/-! ### Datatypes (`panStaticScript.sml:75-204`) -/

/-- Exact port of HOL `panStatic$staterr` (`panStaticScript.sml:75-80`):
`ScopeErr mlstring | WarningErr mlstring | GenErr mlstring | ShapeErr mlstring`,
with every message the exact `mlstring` carrier. -/
@[hol "cakeml/pancake/panStaticScript.sml" "staterr"]
inductive StaterrHOL where
  | scopeErr (message : MlS)
  | warningErr (message : MlS)
  | genErr (message : MlS)
  | shapeErr (message : MlS)
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$based` (`panStaticScript.sml:94-99`): four
nullary constructors, in HOL's priority order. -/
@[hol "cakeml/pancake/panStaticScript.sml" "based"]
inductive BasedHOL where
  | based
  | notBased
  | trusted
  | notTrusted
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$shaped_based` (`panStaticScript.sml:102-107`):
`WordB based | StructB (shaped_based list) | NamedB stcname ((fldname # shaped_based) list)`,
with `stcname`/`fldname` the exact `mlstring` carrier. -/
@[hol "cakeml/pancake/panStaticScript.sml" "shaped_based"]
inductive ShapedBasedHOL where
  | wordB (basedness : BasedHOL)
  | structB (fields : List ShapedBasedHOL)
  | namedB (name : MlS) (fields : List (MlS × ShapedBasedHOL))
  deriving Repr

/-- Exact port of HOL `panStatic$reachable` (`panStaticScript.sml:114-118`):
`IsReach | NotReach | WarnReach`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "reachable"]
inductive ReachableHOL where
  | isReach
  | notReach
  | warnReach
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$last_stmt` (`panStaticScript.sml:121-127`):
eight nullary constructors in HOL's order. -/
@[hol "cakeml/pancake/panStaticScript.sml" "last_stmt"]
inductive LastStmtHOL where
  | retLast
  | raiseLast
  | tailLast
  | breakLast
  | contLast
  | condExitLast
  | invisLast
  | otherLast
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$func_info` (`panStaticScript.sml:130-135`):
`ret_shape : shape`, `params : (varname # shape) list`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "func_info"]
structure FuncInfoHOL where
  retShape : ShapeHOL
  params : List (MlS × ShapeHOL)
  deriving Repr

/-- Exact port of HOL `panStatic$local_info` (`panStaticScript.sml:138-142`):
`vsh_bd : shaped_based`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "local_info"]
structure LocalInfoHOL where
  vshBd : ShapedBasedHOL
  deriving Repr

/-- Exact port of HOL `panStatic$global_info` (`panStaticScript.sml:145-149`):
`vshape : shape`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "global_info"]
structure GlobalInfoHOL where
  vshape : ShapeHOL
  deriving Repr

/-- Exact port of HOL `panStatic$scope` (`panStaticScript.sml:152-158`):
`FunScope funname mlstring | DeclScope varname | StcScope stcname fldname |
TopLevel`, over exact `mlstring` identifiers. -/
@[hol "cakeml/pancake/panStaticScript.sml" "scope"]
inductive ScopeHOL where
  | funScope (name : MlS) (description : MlS)
  | declScope (name : MlS)
  | stcScope (structName : MlS) (fieldName : MlS)
  | topLevel
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$exp_return` (`panStaticScript.sml:161-174`):
`sh_bd : shaped_based`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "exp_return"]
structure ExpReturnHOL where
  shBd : ShapedBasedHOL
  deriving Repr

/-- Exact port of HOL `panStatic$exps_return` (`panStaticScript.sml:177-181`):
`sh_bds : shaped_based list`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "exps_return"]
structure ExpsReturnHOL where
  shBds : List ShapedBasedHOL
  deriving Repr

/-- Exact port of HOL `panStatic$scoped_id` (`panStaticScript.sml:202-204`):
`Var | Fun | Stc`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "scoped_id"]
inductive ScopedIdHOL where
  | var
  | fun
  | stc
  deriving Repr, DecidableEq

/-- Exact port of HOL `panStatic$context` (`panStaticScript.sml:161-174`): the
    per-function checker state.  The four `map` fields are CakeML `mlmap`s (the
    reviewed `Flapjack.Basis.Pure.Mlmap.Mlmap` wrapper over `balanced_map`),
    `structs` is the struct-name context, and the remaining fields are the
    reviewed `scope`/`reachable`/`last_stmt`/`bool`/`mlstring` carriers. -/
@[hol "cakeml/pancake/panStaticScript.sml" "context"]
structure ContextHOL where
  locals : Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL
  globals : Flapjack.Basis.Pure.Mlmap.Mlmap MlS GlobalInfoHOL
  funcs : Flapjack.Basis.Pure.Mlmap.Mlmap MlS FuncInfoHOL
  exns : Flapjack.Basis.Pure.Mlmap.Mlmap MlS ShapeHOL
  structs : List (MlS × StructInfoHOLExact)
  scope : ScopeHOL
  inLoop : Bool
  isReachable : ReachableHOL
  last : LastStmtHOL
  loc : MlS

/-- Exact port of HOL `panStatic$prog_return` (`panStaticScript.sml:191-199`):
    the checker state returned by `static_check_prog`, with `var_delta` the
    reviewed `mlmap` carrier. -/
@[hol "cakeml/pancake/panStaticScript.sml" "prog_return"]
structure ProgReturnHOL where
  exitsFun : Bool
  exitsLoop : Bool
  last : LastStmtHOL
  varDelta : Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL
  currLoc : MlS

/-! ### `based` and `shaped_based` operations (`panStaticScript.sml:213-350`) -/

/-- `dropWhile` keeps a suffix: if the result is a cons, its tail is strictly
    shorter than the input.  This is the length fact HOL derives from
    `LENGTH_dropWhile_LESS_EQ` for the termination proof of `sh_bd_from_sh`. -/
theorem length_lt_of_dropWhile_eq_cons {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α) (rest : List α), xs.dropWhile p = x :: rest →
      rest.length < xs.length
  | [], _, _, h => by cases h
  | y :: ys, x, rest, h => by
      cases hpy : p y with
      | true =>
          simp only [List.dropWhile_cons, hpy, ite_true] at h
          have ih := length_lt_of_dropWhile_eq_cons p ys x rest h
          simp only [List.length_cons]
          omega
      | false =>
          simp only [List.dropWhile_cons, hpy] at h
          cases h
          simp

/-- A pair's second component is strictly smaller than the pair itself, for
    Lean's derived `sizeOf` on `Prod`. -/
theorem sizeOf_snd_lt_pair {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.2 < sizeOf p := by
  obtain ⟨a, b⟩ := p
  show sizeOf b < 1 + sizeOf a + sizeOf b
  omega

/-- A member of a list of pairs has its second component smaller than the list
    size plus one; the bound the `namedB` recursion of `shBdFromBd` needs. -/
theorem sizeOf_snd_lt_succ_sizeOf {α β : Type} [SizeOf α] [SizeOf β]
    (l : List (α × β)) (p : α × β) (h : p ∈ l) : sizeOf p.2 < 1 + sizeOf l := by
  have h1 := sizeOf_snd_lt_pair p
  have h2 := List.sizeOf_lt_of_mem h
  omega

/-- Exact port of HOL `sh_bd_from_sh_def` (`panStaticScript.sml:213-233`): build
    the shaped basedness of a shape from a struct context and one `based`.
    `OPT_MMAP` is `List.mapM`; `UNZIP`/`ZIP` are `List.unzip`/`List.zip`.  The
    recursion follows HOL's `measure LENGTH LEX measure shape_size`, rendered by
    the pair `(sctxt.length, sizeOf shape)`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_from_sh_def"]
def shBdFromSh (sctxt : List (MlS × StructInfoHOLExact)) (b : BasedHOL)
    (shape : ShapeHOL) : Option ShapedBasedHOL :=
  match shape with
  | .one => some (.wordB b)
  | .comb shapes =>
      match shapes.mapM (fun sh => shBdFromSh sctxt b sh) with
      | some sbs => some (.structB sbs)
      | none => none
  | .named nm =>
      match _hdw : sctxt.dropWhile (fun entry => !(entry.1 == nm)) with
      | (nm', info) :: sctxt' =>
          let (fieldNms, fieldShs) := info.fields.unzip
          match fieldShs.mapM (fun sh => shBdFromSh sctxt' b sh) with
          | some fieldSbs => some (.namedB nm' (fieldNms.zip fieldSbs))
          | none => none
      | _ => none
termination_by (sctxt.length, sizeOf shape)
decreasing_by
  · simp_wf
    refine Prod.Lex.right _ ?_
    have h := List.sizeOf_lt_of_mem ‹sh ∈ shapes›
    omega
  · simp_wf
    refine Prod.Lex.left _ _ ?_
    exact length_lt_of_dropWhile_eq_cons _ _ _ _ _hdw

/-- Exact port of HOL `sh_bd_from_bd_def` (`panStaticScript.sml:236-241`): build
    a shaped basedness with the shape of a given shaped basedness and one
    `based`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_from_bd_def"]
def shBdFromBd (b : BasedHOL) : ShapedBasedHOL → ShapedBasedHOL
  | .wordB _ => .wordB b
  | .structB sbs => .structB (sbs.map (fun sb => shBdFromBd b sb))
  | .namedB nm flds => .namedB nm (flds.map (fun pair => (pair.1, shBdFromBd b pair.2)))
termination_by sb => sizeOf sb
decreasing_by
  · simp_wf
    have h := List.sizeOf_lt_of_mem ‹sb ∈ sbs›
    omega
  · simp_wf
    have h := sizeOf_snd_lt_succ_sizeOf flds pair ‹pair ∈ flds›
    omega

mutual
  /-- Exact port of HOL `sh_bd_has_shape_def` (`panStaticScript.sml:244-256`):
      whether a shaped basedness has a given shape. -/
  @[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_has_shape_def"]
  def shBdHasShape : ShapeHOL → ShapedBasedHOL → Bool
    | .one, .wordB _ => true
    | .comb shs, .structB sbs => shBdHasShapeList shs sbs
    | .named nm, .namedB nm' _ => nm == nm'
    | _, _ => false
  def shBdHasShapeList : List ShapeHOL → List ShapedBasedHOL → Bool
    | [], [] => true
    | _ :: _, [] => false
    | [], _ :: _ => false
    | sh :: shs, sb :: sbs => shBdHasShape sh sb && shBdHasShapeList shs sbs
end

mutual
  /-- Exact port of HOL `sh_bd_eq_shapes_def` (`panStaticScript.sml:259-271`):
      whether two shaped basednesses have the same shape. -/
  @[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_eq_shapes_def"]
  def shBdEqShapes : ShapedBasedHOL → ShapedBasedHOL → Bool
    | .wordB _, .wordB _ => true
    | .structB sbs, .structB sbs' => shBdEqShapesList sbs sbs'
    | .namedB nm _, .namedB nm' _ => nm == nm'
    | _, _ => false
  def shBdEqShapesList : List ShapedBasedHOL → List ShapedBasedHOL → Bool
    | [], [] => true
    | _ :: _, [] => false
    | [], _ :: _ => false
    | sb :: sbs, sb' :: sbs' => shBdEqShapes sb sb' && shBdEqShapesList sbs sbs'
end

/-- Exact port of HOL `index_sh_bd_def` (`panStaticScript.sml:274-278`): look up
    the shaped basedness at a struct index (`LLOOKUP`). -/
@[hol "cakeml/pancake/panStaticScript.sml" "index_sh_bd_def"]
def indexShBd (i : Nat) : ShapedBasedHOL → Option ShapedBasedHOL
  | .wordB _ => none
  | .structB sbs => llookup sbs i
  | .namedB _ _ => none

/-- Exact port of HOL `field_sh_bd_def` (`panStaticScript.sml:281-285`): look up
    the shaped basedness at a struct field (`ALOOKUP`). -/
@[hol "cakeml/pancake/panStaticScript.sml" "field_sh_bd_def"]
noncomputable def fieldShBd (fld : MlS) : ShapedBasedHOL → Option ShapedBasedHOL
  | .wordB _ => none
  | .structB _ => none
  | .namedB _ flds => holALookup flds fld

/-- Exact port of HOL `based_merge_def` (`panStaticScript.sml:288-298`): merge
    two basednesses according to HOL's priority order. -/
@[hol "cakeml/pancake/panStaticScript.sml" "based_merge_def"]
def basedMerge (x y : BasedHOL) : BasedHOL :=
  match x, y with
  | .based, _ => .based
  | _, .based => .based
  | .notTrusted, _ => .notTrusted
  | _, .notTrusted => .notTrusted
  | .trusted, _ => .trusted
  | _, .trusted => .trusted
  | .notBased, .notBased => .notBased

/-- Exact port of HOL `sh_bd_branch_def` (`panStaticScript.sml:301-303`):
    comparison for combining basedness between `If`/`While` branches. -/
@[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_branch_def"]
noncomputable def shBdBranch (x y : ShapedBasedHOL) : ShapedBasedHOL :=
  open Classical in
  if x = y then x else shBdFromBd .notTrusted x

/-- Exact port of HOL `sh_bd_to_str_def` (`panStaticScript.sml:342-350`): the
    `mlstring` rendering of a shaped basedness. -/
@[hol "cakeml/pancake/panStaticScript.sml" "sh_bd_to_str_def"]
def shBdToStr : ShapedBasedHOL → MlS
  | .wordB _ => ofString "1"
  | .structB [] => ofString "{}"
  | .structB (head :: tail) =>
      concat (ofString "{" :: shBdToStr head ::
        (tail.map (fun sb => strcat (ofString ",") (shBdToStr sb))) ++
        [ofString "}"])
  | .namedB name _ => name

/-! ### `last_stmt` and `reachable` helpers (`panStaticScript.sml:359-417`) -/

/-- Exact port of HOL `last_to_str_def` (`panStaticScript.sml:359-369`): the
    `mlstring` rendering of a statement exit-ness. -/
@[hol "cakeml/pancake/panStaticScript.sml" "last_to_str_def"]
def lastToStr : LastStmtHOL → MlS
  | .retLast => ofString "return"
  | .raiseLast => ofString "raise"
  | .tailLast => ofString "tail call"
  | .breakLast => ofString "break"
  | .contLast => ofString "continue"
  | .condExitLast => ofString "exiting conditional"
  | _ => ofString ""

/-- Exact port of HOL `next_is_reachable_def` (`panStaticScript.sml:376-381`):
    the next reachability state for a prog sequence. -/
@[hol "cakeml/pancake/panStaticScript.sml" "next_is_reachable_def"]
def nextIsReachable (r : ReachableHOL) (x : LastStmtHOL) : ReachableHOL :=
  match r with
  | .isReach => if ¬(x = .invisLast ∨ x = .otherLast) then .warnReach else .isReach
  | r => r

/-- Exact port of HOL `next_now_unreachable_def` (`panStaticScript.sml:384-386`):
    whether reachability has decreased. -/
@[hol "cakeml/pancake/panStaticScript.sml" "next_now_unreachable_def"]
def nextNowUnreachable (r r' : ReachableHOL) : Bool :=
  (r == .isReach) && (r' != .isReach)

/-- Exact port of HOL `reached_warnable_def` (`panStaticScript.sml:393-403`):
    a `Seq`/`Tick`/`Annot` statement is invisible for this check; any other
    statement reached while a warning is pending reports the pending exit-ness
    and downgrades reachability to `NotReach`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "reached_warnable_def"
  (words_as_type_indexed_bitvec)]
def reachedWarnable {width : Nat} [NeZero width] (s : ProgHOL width)
    (ctxt : ContextHOL) : Option LastStmtHOL × ContextHOL :=
  match s with
  | .seq _ _ => (none, ctxt)
  | .tick => (none, ctxt)
  | .annot _ _ => (none, ctxt)
  | _ =>
      if ctxt.isReachable = .warnReach then
        (some ctxt.last, { ctxt with isReachable := .notReach })
      else (none, ctxt)

/-- Exact port of HOL `branch_last_stmt_def` (`panStaticScript.sml:409-412`):
    exit-ness of branches from definite function/loop exit flags. -/
@[hol "cakeml/pancake/panStaticScript.sml" "branch_last_stmt_def"]
def branchLastStmt (doubleRet doubleLoopExit : Bool) : LastStmtHOL :=
  if doubleRet || doubleLoopExit then .condExitLast else .otherLast

/-- Exact port of HOL `seq_last_stmt_def` (`panStaticScript.sml:415-417`):
    exit-ness of `Seq`'d progs, ignoring invisible exit-ness. -/
@[hol "cakeml/pancake/panStaticScript.sml" "seq_last_stmt_def"]
def seqLastStmt (x y : LastStmtHOL) : LastStmtHOL :=
  if y == .invisLast then x else y

/-! ### Local-variable delta combinators (`panStaticScript.sml:311-339`) -/

/-- Exact port of HOL `branch_loc_inf_def` (`panStaticScript.sml:311-336`): merge
the local-variable deltas of two branches.  A key present in only one branch
is branched against the context's stored basedness (or demoted to `NotTrusted`
when the variable is not in the context); a key in both is branched between
the two.  HOL's `mapWithKey` is `Mlmap.mapWithKey`, `member`/`lookup` the
reviewed `Mlmap` wrappers and `unionWith` the reviewed `Mlmap.unionWith`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "branch_loc_inf_def"]
noncomputable def branchLocInf (vctxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL)
    (x y : Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL) :
    Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL :=
  let x' := Flapjack.Basis.Pure.Mlmap.mapWithKey (fun k v =>
    { v with vshBd :=
        if !(Flapjack.Basis.Pure.Mlmap.member k y) then
          match Flapjack.Basis.Pure.Mlmap.lookup vctxt k with
          | some v' => shBdBranch v.vshBd v'.vshBd
          | none => shBdFromBd .notTrusted v.vshBd
        else v.vshBd }) x
  let y' := Flapjack.Basis.Pure.Mlmap.mapWithKey (fun k v =>
    { v with vshBd :=
        if !(Flapjack.Basis.Pure.Mlmap.member k x) then
          match Flapjack.Basis.Pure.Mlmap.lookup vctxt k with
          | some v' => shBdBranch v.vshBd v'.vshBd
          | none => shBdFromBd .notTrusted v.vshBd
        else v.vshBd }) y
  Flapjack.Basis.Pure.Mlmap.unionWith
    (fun vx vy => { vx with vshBd := shBdBranch vx.vshBd vy.vshBd }) x' y'

/-- Exact port of HOL `seq_loc_inf_def` (`panStaticScript.sml:337-339`):
`seq_loc_inf x y = union y x`, so the second delta's bindings win. -/
@[hol "cakeml/pancake/panStaticScript.sml" "seq_loc_inf_def"]
def seqLocInf (x y : Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL) :
    Flapjack.Basis.Pure.Mlmap.Mlmap MlS LocalInfoHOL :=
  Flapjack.Basis.Pure.Mlmap.union y x

/-! ### Error message helpers (`panStaticScript.sml:423-572`) -/

/-- Exact port of HOL `get_scope_desc_def` (`panStaticScript.sml:423-436`): the
    description of the current scope. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_scope_desc_def"]
def getScopeDesc : ScopeHOL → MlS
  | .funScope fname desc => concat [ofString "function ", fname, desc]
  | .declScope vname => concat [ofString "initialisation of global variable ", vname]
  | .stcScope sname fld =>
      concat [ofString "declaration of field ", fld,
        ofString " in named struct ", sname]
  | .topLevel => ofString "top-level declaration"

/-- Exact port of HOL `get_scope_msg_def` (`panStaticScript.sml:442-452`): the
    message for an out-of-scope identifier. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_scope_msg_def"]
def getScopeMsg (idType : ScopedIdHOL) (loc id : MlS) (scope : ScopeHOL) : MlS :=
  let idDesc :=
    match idType with
    | .var => ofString "variable "
    | .fun => ofString "function "
    | .stc => ofString "struct name "
  concat [loc, idDesc, id, ofString " is not in scope in ",
    getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `primitive_idents_def` (`panStaticScript.sml:457-459`):
    the recognised primitive identifiers used for usage hints. -/
@[hol "cakeml/pancake/panStaticScript.sml" "primitive_idents_def"]
def primitiveIdents : List MlS := [ofString "__add_with_carry__"]

/-- Exact port of HOL `add_primitive_hint_def` (`panStaticScript.sml:464-472`):
    add the built-in primitive hint when `fname` is a primitive. -/
@[hol "cakeml/pancake/panStaticScript.sml" "add_primitive_hint_def"]
def addPrimitiveHint (fname msg : MlS) : MlS :=
  if fname ∈ primitiveIdents then
    concat [msg, ofString "  note: ", fname,
      ofString " is a built-in primitive only available in ",
      ofString "declaration or assignment RHS positions\n"]
  else msg

/-- Exact port of HOL `get_redec_msg_def` (`panStaticScript.sml:478-489`): the
    message for a redefined identifier. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_redec_msg_def"]
def getRedecMsg (idType : ScopedIdHOL) (loc id : MlS) (scope : ScopeHOL) : MlS :=
  let idDesc :=
    match idType with
    | .var => ofString "variable "
    | .fun => ofString "function "
    | .stc => ofString "struct name "
  concat [loc, idDesc, id, ofString " is redeclared in ",
    getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_memop_msg_def` (`panStaticScript.sml:497-511`): the
    message for a memory-op address. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_memop_msg_def"]
def getMemopMsg (isLocal isLoad isUntrust : Bool) (loc : MlS) (scope : ScopeHOL) : MlS :=
  let memType := if isLocal then ofString "local " else ofString "shared "
  let opType := if isLoad then ofString "load " else ofString "store "
  let issue :=
    match isLocal, isUntrust with
    | false, false => ofString "is "
    | false, true => ofString "may be "
    | true, false => ofString "is not "
    | true, true => ofString "may not be "
  concat [loc, memType, opType, ofString "address ", issue,
    ofString "calculated from base in ", getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_oparg_msg_def` (`panStaticScript.sml:517-527`): the
    message for an operation's argument count. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_oparg_msg_def"]
def getOpargMsg (isExact : Bool) (nExpected nGiven : MlS) (loc op : MlS)
    (scope : ScopeHOL) : MlS :=
  let issue := if isExact then ofString " only accepts "
    else ofString " requires at least "
  concat [loc, ofString "operation ", op, issue, nExpected,
    ofString " operands, ", nGiven, ofString " provided in ",
    getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_unreach_msg_def` (`panStaticScript.sml:530-536`): the
    message for an unreachable statement. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_unreach_msg_def"]
def getUnreachMsg (loc last : MlS) (scope : ScopeHOL) : MlS :=
  concat [loc, ofString "unreachable statement(s) after ", last,
    ofString " in ", getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_rogue_msg_def` (`panStaticScript.sml:542-549`): the
    message for a loop exit outside a loop. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_rogue_msg_def"]
def getRogueMsg (isBreak : Bool) (loc : MlS) (scope : ScopeHOL) : MlS :=
  let stmt := if isBreak then ofString "break " else ofString "continue "
  concat [loc, stmt, ofString "statement outside loop in ",
    getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_non_word_msg_def` (`panStaticScript.sml:552-557`): the
    message for a non-word shape. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_non_word_msg_def"]
def getNonWordMsg (desc shStr loc : MlS) (scope : ScopeHOL) : MlS :=
  concat [loc, desc, ofString " has shape ", shStr,
    ofString " instead of a word in ", getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_shape_mismatch_msg_def` (`panStaticScript.sml:560-566`):
    the message for a declared shape mismatch. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_shape_mismatch_msg_def"]
def getShapeMismatchMsg (desc shStrActual shStrExpect loc : MlS) (scope : ScopeHOL) : MlS :=
  concat [loc, desc, ofString " has shape ", shStrActual,
    ofString " instead of declared shape ", shStrExpect,
    ofString " in ", getScopeDesc scope, ofString "\n"]

/-- Exact port of HOL `get_implementation_err_msg_def`
    (`panStaticScript.sml:568-572`): the message for an impossible checker state. -/
@[hol "cakeml/pancake/panStaticScript.sml" "get_implementation_err_msg_def"]
def getImplementationErrMsg (desc loc : MlS) (scope : ScopeHOL) : MlS :=
  concat [loc, desc, ofString " in ", getScopeDesc scope, ofString "\n",
    ofString "this should never happen. please report to a compiler developer\n"]

/-! ### Misc functions (`panStaticScript.sml:578-610`) -/

/-- Exact port of HOL `first_repeat_def` (`panStaticScript.sml:578-585`): the
    first element of a sorted list that is repeated. -/
@[hol "cakeml/pancake/panStaticScript.sml" "first_repeat_def"]
def firstRepeat : List MlS → Option MlS
  | x1 :: x2 :: rest => if x1 = x2 then some x1 else firstRepeat (x2 :: rest)
  | _ => none
termination_by xs => xs.length

/-- Exact port of HOL `binop_to_str_def` (`panStaticScript.sml:588-596`): the
    `mlstring` name of a binary operation. -/
@[hol "cakeml/pancake/panStaticScript.sml" "binop_to_str_def"]
def binopToStr : BinOp → MlS
  | .add => ofString "Add"
  | .sub => ofString "Sub"
  | .and => ofString "And"
  | .or => ofString "Or"
  | .xor => ofString "Xor"

/-- Exact port of HOL `panop_to_str_def` (`panStaticScript.sml:599-603`): the
    `mlstring` name of a Pancake operation. -/
@[hol "cakeml/pancake/panStaticScript.sml" "panop_to_str_def"]
def panopToStr : PanOp → MlS
  | .mul => ofString "Mul"

/-- Exact port of HOL `primop_to_str_def` (`panStaticScript.sml:606-610`): the
    `mlstring` name of a Pancake primitive. -/
@[hol "cakeml/pancake/panStaticScript.sml" "primop_to_str_def"]
def primopToStr : PrimOp → MlS
  | .addCarry => ofString "AddCarry"

/-! ### Monadic static-check helpers (`panStaticScript.sml:649-795`)

These are the `check_*` helpers that need neither the `context` record (whose
`locals`/`globals`/`funcs`/`exns` fields are CakeML `mlmap`s) nor a map
argument.  Their HOL bodies are written in the `errorLog` monadic syntax; Lean
writes the same `bind` chains out explicitly over `M Unit StaterrHOL α`, the
`('a, staterr) error # α list` monad with the warning type free exactly as HOL
infers it.  HOL's `if shape ≠ One` keeps its propositional form; Lean supplies
the decidability through `Classical` because the recursive `ShapeHOL` carrier
has no derived `DecidableEq`. -/

/-- Exact port of HOL `check_operands_def` (`panStaticScript.sml:660-672`):
    every operand must be a word, and the basednesses are merged left to right.
    A non-word head reports the shape error and ignores the rest. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_operands_def"]
def checkOperands {α : Type} (ctxt : ContextHOL) (opStr : MlS) :
    List ShapedBasedHOL → M BasedHOL StaterrHOL α
  | [] => ret .notBased
  | .wordB b :: sbs =>
      bind (checkOperands ctxt opStr sbs) (fun b' => ret (basedMerge b b'))
  | sb :: _ =>
      error (.shapeErr (getNonWordMsg
        (concat [ofString "operation ", opStr, ofString " operand"])
        (shBdToStr sb) ctxt.loc ctxt.scope))

/-- Exact port of HOL `check_primitive_args_def` (`panStaticScript.sml:675-687`):
    the `AddCarry` primitive takes exactly three word operands and returns a
    two-word struct whose first word carries the merged basedness.  HOL's
    `num_to_str nargs` is the tagged `numToStr`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_primitive_args_def"]
def checkPrimitiveArgs {α : Type} (ctxt : ContextHOL) :
    PrimOp → List ShapedBasedHOL → M ShapedBasedHOL StaterrHOL α
  | .addCarry, shBds =>
      let opStr := primopToStr .addCarry
      let nargs := shBds.length
      bind
        (if nargs ≠ 3 then
          error (.genErr (getOpargMsg true (ofString "3") (Flapjack.Basis.Pure.MlInt.numToStr nargs)
            ctxt.loc opStr ctxt.scope))
        else ret ())
        (fun _ =>
          bind (checkOperands ctxt opStr shBds)
            (fun b => ret (.structB [.wordB b, .wordB .notBased])))

/-- Exact port of HOL `check_func_args_def` (`panStaticScript.sml:690-714`):
    walk the declared parameters against the provided shaped basednesses,
    reporting a shape mismatch, a missing argument or extra arguments. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_func_args_def"]
def checkFuncArgs {α : Type} (ctxt : ContextHOL) (fname : MlS) :
    List (MlS × ShapeHOL) → List ShapedBasedHOL → M Unit StaterrHOL α
  | (p, s) :: ps, sb :: sbs =>
      if !(shBdHasShape s sb) then
        error (.shapeErr (getShapeMismatchMsg
          (concat [ofString "value for argument ", p,
            ofString " given to function ", fname])
          (shBdToStr sb) (shapeToStrHOL s) ctxt.loc ctxt.scope))
      else checkFuncArgs ctxt fname ps sbs
  | (p, _) :: _, [] =>
      error (.genErr (concat [ctxt.loc, ofString "argument ", p,
        ofString " for call to function ", fname,
        ofString " is missing in ", getScopeDesc ctxt.scope, ofString "\n"]))
  | [], _ :: _ =>
      error (.genErr (concat [ctxt.loc,
        ofString "extra arguments given to function ", fname,
        ofString " in ", getScopeDesc ctxt.scope, ofString "\n"]))
  | [], [] => ret ()

/-- Exact port of HOL `check_struct_fields_def` (`panStaticScript.sml:717-756`):
    walk the declared fields against the provided shaped basednesses, requiring
    exactly one value per field, checking its shape, and deleting that field's
    key from the provided list as it goes.  HOL's `FILTER` is `List.filter` and
    its `ADELKEY` the tagged `adelKey`; both need `Classical` for the `mlstring`
    equality, so the definition is `noncomputable`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_struct_fields_def"]
noncomputable def checkStructFields {α : Type} (ctxt : ContextHOL) (sname : MlS) :
    List (MlS × ShapeHOL) → List (MlS × ShapedBasedHOL) → M Unit StaterrHOL α
  | (fld, sh) :: fss, fsbs =>
      bind
        (open Classical in
          match fsbs.filter (fun p => p.1 = fld) with
          | [] =>
              error (.shapeErr (concat [ctxt.loc, ofString "missing field ", fld,
                ofString " in named struct ", sname,
                ofString " constant in ", getScopeDesc ctxt.scope, ofString "\n"]))
          | [(_, sb)] => ret sb
          | _ =>
              error (.shapeErr (concat [ctxt.loc,
                ofString "multiple values for field ", fld,
                ofString " in named struct ", sname,
                ofString " constant in ", getScopeDesc ctxt.scope, ofString "\n"])))
        (fun sb =>
          open Classical in
          if !(shBdHasShape sh sb) then
            error (.shapeErr (getShapeMismatchMsg
              (concat [ofString "value for field ", fld,
                ofString " given to named struct ", sname])
              (shBdToStr sb) (shapeToStrHOL sh) ctxt.loc ctxt.scope))
          else checkStructFields ctxt sname fss (adelKey fld fsbs))
  | [], fsb :: _ =>
      error (.genErr (concat [ctxt.loc, ofString "unexpected field ", fsb.1,
        ofString " given to named struct ", sname,
        ofString " in ", getScopeDesc ctxt.scope, ofString "\n"]))
  | [], [] => ret ()

/-- Exact port of HOL `check_fun_name_def` (`panStaticScript.sml:616-622`): look
    the function up in the context, reporting an out-of-scope error with the
    primitive hint. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_fun_name_def"]
def checkFunName {α : Type} (ctxt : ContextHOL) (fname : MlS) :
    M FuncInfoHOL StaterrHOL α :=
  match Flapjack.Basis.Pure.Mlmap.lookup ctxt.funcs fname with
  | none => error (.scopeErr (addPrimitiveHint fname
      (getScopeMsg .fun ctxt.loc fname ctxt.scope)))
  | some f => ret f

/-- Exact port of HOL `check_global_var_def` (`panStaticScript.sml:625-630`). -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_global_var_def"]
def checkGlobalVar {α : Type} (ctxt : ContextHOL) (vname : MlS) :
    M GlobalInfoHOL StaterrHOL α :=
  match Flapjack.Basis.Pure.Mlmap.lookup ctxt.globals vname with
  | none => error (.scopeErr (getScopeMsg .var ctxt.loc vname ctxt.scope))
  | some v => ret v

/-- Exact port of HOL `check_local_var_def` (`panStaticScript.sml:633-638`). -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_local_var_def"]
def checkLocalVar {α : Type} (ctxt : ContextHOL) (vname : MlS) :
    M LocalInfoHOL StaterrHOL α :=
  match Flapjack.Basis.Pure.Mlmap.lookup ctxt.locals vname with
  | none => error (.scopeErr (getScopeMsg .var ctxt.loc vname ctxt.scope))
  | some v => ret v

/-- Exact port of HOL `check_redec_var_def` (`panStaticScript.sml:641-646`): a
    variable declared neither locally nor globally passes silently; otherwise a
    redeclaration warning is logged.  HOL's capture has the *error* type free
    and the warning type fixed at `staterr`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_redec_var_def"]
def checkRedecVar {α : Type} (ctxt : ContextHOL) (vname : MlS) :
    M Unit α StaterrHOL :=
  match Flapjack.Basis.Pure.Mlmap.lookup ctxt.locals vname,
      Flapjack.Basis.Pure.Mlmap.lookup ctxt.globals vname with
  | none, none => ret ()
  | _, _ => log (.warningErr (getRedecMsg .var ctxt.loc vname ctxt.scope))

/-- Exact port of HOL `check_export_params_def` (`panStaticScript.sml:649-657`):
    reject every non-word exported parameter. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_export_params_def"]
noncomputable def checkExportParams {α : Type} (loc : MlS) (scope : ScopeHOL) :
    List (MlS × ShapeHOL) → M Unit StaterrHOL α
  | [] => ret ()
  | (vname, shape) :: ps =>
      open Classical in
      if shape ≠ .one then
        error (.shapeErr (getNonWordMsg
          (concat [ofString "exported function parameter ", vname])
          (shapeToStrHOL shape) loc scope))
      else checkExportParams loc scope ps

mutual
  /-- Exact port of HOL `check_shape_def` (`panStaticScript.sml:759-773`): every
      named struct in a shape must be in scope. -/
  @[hol "cakeml/pancake/panStaticScript.sml" "check_shape_def"]
  noncomputable def checkShape {κ α : Type} (sctxt : List (MlS × κ)) (loc : MlS)
      (scope : ScopeHOL) : ShapeHOL → M Unit StaterrHOL α
    | .one => ret ()
    | .comb shs => checkShapes sctxt loc scope shs
    | .named nm =>
        match holALookup sctxt nm with
        | some _ => ret ()
        | none => error (.scopeErr (getScopeMsg .stc loc nm scope))
  noncomputable def checkShapes {κ α : Type} (sctxt : List (MlS × κ)) (loc : MlS)
      (scope : ScopeHOL) : List ShapeHOL → M Unit StaterrHOL α
    | [] => ret ()
    | sh :: shs =>
        bind (checkShape sctxt loc scope sh) (fun _ => checkShapes sctxt loc scope shs)
end

/-- Exact port of HOL `check_id_shapes_def` (`panStaticScript.sml:776-795`):
    check each `(identifier, shape)` pair under the scope refined for a function
    parameter or a struct field.  HOL's third `case` arm binds `s` but reports
    the original `scope`, which Lean keeps. -/
@[hol "cakeml/pancake/panStaticScript.sml" "check_id_shapes_def"]
noncomputable def checkIdShapes {κ α : Type} (sctxt : List (MlS × κ)) (loc : MlS)
    (scope : ScopeHOL) : List (MlS × ShapeHOL) → M Unit StaterrHOL α
  | [] => ret ()
  | (id, shape) :: ids =>
      bind
        (match scope with
          | .funScope fname _ =>
              ret (.funScope fname (concat [ofString " parameter ", id]))
          | .stcScope sname _ => ret (.stcScope sname id)
          | _ => error (.genErr (getImplementationErrMsg
              (ofString "parameter or field found in unexpected scope") loc scope)))
        (fun scope' =>
          bind (checkShape sctxt loc scope' shape)
            (fun _ => checkIdShapes sctxt loc scope ids))

/-! ### The main static checking functions -/

/-- Exact port of HOL `static_check_names_def` (`panStaticScript.sml:1945-1973`):
    collect every `Name` declaration into the struct context, rejecting a
    redeclaration, a repeated field name (HOL's `first_repeat` over the sorted
    field names), and ill-shaped field shapes.  HOL's `sort mlstring_lt` is the
    tagged `Flapjack.Basis.Pure.MlList.sort` and `size_of_sh_with_ctxt` the
    tagged `sizeOfShapeWithContextHOL`; the warning type is free. -/
@[hol "cakeml/pancake/panStaticScript.sml" "static_check_names_def"]
noncomputable def staticCheckNames {α : Type} {width : Nat} [NeZero width]
    (sctxt : List (MlS × StructInfoHOLExact)) :
    List (DeclHOL width) → M (List (MlS × StructInfoHOLExact)) StaterrHOL α
  | [] => ret sctxt
  | .name name flds :: decls =>
      bind
        (match holALookup sctxt name with
          | some _ => error (.scopeErr (getRedecMsg .stc (ofString "") name .topLevel))
          | none => ret ())
        (fun _ =>
          bind
            (match firstRepeat
                (Flapjack.Basis.Pure.MlList.sort
                  Flapjack.Basis.Pure.MlString.Order.mlstringLt (flds.map Prod.fst)) with
              | some fld =>
                  error (.scopeErr (concat [ofString "field ", fld,
                    ofString " is redeclared in struct name ", name, ofString "\n"]))
              | none => ret ())
            (fun _ =>
              bind
                (checkIdShapes sctxt (ofString "") (.stcScope name (ofString "")) flds)
                (fun _ =>
                  let info : StructInfoHOLExact :=
                    { fields := flds
                      size := sizeOfShapeWithContextHOL sctxt (.comb (flds.map Prod.snd)) }
                  staticCheckNames ((name, info) :: sctxt) decls)))
  | _ :: decls => staticCheckNames sctxt decls

/-! ### The expression checker -/

/-- `sizeOf` never exceeds the size of the list it is taken from: the second
    projection of `List.unzip` is `List.map Prod.snd`, which loses the first
    components.  Used only to discharge `staticCheckExp`'s termination goal for
    the `NStruct` clause, where HOL's `UNZIP eflds` extracts the field
    expressions. -/
theorem sizeOf_map_snd_le {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β)) :
    sizeOf (l.map Prod.snd) ≤ sizeOf l := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.map_cons]
    simp
    omega

/-- The same bound stated for `List.unzip`, whose second projection is the
    mapped list above. -/
theorem sizeOf_unzip_snd_le {α β : Type} [SizeOf α] [SizeOf β] (l : List (α × β)) :
    sizeOf l.unzip.2 ≤ sizeOf l := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    have h := sizeOf_map_snd_le rest
    simp only [List.unzip_cons]
    simp
    omega

/-! The expression checker: HOL's `static_check_exp_def` and
`static_check_exps_def`, mutually recursive on `exp_size`/`list_size exp_size`
(rendered by `sizeOf`).  Every clause is HOL's: `Const`/`BaseAddr`/`TopAddr`
are `WordB NotBased`, `BytesInWord` likewise, the two `Var` forms look the
local/global up and convert the stored shape, `RStruct` collects the field
shapes, `RField`/`NField` project a field, `NStruct` checks the declared fields
through `checkStructFields`, the three loads warn on a `NotBased`/`NotTrusted`
address and return a `Trusted` word, `Op`/`Panop` check the arity (exactly two
for `Sub`/`Mul`, at least two otherwise) and the operand shapes, `Cmp` compares
the two shapes, and `Shift` returns the second operand's info.  HOL's
`UNZIP`/`ZIP` are `List.unzip`/`List.zip`, written as two `let`s on
`unzip.1`/`unzip.2` so the termination measure sees the recursive argument. -/

mutual
  /-- Exact port of HOL `static_check_exp_def` (`panStaticScript.sml:806-1042`). -/
  @[hol "cakeml/pancake/panStaticScript.sml" "static_check_exp_def"]
  noncomputable def staticCheckExp {width : Nat} [NeZero width] (ctxt : ContextHOL) :
      ExpHOL width → M ExpReturnHOL StaterrHOL StaterrHOL
    | .const _ => ret { shBd := .wordB .notBased }
    | .var .local vname =>
        bind (checkLocalVar ctxt vname) (fun vinf => ret { shBd := vinf.vshBd })
    | .var .global vname =>
        bind (checkGlobalVar ctxt vname) (fun vinf =>
          match shBdFromSh ctxt.structs .trusted vinf.vshape with
          | some sb => ret { shBd := sb }
          | none => error (.scopeErr (getImplementationErrMsg
              (ofString "static analysis failed to convert in-scope shape")
              ctxt.loc ctxt.scope)))
    | .rstruct exps =>
        bind (staticCheckExps ctxt exps) (fun esret => ret { shBd := .structB esret.shBds })
    | .rfield index exp =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          match indexShBd index eret.shBd with
          | none => error (.shapeErr (concat [ctxt.loc, ofString "expression shape ",
              shBdToStr eret.shBd, ofString " has no field at index ",
              Flapjack.Basis.Pure.MlInt.numToStr index, ofString " in ",
              getScopeDesc ctxt.scope, ofString "\n"]))
          | some sb => ret { shBd := sb })
    | .nstruct name eflds =>
        bind
          (match holALookup ctxt.structs name with
            | some info => ret info
            | none => error (.scopeErr (getScopeMsg .stc ctxt.loc name ctxt.scope)))
          (fun sinfo =>
            let fieldNames := eflds.unzip.1
            let fieldExps := eflds.unzip.2
            bind (staticCheckExps ctxt fieldExps) (fun esret =>
              let fieldSbs := fieldNames.zip esret.shBds
              bind (checkStructFields ctxt name sinfo.fields fieldSbs) (fun _ =>
                ret { shBd := .namedB name fieldSbs })))
    | .nfield field exp =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          match fieldShBd field eret.shBd with
          | none => error (.shapeErr (concat [ctxt.loc, ofString "expression shape ",
              shBdToStr eret.shBd, ofString " has no field ", field,
              ofString " in ", getScopeDesc ctxt.scope, ofString "\n"]))
          | some sb => ret { shBd := sb })
    | .load shape addr =>
        bind (checkShape ctxt.structs ctxt.loc ctxt.scope shape) (fun _ =>
          bind (staticCheckExp ctxt addr) (fun aret =>
            bind
              (match aret.shBd with
                | .structB _ => error (.shapeErr (getNonWordMsg
                    (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
                | .namedB _ _ => error (.shapeErr (getNonWordMsg
                    (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
                | .wordB .notBased => log (.warningErr
                    (getMemopMsg true true false ctxt.loc ctxt.scope))
                | .wordB .notTrusted => log (.warningErr
                    (getMemopMsg true true true ctxt.loc ctxt.scope))
                | _ => ret ())
              (fun _ =>
                match shBdFromSh ctxt.structs .trusted shape with
                | some sb => ret { shBd := sb }
                | none => error (.scopeErr (getImplementationErrMsg
                    (ofString "static analysis failed to convert in-scope shape")
                    ctxt.loc ctxt.scope)))))
    | .load32 addr =>
        bind (staticCheckExp ctxt addr) (fun aret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .notBased => log (.warningErr
                  (getMemopMsg true true false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg true true true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ => ret { shBd := .wordB .trusted }))
    | .loadByte addr =>
        bind (staticCheckExp ctxt addr) (fun aret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .notBased => log (.warningErr
                  (getMemopMsg true true false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg true true true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ => ret { shBd := .wordB .trusted }))
    | .op bop exps =>
        let opStr := binopToStr bop
        let nargs := exps.length
        bind
          (match bop with
            | .sub =>
                if nargs ≠ 2 then error (.genErr (getOpargMsg true (ofString "2")
                  (Flapjack.Basis.Pure.MlInt.numToStr nargs) ctxt.loc opStr ctxt.scope))
                else ret ()
            | _ =>
                if nargs < 2 then error (.genErr (getOpargMsg false (ofString "2")
                  (Flapjack.Basis.Pure.MlInt.numToStr nargs) ctxt.loc opStr ctxt.scope))
                else ret ())
          (fun _ =>
            bind (staticCheckExps ctxt exps) (fun esret =>
              bind (checkOperands ctxt opStr esret.shBds) (fun b =>
                ret { shBd := .wordB b })))
    | .panop pop exps =>
        let opStr := panopToStr pop
        let nargs := exps.length
        bind
          (if nargs ≠ 2 then error (.genErr (getOpargMsg true (ofString "2")
            (Flapjack.Basis.Pure.MlInt.numToStr nargs) ctxt.loc opStr ctxt.scope))
          else ret ())
          (fun _ =>
            bind (staticCheckExps ctxt exps) (fun esret =>
              bind (checkOperands ctxt opStr esret.shBds) (fun b =>
                ret { shBd := .wordB b })))
    | .cmp _ left right =>
        bind (staticCheckExp ctxt left) (fun eret1 =>
          bind (staticCheckExp ctxt right) (fun eret2 =>
            bind
              (if !(shBdEqShapes eret1.shBd eret2.shBd) then
                error (.shapeErr (concat [ctxt.loc,
                  ofString "comparison given operands of different shapes in ",
                  getScopeDesc ctxt.scope, ofString "\n"]))
              else ret ())
              (fun _ => ret { shBd := .wordB .notBased })))
    | .shift _ left right =>
        bind (staticCheckExp ctxt left) (fun eret1 =>
          bind (staticCheckExp ctxt right) (fun eret2 =>
            bind
              (if !(shBdHasShape .one eret1.shBd) then
                error (.shapeErr (getNonWordMsg (ofString "shifted expression")
                  (shBdToStr eret1.shBd) ctxt.loc ctxt.scope))
              else if !(shBdHasShape .one eret2.shBd) then
                error (.shapeErr (getNonWordMsg (ofString "shift expression")
                  (shBdToStr eret2.shBd) ctxt.loc ctxt.scope))
              else ret ())
              (fun _ => ret eret2)))
    | .baseAddr => ret { shBd := .wordB .based }
    | .topAddr => ret { shBd := .wordB .based }
    | .bytesInWord => ret { shBd := .wordB .notBased }
  termination_by e => sizeOf e
  decreasing_by
    all_goals simp_wf
    any_goals omega
    any_goals
      have h : sizeOf (List.map Prod.snd eflds) ≤ sizeOf eflds :=
        sizeOf_map_snd_le eflds
      omega

  /-- HOL's `static_check_exps` half of the mutual `static_check_exp_def`
      (`panStaticScript.sml:1032-1042`): check every expression in order and
      collect the shaped basednesses.  HOL declares both functions under the
      single name `static_check_exp_def`, so this half carries no `@[hol]`
      reference and is documented in `staticCheckExp`'s manifest row. -/
  noncomputable def staticCheckExps {width : Nat} [NeZero width] (ctxt : ContextHOL) :
      List (ExpHOL width) → M ExpsReturnHOL StaterrHOL StaterrHOL
    | [] => ret { shBds := [] }
    | exp :: exps =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind (staticCheckExps ctxt exps) (fun esret =>
            ret { shBds := eret.shBd :: esret.shBds }))
  termination_by es => sizeOf es
end

/-! ### The declaration checker -/

/-- Exact port of HOL `static_check_decls_def` (`panStaticScript.sml:1820-1939`):
    walk the declarations building the function, global and exception contexts.
    `Name` declarations are skipped (already collected by `static_check_names`),
    a `Decl` builds a top-level `ContextHOL` over empty `locals`/`funcs`,
    rejects a redeclaration, checks the shape and the initialisation
    expression, and inserts the global's shape; an `ExnDecl` rejects a
    redeclaration and inserts the shape; a `Function` rejects a redeclaration,
    then for `main` rejects arguments/export/non-word return, and for other
    functions rejects repeated parameter names, and for exported ones the
    arity over 4, the parameter shapes and a non-word return, while unexported
    ones get their parameter and return shapes checked plus the 32-word size
    bound.  HOL's `empty mlstring$compare` is the reviewed
    `Mlmap.empty MlString.Order.compare`, `insert`/`member` are the reviewed
    `Mlmap` wrappers, `sort mlstring_lt` the tagged `MlList.sort`, and
    `size_of_sh_with_ctxt` the tagged `sizeOfShapeWithContextHOL`.  The warning
    type is fixed at `staterr`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "static_check_decls_def"]
noncomputable def staticCheckDecls {width : Nat} [NeZero width]
    (fctxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS FuncInfoHOL)
    (gctxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS GlobalInfoHOL)
    (sctxt : List (MlS × StructInfoHOLExact))
    (ectxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS ShapeHOL) :
    List (DeclHOL width) →
      M (Flapjack.Basis.Pure.Mlmap.Mlmap MlS FuncInfoHOL ×
         Flapjack.Basis.Pure.Mlmap.Mlmap MlS GlobalInfoHOL ×
         Flapjack.Basis.Pure.Mlmap.Mlmap MlS ShapeHOL) StaterrHOL StaterrHOL
  | [] => ret (fctxt, gctxt, ectxt)
  | .name _ _ :: decls => staticCheckDecls fctxt gctxt sctxt ectxt decls
  | .decl shape vname exp :: decls =>
      let ctxt : ContextHOL :=
        { locals := Flapjack.Basis.Pure.Mlmap.empty Flapjack.Basis.Pure.MlString.Order.compare
          globals := gctxt
          exns := ectxt
          funcs := Flapjack.Basis.Pure.Mlmap.empty Flapjack.Basis.Pure.MlString.Order.compare
          structs := sctxt
          scope := .declScope vname
          inLoop := false
          isReachable := .isReach
          last := .invisLast
          loc := ofString "" }
      bind (checkRedecVar { ctxt with scope := .topLevel } vname) (fun _ =>
        bind (checkShape sctxt (ofString "") ctxt.scope shape) (fun _ =>
          bind (staticCheckExp ctxt exp) (fun eret =>
            bind
              (if !(shBdHasShape shape eret.shBd) then
                error (.shapeErr (getShapeMismatchMsg
                  (concat [ofString "expression to initialise global variable ", vname])
                  (shBdToStr eret.shBd) (shapeToStrHOL shape) (ofString "") ctxt.scope))
              else ret ())
              (fun _ =>
                staticCheckDecls fctxt
                  (Flapjack.Basis.Pure.Mlmap.insert gctxt vname { vshape := shape })
                  sctxt ectxt decls))))
  | .exnDecl eid sh :: decls =>
      bind
        (if Flapjack.Basis.Pure.Mlmap.member eid ectxt then
          error (.scopeErr (concat [ofString "exception ", eid,
            ofString " is redeclared\n"]))
        else ret ())
        (fun _ =>
          staticCheckDecls fctxt gctxt sctxt
            (Flapjack.Basis.Pure.Mlmap.insert ectxt eid sh) decls)
  | .function fi :: decls =>
      bind
        (if Flapjack.Basis.Pure.Mlmap.member fi.name fctxt then
          error (.scopeErr (getRedecMsg .fun (ofString "") fi.name .topLevel))
        else ret ())
        (fun _ =>
          bind
            (if fi.name = ofString "main" then
              bind
                (if fi.params.length > 0 then
                  error (.genErr (ofString "main function has arguments\n"))
                else ret ())
                (fun _ =>
                  bind
                    (if fi.exported then
                      error (.genErr (ofString "main function is exported\n"))
                    else ret ())
                    (fun _ =>
                      open Classical in
                      if ¬(fi.returnShape = .one) then
                        error (.shapeErr (getNonWordMsg (ofString "main function return")
                          (shapeToStrHOL fi.returnShape) (ofString "")
                          (.funScope fi.name (ofString ""))))
                      else ret ()))
            else
              bind
                (match firstRepeat (Flapjack.Basis.Pure.MlList.sort
                    Flapjack.Basis.Pure.MlString.Order.mlstringLt
                    (fi.params.map Prod.fst)) with
                  | some pname =>
                      error (.scopeErr (concat [ofString "parameter ", pname,
                        ofString " is redeclared in function ", fi.name, ofString "\n"]))
                  | none => ret ())
                (fun _ =>
                  if fi.exported then
                    bind
                      (if fi.params.length > 4 then
                        error (.genErr (concat [ofString "exported function ", fi.name,
                          ofString " has more than 4 arguments\n"]))
                      else ret ())
                      (fun _ =>
                        bind (checkExportParams (ofString "")
                            (.funScope fi.name (ofString "")) fi.params) (fun _ =>
                          open Classical in
                          if ¬(fi.returnShape = .one) then
                            error (.shapeErr (getNonWordMsg
                              (ofString "exported function return")
                              (shapeToStrHOL fi.returnShape) (ofString "")
                              (.funScope fi.name (ofString ""))))
                          else ret ()))
                  else
                    bind
                      (checkIdShapes sctxt (ofString "")
                        (.funScope fi.name (ofString "")) fi.params)
                      (fun _ =>
                        bind (checkShape sctxt (ofString "")
                            (.funScope fi.name (ofString " return")) fi.returnShape)
                          (fun _ =>
                            if sizeOfShapeWithContextHOL sctxt fi.returnShape > 32 then
                              error (.shapeErr (concat [ofString "function ", fi.name,
                                ofString " returns a shape bigger than 32 words\n"]))
                            else ret ()))))
            (fun _ =>
              staticCheckDecls
                (Flapjack.Basis.Pure.Mlmap.insert fctxt fi.name
                  { retShape := fi.returnShape, params := fi.params })
                gctxt sctxt ectxt decls))

end Flapjack.Pancake.PanStaticHOL
