module

public import Flapjack.AltSemantics.SmallStep
public import Flapjack.SemanticPrimitivesHOL.PatternMatch
public import Flapjack.SemanticPrimitivesHOL.Operations
public import Flapjack.SemanticPrimitivesHOL.Conversions
public import Flapjack.SemanticPrimitivesHOL.NumericConversion
public import Flapjack.SemanticPrimitivesHOL.Arithmetic
public import Flapjack.SemanticPrimitivesHOL.Primitives
public import Flapjack.SemanticPrimitivesHOL.Thunk
public import Flapjack.SemanticPrimitivesHOL.Array
public import Flapjack.SemanticPrimitivesHOL.Control
public import Flapjack.SemanticPrimitivesHOL.Test
public import Flapjack.SemanticPrimitivesHOL.EvalState
public import Flapjack.FfiHOL
public import Flapjack.Misc.DivItree
public import Flapjack.Misc.Option
public import Flapjack.Misc.Location
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints

@[expose] public section

/-!
# `itree_semanticsScript`: the itree-based CakeML semantics

Counterpart of `cakeml/semantics/alt_semantics/itree_semanticsScript.sml`.
The itree carrier is `HolDivItree` from `Flapjack.Misc.DivItree`, the reviewed
path-function rendering of HOL `itreeScript$itree`.  The definitions below
follow the original clauses in order; `safe_itree` is rendered as the greatest
fixed point of its monotone rule functional, as for the `itreeTau` coinductive
relations.
-/

namespace Flapjack.AltSemantics

open Flapjack Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Basis.Pure.MlString Flapjack.Misc.Location

/-- HOL's inline event tuple `ffiname # word8 list # word8 list`; this
    abbreviation is Flapjack infrastructure and has no standalone HOL name. -/
abbrev FfiEvent := HolFfiName × List (BitVec 8) × List (BitVec 8)

/-- HOL `Datatype app_result = Rval v | Rraise v`
    (`itree_semanticsScript.sml:13`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "app_result" 13]
inductive AppResult where
  | rval : Value → AppResult
  | rraise : Value → AppResult

/-- HOL `thunk_op_def` (`itree_semanticsScript.sml:18-31`): allocation and
    update of thunks over the source store, returning the store and an
    `app_result`. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "thunk_op_def" 18]
def thunkOpStore (s : Store Value) (thOp : ThunkOp) (vs : List Value) :
    Option (Store Value × AppResult) :=
  match thOp, vs with
  | .allocThunk mode, [value] =>
      if badThunkUpdate mode value s then none else
        let (s', n) := storeAlloc (.thunk mode value) s
        some (s', .rval (.loc false n))
  | .updateThunk mode, [.loc false lnum, value] =>
      if badThunkUpdate mode value s then none else
        match storeAssign lnum (.thunk mode value) s with
        | some s' => some (s', .rval (.conv none []))
        | none => none
  | _, _ => none

/-- Flapjack helper for `do_app_def`: safe and unsafe bounds failures map to
    `Rraise sub_exn_v` and `none` respectively. -/
def appBoundsFailure (s : Store Value) (isUnsafe : Bool) :
    Option (Store Value × AppResult) :=
  if isUnsafe then none else some (s, .rraise subExnV)

/-- Flapjack helper for the indexed read clauses of `do_app_def`. -/
def appReadIndexed {α : Type} (s : Store Value) (isUnsafe : Bool)
    (items : List α) (index : Int) (toValue : α → Value) :
    Option (Store Value × AppResult) :=
  if index < 0 then appBoundsFailure s isUnsafe else
  match items[index.toNat]? with
  | none => appBoundsFailure s isUnsafe
  | some value => some (s, .rval (toValue value))

/-- Flapjack helper for the indexed update clauses of `do_app_def`. -/
def appUpdateIndexed {α : Type} (s : Store Value) (isUnsafe : Bool)
    (address : Nat) (items : List α) (index : Int) (value : α)
    (asStore : List α → StoreValue Value) :
    Option (Store Value × AppResult) :=
  if index < 0 || items.length ≤ index.toNat then
    appBoundsFailure s isUnsafe
  else
    match storeAssign address (asStore (items.set index.toNat value)) s with
    | none => none
    | some store => some (store, .rval (.conv none []))

/-- HOL `do_app_def` (`itree_semanticsScript.sml:33-351`): source primitive
    application over the source store, with `Rval`/`Rraise` results. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "do_app_def" 33]
noncomputable def doAppStore (s : Store Value) (op : Op) (vs : List Value) :
    Option (Store Value × AppResult) :=
  match op, vs with
  | .listAppend, [x1, x2] =>
      match valueToList x1, valueToList x2 with
      | some xs, some ys => some (s, .rval (listToValue (xs ++ ys)))
      | _, _ => none
  | .shift .w8 shift amount, [.litv (.word8 word)] =>
      some (s, .rval (.litv (.word8 (shift8Lookup shift word amount))))
  | .shift .w64 shift amount, [.litv (.word64 word)] =>
      some (s, .rval (.litv (.word64 (shift64Lookup shift word amount))))
  | .equality, [v1, v2] =>
      match doEq v1 v2 with
      | .typeError => none
      | .val b => some (s, .rval (boolValue b))
  | .arith action typ, values =>
      if values.all (checkType typ) then
        match doArith action typ values with
        | some (.inr result) => some (s, .rval result)
        | some (.inl exception) => some (s, .rraise exception)
        | none => none
      else none
  | .fromTo ty1 ty2, [v] =>
      if checkType ty1 v then
        match doConversion v ty1 ty2 with
        | some (.inr result) => some (s, .rval result)
        | some (.inl exception) => some (s, .rraise exception)
        | none => none
      else none
  | .test test typ, [v1, v2] =>
      match doTest test typ v1 v2 with
      | .typeError => none
      | .val b => some (s, .rval (boolValue b))
  | .opassign, [.loc _ lnum, v] =>
      match storeAssign lnum (.refv v) s with
      | some s' => some (s', .rval (.conv none []))
      | none => none
  | .opref, [v] =>
      let (s', n) := storeAlloc (.refv v) s
      some (s', .rval (.loc true n))
  | .opderef, [.loc _ n] =>
      match storeLookup n s with
      | some (.refv v) => some (s, .rval v)
      | _ => none
  | .aw8alloc, [.litv (.intLit n), .litv (.word8 w)] =>
      if n < 0 then some (s, .rraise subExnV) else
      let (s', lnum) := storeAlloc (.w8array (List.replicate n.toNat w)) s
      some (s', .rval (.loc true lnum))
  | .aw8sub, [.loc _ lnum, .litv (.intLit i)] =>
      match storeLookup lnum s with
      | some (.w8array ws) => appReadIndexed s false ws i (fun w => .litv (.word8 w))
      | _ => none
  | .aw8subUnsafe, [.loc _ lnum, .litv (.intLit i)] =>
      match storeLookup lnum s with
      | some (.w8array ws) => appReadIndexed s true ws i (fun w => .litv (.word8 w))
      | _ => none
  | .aw8length, [.loc _ n] =>
      match storeLookup n s with
      | some (.w8array ws) => some (s, .rval (.litv (.intLit ws.length)))
      | _ => none
  | .aw8update, [.loc _ lnum, .litv (.intLit i), .litv (.word8 w)] =>
      match storeLookup lnum s with
      | some (.w8array ws) =>
          appUpdateIndexed s false lnum ws i w StoreValue.w8array
      | _ => none
  | .aw8updateUnsafe, [.loc _ lnum, .litv (.intLit i), .litv (.word8 w)] =>
      match storeLookup lnum s with
      | some (.w8array ws) =>
          appUpdateIndexed s true lnum ws i w StoreValue.w8array
      | _ => none
  | .copyStrStr, [.litv (.strLit str), .litv (.intLit off), .litv (.intLit len)] =>
      match copyArray (str.explode, off) len none with
      | none => some (s, .rraise subExnV)
      | some cs => some (s, .rval (.litv (.strLit (.implode cs))))
  | .copyStrAw8, [.litv (.strLit str), .litv (.intLit off), .litv (.intLit len),
      .loc _ dst, .litv (.intLit dstoff)] =>
      match storeLookup dst s with
      | some (.w8array ws) =>
          match copyArray (str.explode, off) len
              (some (wordsToChars ws, dstoff)) with
          | none => some (s, .rraise subExnV)
          | some cs =>
              match storeAssign dst (.w8array (charsToWords cs)) s with
              | some s' => some (s', .rval (.conv none []))
              | none => none
      | _ => none
  | .copyAw8Str, [.loc _ src, .litv (.intLit off), .litv (.intLit len)] =>
      match storeLookup src s with
      | some (.w8array ws) =>
          match copyArray (ws, off) len none with
          | none => some (s, .rraise subExnV)
          | some result =>
              some (s, .rval (.litv (.strLit (.implode (wordsToChars result)))))
      | _ => none
  | .copyAw8Aw8, [.loc _ src, .litv (.intLit off), .litv (.intLit len),
      .loc _ dst, .litv (.intLit dstoff)] =>
      match storeLookup src s, storeLookup dst s with
      | some (.w8array ws), some (.w8array ds) =>
          match copyArray (ws, off) len (some (ds, dstoff)) with
          | none => some (s, .rraise subExnV)
          | some result =>
              match storeAssign dst (.w8array result) s with
              | some s' => some (s', .rval (.conv none []))
              | none => none
      | _, _ => none
  | .xorAw8StrUnsafe, [.loc _ dst, .litv (.strLit strArg)] =>
      match storeLookup dst s with
      | some (.w8array bs) =>
          match xorBytes strArg.explode bs with
          | none => none
          | some newBs =>
              match storeAssign dst (.w8array newBs) s with
              | none => none
              | some s' => some (s', .rval (.conv none []))
      | _ => none
  | .implode, [v] =>
      match valueToCharList v with
      | some ls => some (s, .rval (.litv (.strLit (.implode ls))))
      | none => none
  | .explode, [.litv (.strLit str)] =>
      some (s, .rval (listToValue (str.explode.map (fun c => .litv (.char c)))))
  | .strsub, [.litv (.strLit str), .litv (.intLit i)] =>
      appReadIndexed s false str.explode i (fun c => .litv (.char c))
  | .strlen, [.litv (.strLit str)] =>
      some (s, .rval (.litv (.intLit str.explode.length)))
  | .strcat, [v] =>
      match valueToList v with
      | some vs =>
          match valuesToString vs with
          | some str => some (s, .rval (.litv (.strLit str)))
          | none => none
      | none => none
  | .vfromList, [v] =>
      match valueToList v with
      | some vs => some (s, .rval (.vectorv vs))
      | none => none
  | .vsub, [.vectorv vs, .litv (.intLit i)] =>
      appReadIndexed s false vs i id
  | .vsubUnsafe, [.vectorv vs, .litv (.intLit i)] =>
      appReadIndexed s true vs i id
  | .vlength, [.vectorv vs] =>
      some (s, .rval (.litv (.intLit vs.length)))
  | .aalloc, [.litv (.intLit n), v] =>
      if n < 0 then some (s, .rraise subExnV) else
      let (s', lnum) := storeAlloc (.varray (List.replicate n.toNat v)) s
      some (s', .rval (.loc true lnum))
  | .aallocEmpty, [.conv none []] =>
      let (s', lnum) := storeAlloc (.varray []) s
      some (s', .rval (.loc true lnum))
  | .aallocFixed, values =>
      let (s', lnum) := storeAlloc (.varray values) s
      some (s', .rval (.loc true lnum))
  | .asub, [.loc _ lnum, .litv (.intLit i)] =>
      match storeLookup lnum s with
      | some (.varray vs) => appReadIndexed s false vs i id
      | _ => none
  | .asubUnsafe, [.loc _ lnum, .litv (.intLit i)] =>
      match storeLookup lnum s with
      | some (.varray vs) => appReadIndexed s true vs i id
      | _ => none
  | .alength, [.loc _ n] =>
      match storeLookup n s with
      | some (.varray ws) => some (s, .rval (.litv (.intLit ws.length)))
      | _ => none
  | .aupdate, [.loc _ lnum, .litv (.intLit i), v] =>
      match storeLookup lnum s with
      | some (.varray vs) =>
          appUpdateIndexed s false lnum vs i v StoreValue.varray
      | _ => none
  | .aupdateUnsafe, [.loc _ lnum, .litv (.intLit i), v] =>
      match storeLookup lnum s with
      | some (.varray vs) =>
          appUpdateIndexed s true lnum vs i v StoreValue.varray
      | _ => none
  | .configGC, [.litv (.intLit _), .litv (.intLit _)] =>
      some (s, .rval (.conv none []))
  | .envId, [.env _ (gen, id)] =>
      some (s, .rval (.conv none [natToValue gen, natToValue id]))
  | .envId, [.conv none [gen, id]] =>
      some (s, .rval (.conv none [gen, id]))
  | .thunkOp thOp, values => thunkOpStore s thOp values
  | _, _ => none

/-- HOL `Datatype ctxt_frame` (`itree_semanticsScript.sml:357-369`): the
    expression evaluation frames, without the smallStep unit holes. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "ctxt_frame" 357]
inductive CtxtFrame where
  | craise
  | chandle : List (Pat × AstHOL.Exp) → CtxtFrame
  | capp : Op → List Value → List AstHOL.Exp → CtxtFrame
  | cforce : Nat → CtxtFrame
  | clog : Lop → AstHOL.Exp → CtxtFrame
  | cif : AstHOL.Exp → AstHOL.Exp → CtxtFrame
  | cmatCheck : List (Pat × AstHOL.Exp) → Value → CtxtFrame
  | cmat : List (Pat × AstHOL.Exp) → Value → CtxtFrame
  | clet : Option VarN → AstHOL.Exp → CtxtFrame
  | ccon : Option (Ident ModN ConN) → List Value → List AstHOL.Exp → CtxtFrame
  | ctannot : AstT → CtxtFrame
  | clannot : Locs → CtxtFrame

/-- HOL `Type ctxt = ctxt_frame # v sem_env`
    (`itree_semanticsScript.sml:371`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "ctxt" 371]
abbrev Ctxt := CtxtFrame × SemEnv Value

/-- HOL `Type small_state` (`itree_semanticsScript.sml:373`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "small_state" 373]
abbrev SmallState := SemEnv Value × Store Value × ExpValExn × List Ctxt

/-- HOL `Datatype estep_result` (`itree_semanticsScript.sml:376-381`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "estep_result" 376]
inductive EstepResult where
  | estep : SmallState → EstepResult
  | effi : HolFfiName → List (BitVec 8) → List (BitVec 8) → Nat →
      SemEnv Value → Store Value → List Ctxt → EstepResult
  | edone
  | etypeError

/-- HOL `push_def` (`itree_semanticsScript.sml:383-385`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "push_def" 383]
def holPush (env : SemEnv Value) (s : Store Value) (e : AstHOL.Exp)
    (c : CtxtFrame) (cs : List Ctxt) : EstepResult :=
  .estep (env, s, .exp e, (c, env) :: cs)

/-- HOL `return_def` (`itree_semanticsScript.sml:387-389`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "return_def" 387]
def holReturn (env : SemEnv Value) (s : Store Value) (v : Value)
    (c : List Ctxt) : EstepResult :=
  .estep (env, s, .val v, c)

/-- HOL `application_def` (`itree_semanticsScript.sml:391-427`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "application_def" 391]
noncomputable def holApplication (op : Op) (env : SemEnv Value) (s : Store Value)
    (vs : List Value) (c : List Ctxt) : EstepResult :=
  match getOpClass op with
  | .funApp =>
      match doOpApp vs with
      | some (env', e) => .estep (env', s, .exp e, c)
      | none => .etypeError
  | .force =>
      match vs with
      | [.loc b n] =>
          match destThunk [.loc b n] s with
          | .badRef => .etypeError
          | .notThunk => .etypeError
          | .isThunk .evaluated v => holReturn env s v c
          | .isThunk .notEvaluated f =>
              holReturn env s f
                ((.capp .opapp [.conv none []] [], env) ::
                  ((.cforce n, env) :: c))
      | _ => .etypeError
  | _ =>
      match op with
      | .ffi n =>
          match vs with
          | [.litv (.strLit conf), .loc _ lnum] =>
              match storeLookup lnum s with
              | some (.w8array ws) =>
                  if n = MlString.implode [] then
                    .estep (env, s, .val (.conv none []), c)
                  else
                    .effi (.extCall n) conf.explode ws lnum env s c
              | _ => .etypeError
          | _ => .etypeError
      | _ =>
          match doAppStore s op vs with
          | some (_, .rraise v) => .estep (env, s, .exn v, c)
          | some (s', .rval v) => holReturn env s' v c
          | none => .etypeError

/-- HOL `continue_def` (`itree_semanticsScript.sml:429-481`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "continue_def" 429]
noncomputable def holContinue (s : Store Value) (v : Value) :
    List Ctxt → EstepResult
  | [] => .edone
  | (.craise, env) :: cs => .estep (env, s, .exn v, cs)
  | (.chandle _, env) :: c => holReturn env s v c
  | (.capp op vs [], env) :: c => holApplication op env s (v :: vs) c
  | (.capp op vs (e :: es), env) :: c =>
      holPush env s e (.capp op (v :: vs) es) c
  | (.cforce n, env) :: c =>
      match destThunk [v] s with
      | .badRef => .etypeError
      | .notThunk =>
          match storeAssign n (.thunk .evaluated v) s with
          | some s' => holReturn env s' v c
          | none => .etypeError
      | .isThunk _ _ => .etypeError
  | (.clog l e, env) :: c =>
      match doLog l v e with
      | some (.exp e') => .estep (env, s, .exp e', c)
      | some (.val v') => holReturn env s v' c
      | none => .etypeError
  | (.cif e1 e2, env) :: c =>
      match doIf v e1 e2 with
      | some e => .estep (env, s, .exp e, c)
      | none => .etypeError
  | (.cmatCheck pes errV, env) :: c =>
      if canPmatchAll env.c s (pes.map Prod.fst) v then
        .estep (env, s, .val v, (.cmat pes errV, env) :: c)
      else .etypeError
  | (.cmat [] errV, env) :: c => .estep (env, s, .exn errV, c)
  | (.cmat ((p, e) :: pes) errV, env) :: c =>
      if (patBindings p).Nodup then
        match pmatch env.c s p v [] with
        | .typeError => .etypeError
        | .noMatch => .estep (env, s, .val v, (.cmat pes errV, env) :: c)
        | .match env' =>
            .estep ({ env with v := nsAppend (alistToNs env') env.v },
              s, .exp e, c)
      else .etypeError
  | (.clet n e, env) :: c =>
      .estep ({ env with v := nsOptBind n v env.v }, s, .exp e, c)
  | (.ccon n vs [], env) :: c =>
      if doConCheck env.c n (vs.length + 1) then
        match buildConv env.c n (v :: vs) with
        | none => .etypeError
        | some v' => holReturn env s v' c
      else .etypeError
  | (.ccon n vs (e :: es), env) :: c =>
      if doConCheck env.c n (vs.length + 1 + 1 + es.length) then
        holPush env s e (.ccon n (v :: vs) es) c
      else .etypeError
  | (.ctannot _, env) :: c => holReturn env s v c
  | (.clannot _, env) :: c => holReturn env s v c

/-- HOL `exn_continue_def` (`itree_semanticsScript.sml:483-488`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "exn_continue_def" 483]
def holExnContinue (env : SemEnv Value) (s : Store Value) (v : Value) :
    List Ctxt → EstepResult
  | [] => .edone
  | (.chandle pes, env') :: c =>
      holReturn env s v ((.cmatCheck pes v, env') :: c)
  | _ :: c => .estep (env, s, .exn v, c)

/-- HOL `estep_def` (`itree_semanticsScript.sml:490-523`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "estep_def" 490]
noncomputable def holEstep (state : SmallState) : EstepResult :=
  match state with
  | (_, s, .val v, c) => holContinue s v c
  | (env, s, .exp (.lit l), c) => holReturn env s (.litv l) c
  | (env, s, .exp (.raise e), c) => holPush env s e .craise c
  | (env, s, .exp (.handle e pes), c) => holPush env s e (.chandle pes) c
  | (env, s, .exp (.con n es), c) =>
      if doConCheck env.c n es.length then
        match es.reverse with
        | [] =>
            match buildConv env.c n [] with
            | none => .etypeError
            | some v => holReturn env s v c
        | e :: es' => holPush env s e (.ccon n [] es') c
      else .etypeError
  | (env, s, .exp (.var n), c) =>
      match nsLookup env.v n with
      | none => .etypeError
      | some v => holReturn env s v c
  | (env, s, .exp (.fn n e), c) => holReturn env s (.closure env n e) c
  | (env, s, .exp (.app op es), c) =>
      match es.reverse with
      | [] => holApplication op env s [] c
      | e :: es' => holPush env s e (.capp op [] es') c
  | (env, s, .exp (.log l e1 e2), c) => holPush env s e1 (.clog l e2) c
  | (env, s, .exp (.if_ e1 e2 e3), c) => holPush env s e1 (.cif e2 e3) c
  | (env, s, .exp (.mat e pes), c) =>
      holPush env s e (.cmatCheck pes bindExnV) c
  | (env, s, .exp (.let_ n e1 e2), c) => holPush env s e1 (.clet n e2) c
  | (env, s, .exp (.letrec funs e), c) =>
      if ¬ (funs.map Prod.fst).Nodup then .etypeError
      else .estep ({ env with v := buildRecEnv funs env env.v }, s, .exp e, c)
  | (env, s, .exp (.tannot e t), c) => holPush env s e (.ctannot t) c
  | (env, s, .exp (.lannot e l), c) => holPush env s e (.clannot l) c
  | (env, s, .exn v, c) => holExnContinue env s v c

/-- HOL `Datatype dstate` (`itree_semanticsScript.sml:530-536`): the
    declaration state without FFI and clock fields. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dstate" 530]
structure Dstate where
  refs : Store Value
  nextTypeStamp : Nat
  nextExnStamp : Nat
  evalState : Option EvalState

/-- HOL `Datatype deval` (`itree_semanticsScript.sml:539-543`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "deval" 539]
inductive Deval where
  | decl : Dec → Deval
  | expVal : SemEnv Value → ExpValExn → List Ctxt → Locs → Pat → Deval
  | env : SemEnv Value → Deval

/-- HOL `Datatype dstep_result` (`itree_semanticsScript.sml:546-554`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dstep_result" 546]
inductive DstepResult where
  | dstep : Dstate → Deval → List DeclCtxtFrame → DstepResult
  | dtypeError
  | ddone
  | draise : Value → DstepResult
  | dffi : Dstate → HolFfiName × List (BitVec 8) × List (BitVec 8) × Nat ×
      SemEnv Value × List Ctxt → Locs → Pat → List DeclCtxtFrame → DstepResult

/-- HOL `dreturn_def` (`itree_semanticsScript.sml:556-558`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dreturn_def" 556]
def holDreturn (st : Dstate) (cs : List DeclCtxtFrame) (dev : Deval) :
    DstepResult :=
  .dstep st dev cs

/-- HOL `dpush_def` (`itree_semanticsScript.sml:560-562`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dpush_def" 560]
def holDpush (st : Dstate) (cs : List DeclCtxtFrame) (dev : Deval)
    (c : DeclCtxtFrame) : DstepResult :=
  .dstep st dev (c :: cs)

/-- HOL `dcontinue_def` (`itree_semanticsScript.sml:564-579`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dcontinue_def" 564]
def holDcontinue (env' : SemEnv Value) (st : Dstate) :
    List DeclCtxtFrame → DstepResult
  | [] => .ddone
  | .cdmod mn env [] :: cs =>
      holDreturn st cs (.env (liftDecEnv mn (extendDecEnv env' env)))
  | .cdmod mn env (d :: ds) :: cs =>
      holDpush st cs (.decl d) (.cdmod mn (extendDecEnv env' env) ds)
  | .cdlocalL lenv [] gds :: cs =>
      holDpush st cs (.env emptyDecEnv)
        (.cdlocalG (extendDecEnv env' lenv) emptyDecEnv gds)
  | .cdlocalL lenv (ld :: lds) gds :: cs =>
      holDpush st cs (.decl ld) (.cdlocalL (extendDecEnv env' lenv) lds gds)
  | .cdlocalG _lenv genv [] :: cs =>
      holDreturn st cs (.env (extendDecEnv env' genv))
  | .cdlocalG lenv genv (gd :: gds) :: cs =>
      holDpush st cs (.decl gd)
        (.cdlocalG lenv (extendDecEnv env' genv) gds)

/-- HOL `dstep_def` (`itree_semanticsScript.sml:581-632`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "dstep_def" 581]
noncomputable def holDstep (benv : SemEnv Value) (st : Dstate) (dev : Deval)
    (c : List DeclCtxtFrame) : DstepResult :=
  match dev with
  | .decl (.dlet locs p e) =>
      if (patBindings p).Nodup ∧
          everyExp (oneConCheck (collapseEnv benv c).c) e then
        holDreturn st c (.expVal (collapseEnv benv c) (.exp e) [] locs p)
      else .dtypeError
  | .decl (.dletrec _locs funs) =>
      if (funs.map Prod.fst).Nodup ∧
          funs.all (fun (_, _, z) =>
            everyExp (oneConCheck (collapseEnv benv c).c) z) then
        holDreturn st c (.env
          { v := buildRecEnv funs (collapseEnv benv c) nsEmpty, c := nsEmpty })
      else .dtypeError
  | .decl (.dtype _locs tds) =>
      if tds.all checkDupCtors then
        holDreturn { st with nextTypeStamp := st.nextTypeStamp + tds.length } c
          (.env { v := nsEmpty, c := buildTdefs st.nextTypeStamp tds })
      else .dtypeError
  | .decl (.dtabbrev _locs _tvs _n _t) =>
      holDreturn st c (.env emptyDecEnv)
  | .decl (.dexn _locs cn ts) =>
      holDreturn { st with nextExnStamp := st.nextExnStamp + 1 } c
        (.env { v := nsEmpty, c := nsSing cn (ts.length, .exnStamp st.nextExnStamp) })
  | .decl (.dmod mn ds) =>
      holDpush st c (.env emptyDecEnv) (.cdmod mn emptyDecEnv ds)
  | .decl (.dlocal lds gds) =>
      holDpush st c (.env emptyDecEnv) (.cdlocalL emptyDecEnv lds gds)
  | .decl (.denv n) =>
      match declareEnv st.evalState (collapseEnv benv c) with
      | some (x, es') =>
          holDreturn { st with evalState := es' } c
            (.env { v := nsSing n x, c := nsEmpty })
      | none => .dtypeError
  | .env env => holDcontinue env st c
  | .expVal _env (.val v) [] _locs p =>
      if (patBindings p).Nodup then
        match pmatch (collapseEnv benv c).c st.refs p v [] with
        | .match newVals =>
            holDreturn st c
              (.env { v := alistToNs newVals, c := nsEmpty })
        | .noMatch => .draise bindExnV
        | .typeError => .dtypeError
      else .dtypeError
  | .expVal _env (.exn v) [] _locs _p => .draise v
  | .expVal env ev ec locs p =>
      match holEstep (env, st.refs, ev, ec) with
      | .estep (env', refs', ev', ec') =>
          holDreturn { st with refs := refs' } c
            (.expVal env' ev' ec' locs p)
      | .effi s ws1 ws2 n env' refs' ec' =>
          .dffi { st with refs := refs' } (s, ws1, ws2, n, env', ec')
            locs p c
      | .edone => .ddone
      | .etypeError => .dtypeError

/-- HOL `is_halt_def` (`itree_semanticsScript.sml:634-640`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "is_halt_def" 634]
def holIsHalt : DstepResult → Bool
  | .dffi _ _ _ _ _ => true
  | .ddone => true
  | .draise _ => true
  | .dtypeError => true
  | _ => false

/-- HOL `step_n_def` (`itree_semanticsScript.sml:642-646`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "step_n_def" 642]
noncomputable def holStepN (benv : SemEnv Value) :
    Nat → DstepResult → DstepResult
  | 0, e => e
  | n + 1, .dstep st dev c => holStepN benv n (holDstep benv st dev c)
  | _, e => e

/-- HOL `Datatype next_res` (`itree_semanticsScript.sml:649-656`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "next_res" 649]
inductive NextRes where
  | ret
  | div
  | err
  | act : Dstate → HolFfiName × List (BitVec 8) × List (BitVec 8) × Nat ×
      SemEnv Value × List Ctxt → Locs → Pat → List DeclCtxtFrame → NextRes

/-- HOL `step_until_halt_def` (`itree_semanticsScript.sml:658-667`): use the
    least halting step count when one exists. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "step_until_halt_def" 658]
noncomputable def holStepUntilHalt (benv : SemEnv Value) (d : DstepResult) :
    NextRes :=
  match holOptionSome (fun n => holIsHalt (holStepN benv n d) = true) with
  | none => .div
  | some n =>
      match holStepN benv n d with
      | .dtypeError => .err
      | .dffi st ev locs pat c => .act st ev locs pat c
      | _ => .ret

/-- HOL `Datatype result = Termination | Error | FinalFFI ...`
    (`itree_semanticsScript.sml:670-673`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "result" 670]
inductive ItreeResult where
  | termination
  | error
  | finalFFI : FfiEvent → HolFfiOutcome → ItreeResult

instance : Nonempty ItreeResult := ⟨.termination⟩

/-- HOL `cml_itree_unfold_err_def` (`itree_semanticsScript.sml:675-680`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "cml_itree_unfold_err_def" 675]
noncomputable def holCmlItreeUnfoldErr {α β : Type}
    (f : α → HolDivItreeNext (List β) FfiEvent ItreeResult α) :
    α → HolDivItree (HolFfiOutcome ⊕ List β) FfiEvent ItreeResult :=
  holDivUnfoldErr f
    ((fun (_, _, ws) (r : List β) => ws.length = r.length),
      ItreeResult.finalFFI,
      fun e => ItreeResult.finalFFI e .failed)

/-- HOL `interp_def` (`itree_semanticsScript.sml:682-696`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "interp_def" 682]
noncomputable def holInterp (benv : SemEnv Value) (e : DstepResult) :
    HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent ItreeResult :=
  holCmlItreeUnfoldErr (fun e =>
    match holStepUntilHalt benv e with
    | .ret => .ret .termination
    | .err => .ret .error
    | .div => .div
    | .act st (s, ws1, ws2, n, env, cs) locs p c =>
        .vis (s, ws1, ws2) (fun r : List (BitVec 8) =>
          holDreturn { st with refs := st.refs.set n (.w8array r) } c
            (.expVal env (.val (.conv none [])) cs locs p))) e

/-- HOL `start_dstate_def` (`itree_semanticsScript.sml:698-702`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "start_dstate_def" 698]
def holStartDstate : Dstate :=
  { refs := [], nextTypeStamp := 2, nextExnStamp := 4, evalState := none }

/-- HOL `start_env_def` (`itree_semanticsScript.sml:704-712`): the initial
    primitive semantic environment. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "start_env_def" 704]
def holStartEnv : SemEnv Value :=
  { v := .bind [] [],
    c := .bind [
      (ofString "::", (2, .typeStamp (ofString "::") 1)),
      (ofString "[]", (0, .typeStamp (ofString "[]") 1)),
      (ofString "True", (0, .typeStamp (ofString "True") 0)),
      (ofString "False", (0, .typeStamp (ofString "False") 0)),
      (ofString "Subscript", (0, .exnStamp 3)),
      (ofString "Div", (0, .exnStamp 2)),
      (ofString "Chr", (0, .exnStamp 1)),
      (ofString "Bind", (0, .exnStamp 0))] [] }

/-- HOL `itree_semantics_def` (`itree_semanticsScript.sml:714-717`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "itree_semantics_def" 714]
noncomputable def holItreeSemantics (prog : List Dec) :
    HolDivItree (HolFfiOutcome ⊕ List (BitVec 8)) FfiEvent ItreeResult :=
  holInterp holStartEnv (.dstep holStartDstate (.decl (.dlocal [] prog)) [])

/-- The monotone functional whose greatest fixed point is the coinductive
    `safe_itree` relation. -/
def holSafeItreeFunctional {α : Type} (P : α → Bool) :
    Set (HolDivItree α FfiEvent ItreeResult) →o
      Set (HolDivItree α FfiEvent ItreeResult) where
  toFun S :=
    {t | t = holDivTreeRet .termination ∨
      (∃ (e : FfiEvent) (f : HolFfiOutcome),
        t = holDivTreeRet (.finalFFI e f)) ∨
      t = holDivDiv ∨
      ∃ (e : FfiEvent) (rest : α → HolDivItree α FfiEvent ItreeResult),
        t = holDivVis e rest ∧
          ∀ s, P s = true → rest s ∈ S}
  monotone' R S hRS := by
    intro t ht
    rcases ht with h | h | h | ⟨e, rest, he, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr
        ⟨e, rest, he, fun s hs => hRS (hrec s hs)⟩))

/-- The greatest fixed point of the safe-itree rule functional. -/
def HolSafeItreeSet {α : Type} (P : α → Bool) :
    Set (HolDivItree α FfiEvent ItreeResult) :=
  (holSafeItreeFunctional P).gfp

/-- HOL `CoInductive safe_itree` (`itree_semanticsScript.sml:719-724`):
    safety of an interaction tree relative to the answer predicate `P`. -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "safe_itree" 719]
def HolSafeItree {α : Type} (P : α → Bool)
    (t : HolDivItree α FfiEvent ItreeResult) : Prop :=
  t ∈ HolSafeItreeSet P

/-- Generated CoInductive coinduction principle of HOL `safe_itree`
    (corresponding to `safe_itree_coind`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "safe_itree_coind" 719]
theorem holSafeItree_coind {α : Type} (P : α → Bool)
    (safe' : HolDivItree α FfiEvent ItreeResult → Prop)
    (h : ∀ t, safe' t →
      t = holDivTreeRet .termination ∨
      (∃ (e : FfiEvent) (f : HolFfiOutcome),
        t = holDivTreeRet (.finalFFI e f)) ∨
      t = holDivDiv ∨
      ∃ (e : FfiEvent) (rest : α → HolDivItree α FfiEvent ItreeResult),
        t = holDivVis e rest ∧ ∀ s, P s = true → safe' (rest s)) :
    ∀ t, safe' t → HolSafeItree P t := by
  intro t ht
  have hsub : {t | safe' t} ≤ holSafeItreeFunctional P {t | safe' t} := by
    intro t0 ht0
    rcases h t0 ht0 with h0 | h1 | h2 | ⟨e, rest, he, hrec⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr ⟨e, rest, he, fun s hs => hrec s hs⟩))
  exact OrderHom.le_gfp (f := holSafeItreeFunctional P) hsub ht

/-- Generated CoInductive case principle of HOL `safe_itree`
    (corresponding to `safe_itree_cases`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "safe_itree_cases" 719]
theorem holSafeItree_cases {α : Type} (P : α → Bool)
    (t : HolDivItree α FfiEvent ItreeResult) :
    HolSafeItree P t ↔
      t = holDivTreeRet .termination ∨
      (∃ (e : FfiEvent) (f : HolFfiOutcome),
        t = holDivTreeRet (.finalFFI e f)) ∨
      t = holDivDiv ∨
      ∃ (e : FfiEvent) (rest : α → HolDivItree α FfiEvent ItreeResult),
        t = holDivVis e rest ∧ ∀ s, P s = true → HolSafeItree P (rest s) := by
  constructor
  · intro h
    unfold HolSafeItree HolSafeItreeSet at h
    rw [← OrderHom.map_gfp] at h
    rcases h with h | ⟨e, f, h⟩ | h | ⟨e, rest, h, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e, f, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨e, rest, h, fun s hs => hrec s hs⟩))
  · intro h
    unfold HolSafeItree HolSafeItreeSet
    rw [← OrderHom.map_gfp]
    rcases h with h | ⟨e, f, h⟩ | h | ⟨e, rest, h, hrec⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨e, f, h⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨e, rest, h, fun s hs => hrec s hs⟩))

/-- Generated CoInductive rules of HOL `safe_itree` (not a separate source
    declaration; corresponding to `safe_itree_rules`). -/
@[hol "cakeml/semantics/alt_semantics/itree_semanticsScript.sml" "safe_itree_rules" 719]
theorem holSafeItree_rules {α : Type} (P : α → Bool) :
    HolSafeItree P (holDivTreeRet .termination) ∧
    (∀ (e : FfiEvent) (f : HolFfiOutcome),
      HolSafeItree P (holDivTreeRet (.finalFFI e f))) ∧
    HolSafeItree P holDivDiv ∧
    ∀ (e : FfiEvent) (rest : α → HolDivItree α FfiEvent ItreeResult),
      (∀ s, P s = true → HolSafeItree P (rest s)) →
        HolSafeItree P (holDivVis e rest) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (holSafeItree_cases P _).mpr (Or.inl rfl)
  · intro e f
    exact (holSafeItree_cases P _).mpr (Or.inr (Or.inl ⟨e, f, rfl⟩))
  · exact (holSafeItree_cases P _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  · intro e rest h
    exact (holSafeItree_cases P _).mpr
      (Or.inr (Or.inr (Or.inr ⟨e, rest, rfl, h⟩)))

end Flapjack.AltSemantics
