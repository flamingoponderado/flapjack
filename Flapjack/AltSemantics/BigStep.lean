module

public import Flapjack.AltSemantics.SmallStep

@[expose] public section

/-!
# `bigStepScript`: the clocked relational big-step source semantics

Counterpart of `cakeml/semantics/alt_semantics/bigStepScript.sml`.  The four
HOL inductive blocks (`opClass`, `evaluate`, `evaluate_dec`, `dec_diverges`)
are rendered as Prop-valued Lean inductives over the existing source carriers
from `Flapjack.SemanticPrimitivesHOL` and `Flapjack.AstHOL`.
-/

namespace Flapjack.AltSemantics

open Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

/-- HOL `Inductive opClass` (`bigStepScript.sml:15-39`).  The third rule keeps
    HOL's single disjunctive premise, with rule order matching the source. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "opClass" 15]
inductive BigStepOpClass : Op → OpClass → Prop where
  | ffi (op : MlString) : BigStepOpClass (.ffi op) .simple
  | shift (op1 : WordSize) (op2 : Shift) (op3 : Nat) :
      BigStepOpClass (.shift op1 op2 op3) .simple
  | simple (op : Op) :
      (op = .equality ∨ op = .opassign ∨ op = .opref ∨ op = .aw8alloc ∨
        op = .aw8sub ∨ op = .aw8length ∨ op = .aw8update ∨
        op = .copyStrStr ∨ op = .copyStrAw8 ∨ op = .copyAw8Str ∨
        op = .copyAw8Aw8 ∨ op = .implode ∨ op = .explode ∨ op = .strsub ∨
        op = .strlen ∨ op = .strcat ∨ op = .vfromList ∨ op = .vsub ∨
        op = .vsubUnsafe ∨ op = .xorAw8StrUnsafe ∨
        (∃ (test : Test) (ty : PrimType), op = .test test ty) ∨
        (∃ (a : Arith) (ty : PrimType), op = .arith a ty) ∨
        (∃ (ty1 : PrimType) (ty2 : PrimType), op = .fromTo ty1 ty2) ∨
        op = .vlength ∨ op = .aalloc ∨ op = .aallocEmpty ∨ op = .asub ∨
        op = .alength ∨ op = .aupdate ∨ op = .asubUnsafe ∨
        op = .aupdateUnsafe ∨ op = .aw8subUnsafe ∨ op = .aw8updateUnsafe ∨
        op = .listAppend ∨ op = .configGC ∨ op = .envId ∨ op = .opderef ∨
        op = .aallocFixed) →
      BigStepOpClass op .simple
  | opapp : BigStepOpClass .opapp .funApp
  | eval : BigStepOpClass .eval .evalOp
  | forceThunk : BigStepOpClass (.thunkOp .forceThunk) .force
  | thunkSimple (op : ThunkOp) (h : op ≠ .forceThunk) :
      BigStepOpClass (.thunkOp op) .simple

mutual
/-- HOL `Inductive evaluate` (`bigStepScript.sml:47-383`), expression
    relation. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate" 47]
inductive BigStepEvaluate {σ : Type} :
    Bool → SemEnv Value → State σ → AstHOL.Exp → State σ × Result Value Value → Prop where
  | lit (ck : Bool) (env : SemEnv Value) (l : Lit) (s : State σ) :
      BigStepEvaluate ck env s (.lit l) (s, .val (.litv l))
  | raiseRval (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (s1 s2 : State σ) (v : Value)
      (h : BigStepEvaluate ck env s1 e (s2, .val v)) :
      BigStepEvaluate ck env s1 (.raise e) (s2, .err (.raise v))
  | raiseRerr (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (s1 s2 : State σ) (err : ErrorResult Value)
      (h : BigStepEvaluate ck env s1 e (s2, .err err)) :
      BigStepEvaluate ck env s1 (.raise e) (s2, .err err)
  | handleRval (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (s1 s2 : State σ) (v : Value)
      (h : BigStepEvaluate ck env s1 e (s2, .val v)) :
      BigStepEvaluate ck env s1 (.handle e pes) (s2, .val v)
  | handleMatch (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (v : Value) (s1 s2 : State σ)
      (bv : State σ × Result Value Value)
      (heval : BigStepEvaluate ck env s1 e (s2, .err (.raise v)))
      (hmatch : BigStepEvaluateMatch ck env s2 v pes v bv)
      (hcan : canPmatchAll env.c s2.refs (pes.map Prod.fst) v = true) :
      BigStepEvaluate ck env s1 (.handle e pes) bv
  | handleAbort (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (s1 s2 : State σ) (a : Abort)
      (h : BigStepEvaluate ck env s1 e (s2, .err (.abort a))) :
      BigStepEvaluate ck env s1 (.handle e pes) (s2, .err (.abort a))
  | handleNoMatch (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (v : Value) (s1 s2 : State σ)
      (heval : BigStepEvaluate ck env s1 e (s2, .err (.raise v)))
      (hcan : ¬ (canPmatchAll env.c s2.refs (pes.map Prod.fst) v = true)) :
      BigStepEvaluate ck env s1 (.handle e pes) (s2, .err (.abort .typeError))
  | conNone (ck : Bool) (env : SemEnv Value) (cn : Option (Ident ModN ConN))
      (es : List AstHOL.Exp) (vs : List Value) (s s' : State σ) (v : Value)
      (hcheck : doConCheck env.c cn es.length = true)
      (hconv : buildConv env.c cn vs.reverse = some v)
      (hlist : BigStepEvaluateList ck env s es.reverse (s', .val vs)) :
      BigStepEvaluate ck env s (.con cn es) (s', .val v)
  | conBadCheck (ck : Bool) (env : SemEnv Value) (cn : Option (Ident ModN ConN))
      (es : List AstHOL.Exp) (s : State σ)
      (hcheck : ¬ (doConCheck env.c cn es.length = true)) :
      BigStepEvaluate ck env s (.con cn es) (s, .err (.abort .typeError))
  | conErr (ck : Bool) (env : SemEnv Value) (cn : Option (Ident ModN ConN))
      (es : List AstHOL.Exp) (err : ErrorResult Value) (s s' : State σ)
      (hcheck : doConCheck env.c cn es.length = true)
      (hlist : BigStepEvaluateList ck env s es.reverse (s', .err err)) :
      BigStepEvaluate ck env s (.con cn es) (s', .err err)
  | varSome (ck : Bool) (env : SemEnv Value) (n : Ident ModN VarN)
      (v : Value) (s : State σ) (h : nsLookup env.v n = some v) :
      BigStepEvaluate ck env s (.var n) (s, .val v)
  | varNone (ck : Bool) (env : SemEnv Value) (n : Ident ModN VarN)
      (s : State σ) (h : nsLookup env.v n = none) :
      BigStepEvaluate ck env s (.var n) (s, .err (.abort .typeError))
  | fn (ck : Bool) (env : SemEnv Value) (n : VarN) (e : AstHOL.Exp)
      (s : State σ) :
      BigStepEvaluate ck env s (.fn n e) (s, .val (.closure env n e))
  | appFunApp (op : Op) (ck : Bool) (env : SemEnv Value) (es : List AstHOL.Exp)
      (vs : List Value) (env' : SemEnv Value) (e : AstHOL.Exp)
      (bv : State σ × Result Value Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (happ : doOpApp vs.reverse = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (hclass : BigStepOpClass op .funApp)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e bv) :
      BigStepEvaluate ck env s1 (.app op es) bv
  | appFunAppTimeout (op : Op) (ck : Bool) (env : SemEnv Value)
      (es : List AstHOL.Exp) (vs : List Value) (env' : SemEnv Value) (e : AstHOL.Exp)
      (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (happ : doOpApp vs.reverse = some (env', e))
      (hclock : s2.clock = 0) (hclass : BigStepOpClass op .funApp) (hck : ck) :
      BigStepEvaluate ck env s1 (.app op es)
        (s2, .err (.abort .timeoutError))
  | appFunAppNone (op : Op) (ck : Bool) (env : SemEnv Value)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (happ : doOpApp vs.reverse = none) (hclass : BigStepOpClass op .funApp) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err (.abort .typeError))
  | appSimple (ck : Bool) (env : SemEnv Value) (op : Op) (es : List AstHOL.Exp)
      (vs : List Value) (res : Result Value Value) (s1 s2 : State σ)
      (refs' : Store Value) (ffi' : HolFfiState σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (happ : doApp (s2.refs, s2.ffi) op vs.reverse =
        some ((refs', ffi'), res))
      (hclass : BigStepOpClass op .simple) :
      BigStepEvaluate ck env s1 (.app op es)
        ({ s2 with refs := refs', ffi := ffi' }, res)
  | appForceBadRef (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .badRef) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err (.abort .typeError))
  | appForceNotThunk (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .notThunk) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err (.abort .typeError))
  | appForceNoApp (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ) (f : Value)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = none) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err (.abort .typeError))
  | appForceEvaluated (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (v : Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .evaluated v) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .val v)
  | appForceTimeout (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ) (f : Value)
      (env_e : SemEnv Value × AstHOL.Exp)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some env_e)
      (hck : ck) (hclock : s2.clock = 0) :
      BigStepEvaluate ck env s1 (.app op es)
        (s2, .err (.abort .timeoutError))
  | appForceErr (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ) (f : Value)
      (env' : SemEnv Value) (e : AstHOL.Exp) (s3 : State σ) (err : ErrorResult Value)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .err err)) :
      BigStepEvaluate ck env s1 (.app op es) (s3, .err err)
  | appForceUpdateNone (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ) (f : Value)
      (env' : SemEnv Value) (e : AstHOL.Exp) (s3 : State σ) (vs2 : Value)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .val vs2))
      (hupdate : updateThunk vs.reverse s3.refs [vs2] = none) :
      BigStepEvaluate ck env s1 (.app op es) (s3, .err (.abort .typeError))
  | appForceUpdateSome (ck : Bool) (env : SemEnv Value) (op : Op)
      (es : List AstHOL.Exp) (vs : List Value) (s1 s2 : State σ) (f : Value)
      (env' : SemEnv Value) (e : AstHOL.Exp) (s3 : State σ) (vs2 : Value)
      (refs : Store Value)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (hclass : BigStepOpClass op .force)
      (hthunk : destThunk vs.reverse s2.refs = .isThunk .notEvaluated f)
      (happ : doOpApp [f, .conv none []] = some (env', e))
      (hclock : ck → s2.clock ≠ 0)
      (heval : BigStepEvaluate ck env'
        (if ck then { s2 with clock := s2.clock - 1 } else s2) e
        (s3, .val vs2))
      (hupdate : updateThunk vs.reverse s3.refs [vs2] = some refs) :
      BigStepEvaluate ck env s1 (.app op es)
        ({ s3 with refs := refs }, .val vs2)
  | appBad (ck : Bool) (env : SemEnv Value) (op : Op) (es : List AstHOL.Exp)
      (vs : List Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .val vs))
      (happ : doApp (s2.refs, s2.ffi) op vs.reverse = none)
      (hclass1 : ¬ BigStepOpClass op .funApp)
      (hclass2 : ¬ BigStepOpClass op .force) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err (.abort .typeError))
  | appErr (ck : Bool) (env : SemEnv Value) (op : Op) (es : List AstHOL.Exp)
      (err : ErrorResult Value) (s1 s2 : State σ)
      (hlist : BigStepEvaluateList ck env s1 es.reverse (s2, .err err)) :
      BigStepEvaluate ck env s1 (.app op es) (s2, .err err)
  | logExp (ck : Bool) (env : SemEnv Value) (op : Lop) (e1 e2 : AstHOL.Exp)
      (v : Value) (e' : AstHOL.Exp) (bv : State σ × Result Value Value)
      (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (hlog : doLog op v e2 = some (.exp e'))
      (he2 : BigStepEvaluate ck env s2 e' bv) :
      BigStepEvaluate ck env s1 (.log op e1 e2) bv
  | logVal (ck : Bool) (env : SemEnv Value) (op : Lop) (e1 e2 : AstHOL.Exp)
      (v bv : Value) (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (hlog : doLog op v e2 = some (.val bv)) :
      BigStepEvaluate ck env s1 (.log op e1 e2) (s2, .val bv)
  | logNone (ck : Bool) (env : SemEnv Value) (op : Lop) (e1 e2 : AstHOL.Exp)
      (v : Value) (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (hlog : doLog op v e2 = none) :
      BigStepEvaluate ck env s1 (.log op e1 e2) (s2, .err (.abort .typeError))
  | logErr (ck : Bool) (env : SemEnv Value) (op : Lop) (e1 e2 : AstHOL.Exp)
      (err : ErrorResult Value) (s s' : State σ)
      (he1 : BigStepEvaluate ck env s e1 (s', .err err)) :
      BigStepEvaluate ck env s (.log op e1 e2) (s', .err err)
  | ifExp (ck : Bool) (env : SemEnv Value) (e1 e2 e3 : AstHOL.Exp) (v : Value)
      (e' : AstHOL.Exp) (bv : State σ × Result Value Value) (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (hif : doIf v e2 e3 = some e')
      (he2 : BigStepEvaluate ck env s2 e' bv) :
      BigStepEvaluate ck env s1 (.if_ e1 e2 e3) bv
  | ifNone (ck : Bool) (env : SemEnv Value) (e1 e2 e3 : AstHOL.Exp) (v : Value)
      (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (hif : doIf v e2 e3 = none) :
      BigStepEvaluate ck env s1 (.if_ e1 e2 e3)
        (s2, .err (.abort .typeError))
  | ifErr (ck : Bool) (env : SemEnv Value) (e1 e2 e3 : AstHOL.Exp)
      (err : ErrorResult Value) (s s' : State σ)
      (he1 : BigStepEvaluate ck env s e1 (s', .err err)) :
      BigStepEvaluate ck env s (.if_ e1 e2 e3) (s', .err err)
  | matMatch (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (v : Value)
      (bv : State σ × Result Value Value) (s1 s2 : State σ)
      (heval : BigStepEvaluate ck env s1 e (s2, .val v))
      (hmatch : BigStepEvaluateMatch ck env s2 v pes bindExnV bv)
      (hcan : canPmatchAll env.c s2.refs (pes.map Prod.fst) v = true) :
      BigStepEvaluate ck env s1 (.mat e pes) bv
  | matErr (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (err : ErrorResult Value) (s s' : State σ)
      (heval : BigStepEvaluate ck env s e (s', .err err)) :
      BigStepEvaluate ck env s (.mat e pes) (s', .err err)
  | matNoMatch (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (pes : List (Pat × AstHOL.Exp)) (v : Value) (s1 s2 : State σ)
      (heval : BigStepEvaluate ck env s1 e (s2, .val v))
      (hcan : ¬ (canPmatchAll env.c s2.refs (pes.map Prod.fst) v = true)) :
      BigStepEvaluate ck env s1 (.mat e pes) (s2, .err (.abort .typeError))
  | letExp (ck : Bool) (env : SemEnv Value) (n : Option VarN)
      (e1 e2 : AstHOL.Exp) (v : Value) (bv : State σ × Result Value Value)
      (s1 s2 : State σ)
      (he1 : BigStepEvaluate ck env s1 e1 (s2, .val v))
      (he2 : BigStepEvaluate ck
        { env with v := nsOptBind n v env.v } s2 e2 bv) :
      BigStepEvaluate ck env s1 (.let_ n e1 e2) bv
  | letErr (ck : Bool) (env : SemEnv Value) (n : Option VarN)
      (e1 e2 : AstHOL.Exp) (err : ErrorResult Value) (s s' : State σ)
      (he1 : BigStepEvaluate ck env s e1 (s', .err err)) :
      BigStepEvaluate ck env s (.let_ n e1 e2) (s', .err err)
  | letrecOk (ck : Bool) (env : SemEnv Value)
      (funs : List (VarN × VarN × AstHOL.Exp)) (e : AstHOL.Exp)
      (bv : State σ × Result Value Value) (s : State σ)
      (hdistinct : (funs.map Prod.fst).Nodup)
      (heval : BigStepEvaluate ck
        { env with v := buildRecEnv funs env env.v } s e bv) :
      BigStepEvaluate ck env s (.letrec funs e) bv
  | letrecBad (ck : Bool) (env : SemEnv Value)
      (funs : List (VarN × VarN × AstHOL.Exp)) (e : AstHOL.Exp) (s : State σ)
      (hdistinct : ¬ (funs.map Prod.fst).Nodup) :
      BigStepEvaluate ck env s (.letrec funs e)
        (s, .err (.abort .typeError))
  | tannot (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp) (t : AstT)
      (s : State σ) (bv : State σ × Result Value Value)
      (heval : BigStepEvaluate ck env s e bv) :
      BigStepEvaluate ck env s (.tannot e t) bv
  | lannot (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp) (l : Locs)
      (s : State σ) (bv : State σ × Result Value Value)
      (heval : BigStepEvaluate ck env s e bv) :
      BigStepEvaluate ck env s (.lannot e l) bv

/-- HOL `evaluate_list` clauses of the same `evaluate` inductive block. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate" 47]
inductive BigStepEvaluateList {σ : Type} :
    Bool → SemEnv Value → State σ → List AstHOL.Exp →
      State σ × Result (List Value) Value → Prop where
  | nil (ck : Bool) (env : SemEnv Value) (s : State σ) :
      BigStepEvaluateList ck env s [] (s, .val [])
  | consVal (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (es : List AstHOL.Exp) (v : Value) (vs : List Value)
      (s1 s2 s3 : State σ)
      (he : BigStepEvaluate ck env s1 e (s2, .val v))
      (hlist : BigStepEvaluateList ck env s2 es (s3, .val vs)) :
      BigStepEvaluateList ck env s1 (e :: es) (s3, .val (v :: vs))
  | consErr (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (es : List AstHOL.Exp) (err : ErrorResult Value) (s s' : State σ)
      (he : BigStepEvaluate ck env s e (s', .err err)) :
      BigStepEvaluateList ck env s (e :: es) (s', .err err)
  | consTailErr (ck : Bool) (env : SemEnv Value) (e : AstHOL.Exp)
      (es : List AstHOL.Exp) (v : Value) (err : ErrorResult Value)
      (s1 s2 s3 : State σ)
      (he : BigStepEvaluate ck env s1 e (s2, .val v))
      (hlist : BigStepEvaluateList ck env s2 es (s3, .err err)) :
      BigStepEvaluateList ck env s1 (e :: es) (s3, .err err)

/-- HOL `evaluate_match` clauses of the same `evaluate` inductive block. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate" 47]
inductive BigStepEvaluateMatch {σ : Type} :
    Bool → SemEnv Value → State σ → Value → List (Pat × AstHOL.Exp) → Value →
      State σ × Result Value Value → Prop where
  | nil (ck : Bool) (env : SemEnv Value) (v err_v : Value) (s : State σ) :
      BigStepEvaluateMatch ck env s v [] err_v (s, .err (.raise err_v))
  | consMatch (ck : Bool) (env : SemEnv Value)
      (env' : List (VarN × Value)) (v : Value) (p : Pat)
      (pes : List (Pat × AstHOL.Exp)) (e : AstHOL.Exp) (bv : State σ × Result Value Value)
      (err_v : Value) (s : State σ)
      (hdistinct : (patBindings p).Nodup)
      (hmatch : pmatch env.c s.refs p v [] = .match env')
      (heval : BigStepEvaluate ck
        { env with v := nsAppend (alistToNs env') env.v } s e bv) :
      BigStepEvaluateMatch ck env s v ((p, e) :: pes) err_v bv
  | consNoMatch (ck : Bool) (env : SemEnv Value) (v : Value) (p : Pat)
      (e : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp))
      (bv : State σ × Result Value Value) (s : State σ) (err_v : Value)
      (hdistinct : (patBindings p).Nodup)
      (hmatch : pmatch env.c s.refs p v [] = .noMatch)
      (hrest : BigStepEvaluateMatch ck env s v pes err_v bv) :
      BigStepEvaluateMatch ck env s v ((p, e) :: pes) err_v bv
  | consTypeError (ck : Bool) (env : SemEnv Value) (v : Value)
      (p : Pat) (e : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp)) (s : State σ)
      (err_v : Value)
      (hmatch : pmatch env.c s.refs p v [] = .typeError) :
      BigStepEvaluateMatch ck env s v ((p, e) :: pes) err_v
        (s, .err (.abort .typeError))
  | consBadBindings (ck : Bool) (env : SemEnv Value) (v : Value)
      (p : Pat) (e : AstHOL.Exp) (pes : List (Pat × AstHOL.Exp)) (s : State σ)
      (err_v : Value) (hdistinct : ¬ (patBindings p).Nodup) :
      BigStepEvaluateMatch ck env s v ((p, e) :: pes) err_v
        (s, .err (.abort .typeError))
end

mutual
/-- HOL `Inductive evaluate_dec` (`bigStepScript.sml:387-508`), declaration
    relation. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate_dec" 387]
inductive BigStepEvaluateDec {σ : Type} :
    Bool → SemEnv Value → State σ → Dec →
      State σ × Result (SemEnv Value) Value → Prop where
  | dletMatch (ck : Bool) (env : SemEnv Value) (p : Pat) (e : AstHOL.Exp)
      (v : Value) (env' : List (VarN × Value)) (s1 s2 : State σ)
      (locs : Locs)
      (heval : BigStepEvaluate ck env s1 e (s2, .val v))
      (hdistinct : (patBindings p).Nodup)
      (hevery : everyExp (oneConCheck env.c) e = true)
      (hmatch : pmatch env.c s2.refs p v [] = .match env') :
      BigStepEvaluateDec ck env s1 (.dlet locs p e)
        (s2, .val { v := alistToNs env', c := nsEmpty })
  | dletNoMatch (ck : Bool) (env : SemEnv Value) (p : Pat) (e : AstHOL.Exp)
      (v : Value) (s1 s2 : State σ) (locs : Locs)
      (heval : BigStepEvaluate ck env s1 e (s2, .val v))
      (hdistinct : (patBindings p).Nodup)
      (hevery : everyExp (oneConCheck env.c) e = true)
      (hmatch : pmatch env.c s2.refs p v [] = .noMatch) :
      BigStepEvaluateDec ck env s1 (.dlet locs p e)
        (s2, .err (.raise bindExnV))
  | dletTypeError (ck : Bool) (env : SemEnv Value) (p : Pat) (e : AstHOL.Exp)
      (v : Value) (s1 s2 : State σ) (locs : Locs)
      (heval : BigStepEvaluate ck env s1 e (s2, .val v))
      (hdistinct : (patBindings p).Nodup)
      (hevery : everyExp (oneConCheck env.c) e = true)
      (hmatch : pmatch env.c s2.refs p v [] = .typeError) :
      BigStepEvaluateDec ck env s1 (.dlet locs p e)
        (s2, .err (.abort .typeError))
  | dletBadBindings (ck : Bool) (env : SemEnv Value) (p : Pat)
      (e : AstHOL.Exp) (s : State σ) (locs : Locs)
      (hbad : ¬ ((patBindings p).Nodup ∧
        everyExp (oneConCheck env.c) e = true)) :
      BigStepEvaluateDec ck env s (.dlet locs p e)
        (s, .err (.abort .typeError))
  | dletErr (ck : Bool) (env : SemEnv Value) (p : Pat) (e : AstHOL.Exp)
      (err : ErrorResult Value) (s s' : State σ) (locs : Locs)
      (heval : BigStepEvaluate ck env s e (s', .err err))
      (hdistinct : (patBindings p).Nodup)
      (hevery : everyExp (oneConCheck env.c) e = true) :
      BigStepEvaluateDec ck env s (.dlet locs p e) (s', .err err)
  | dletrecOk (ck : Bool) (env : SemEnv Value)
      (funs : List (VarN × VarN × AstHOL.Exp)) (s : State σ) (locs : Locs)
      (hdistinct : (funs.map Prod.fst).Nodup)
      (hevery : funs.all (fun (_, _, e) =>
        everyExp (oneConCheck env.c) e) = true) :
      BigStepEvaluateDec ck env s (.dletrec locs funs)
        (s, .val { v := buildRecEnv funs env nsEmpty, c := nsEmpty })
  | dletrecBad (ck : Bool) (env : SemEnv Value)
      (funs : List (VarN × VarN × AstHOL.Exp)) (s : State σ) (locs : Locs)
      (hbad : ¬ (((funs.map Prod.fst).Nodup) ∧
        funs.all (fun (_, _, e) =>
          everyExp (oneConCheck env.c) e) = true)) :
      BigStepEvaluateDec ck env s (.dletrec locs funs)
        (s, .err (.abort .typeError))
  | dtypeOk (ck : Bool) (env : SemEnv Value) (tds : TypeDef)
      (s : State σ) (locs : Locs)
      (hcheck : tds.all checkDupCtors = true) :
      BigStepEvaluateDec ck env s (.dtype locs tds)
        ({ s with nextTypeStamp := s.nextTypeStamp + tds.length },
          .val { v := nsEmpty, c := buildTdefs s.nextTypeStamp tds })
  | dtypeBad (ck : Bool) (env : SemEnv Value) (tds : TypeDef)
      (s : State σ) (locs : Locs)
      (hcheck : ¬ (tds.all checkDupCtors = true)) :
      BigStepEvaluateDec ck env s (.dtype locs tds)
        (s, .err (.abort .typeError))
  | denvSome (ck : Bool) (env : SemEnv Value) (st : State σ)
      (x : Value) (es' : Option EvalState) (n : VarN)
      (hdecl : declareEnv st.evalState env = some (x, es')) :
      BigStepEvaluateDec ck env st (.denv n)
        ({ st with evalState := es' },
          .val { v := nsSing n x, c := nsEmpty })
  | denvNone (ck : Bool) (env : SemEnv Value) (st : State σ) (n : VarN)
      (hdecl : declareEnv st.evalState env = none) :
      BigStepEvaluateDec ck env st (.denv n) (st, .err (.abort .typeError))
  | dtabbrev (ck : Bool) (env : SemEnv Value) (tvs : List TvarN)
      (tn : TypeN) (t : AstT) (s : State σ) (locs : Locs) :
      BigStepEvaluateDec ck env s (.dtabbrev locs tvs tn t)
        (s, .val { v := nsEmpty, c := nsEmpty })
  | dexn (ck : Bool) (env : SemEnv Value) (cn : ConN)
      (ts : List AstT) (s : State σ) (locs : Locs) :
      BigStepEvaluateDec ck env s (.dexn locs cn ts)
        ({ s with nextExnStamp := s.nextExnStamp + 1 },
         .val { v := nsEmpty, c := nsSing cn (ts.length, .exnStamp s.nextExnStamp) })
  | dmodVal (ck : Bool) (s1 s2 : State σ) (env : SemEnv Value)
      (ds : List Dec) (mn : ModN) (newEnv : SemEnv Value)
      (hdecs : BigStepEvaluateDecs ck env s1 ds (s2, .val newEnv)) :
      BigStepEvaluateDec ck env s1 (.dmod mn ds)
        (s2, .val { v := nsLift mn newEnv.v, c := nsLift mn newEnv.c })
  | dmodErr (ck : Bool) (s1 s2 : State σ) (env : SemEnv Value)
      (ds : List Dec) (mn : ModN) (err : ErrorResult Value)
      (hdecs : BigStepEvaluateDecs ck env s1 ds (s2, .err err)) :
      BigStepEvaluateDec ck env s1 (.dmod mn ds) (s2, .err err)
  | dlocalOk (ck : Bool) (s1 s2 : State σ) (env : SemEnv Value)
      (lds ds : List Dec) (newEnv : SemEnv Value)
      (r : State σ × Result (SemEnv Value) Value)
      (hlds : BigStepEvaluateDecs ck env s1 lds (s2, .val newEnv))
      (hds : BigStepEvaluateDecs ck (extendDecEnv newEnv env) s2 ds r) :
      BigStepEvaluateDec ck env s1 (.dlocal lds ds) r
  | dlocalErr (ck : Bool) (s1 s2 : State σ) (env : SemEnv Value)
      (lds ds : List Dec) (err : ErrorResult Value)
      (hlds : BigStepEvaluateDecs ck env s1 lds (s2, .err err)) :
      BigStepEvaluateDec ck env s1 (.dlocal lds ds) (s2, .err err)

/-- HOL `evaluate_decs` clauses of the same `evaluate_dec` inductive block. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate_dec" 387]
inductive BigStepEvaluateDecs {σ : Type} :
    Bool → SemEnv Value → State σ → List Dec →
      State σ × Result (SemEnv Value) Value → Prop where
  | nil (ck : Bool) (env : SemEnv Value) (s : State σ) :
      BigStepEvaluateDecs ck env s []
        (s, .val { v := nsEmpty, c := nsEmpty })
  | consErr (ck : Bool) (s1 s2 : State σ) (env : SemEnv Value)
      (d : Dec) (ds : List Dec) (err : ErrorResult Value)
      (hdec : BigStepEvaluateDec ck env s1 d (s2, .err err)) :
      BigStepEvaluateDecs ck env s1 (d :: ds) (s2, .err err)
  | consVal (ck : Bool) (s1 s2 s3 : State σ) (env : SemEnv Value)
      (d : Dec) (ds : List Dec) (newEnv : SemEnv Value)
      (r : Result (SemEnv Value) Value)
      (hdec : BigStepEvaluateDec ck env s1 d (s2, .val newEnv))
      (hdecs : BigStepEvaluateDecs ck (extendDecEnv newEnv env)
        s2 ds (s3, r)) :
      BigStepEvaluateDecs ck env s1 (d :: ds)
        (s3, combineDecResult newEnv r)
end

mutual
/-- HOL `Inductive dec_diverges` (`bigStepScript.sml:510-544`). -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "dec_diverges" 510]
inductive BigStepDecDiverges {σ : Type} :
    SemEnv Value → State σ → Dec → Prop where
  | dlet (env : SemEnv Value) (st : State σ) (locs : Locs)
      (p : Pat) (e : AstHOL.Exp)
      (hdistinct : (patBindings p).Nodup)
      (hevery : everyExp (oneConCheck env.c) e = true)
      (hdiv : smallEDiverges env (st.refs, st.ffi) e) :
      BigStepDecDiverges env st (.dlet locs p e)
  | dmod (st : State σ) (env : SemEnv Value) (ds : List Dec)
      (mn : ModN)
      (hdiv : BigStepDecsDiverges env st ds) :
      BigStepDecDiverges env st (.dmod mn ds)
  | dlocalOk (st : State σ) (env : SemEnv Value) (lds ds : List Dec)
      (st2 : State σ) (newEnv : SemEnv Value)
      (heval : BigStepEvaluateDecs false env st lds (st2, .val newEnv))
      (hdiv : BigStepDecsDiverges (extendDecEnv newEnv env) st2 ds) :
      BigStepDecDiverges env st (.dlocal lds ds)
  | dlocal (st : State σ) (env : SemEnv Value) (lds ds : List Dec)
      (hdiv : BigStepDecsDiverges env st lds) :
      BigStepDecDiverges env st (.dlocal lds ds)

/-- HOL `decs_diverges` clauses of the same `dec_diverges` inductive block. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "dec_diverges" 510]
inductive BigStepDecsDiverges {σ : Type} :
    SemEnv Value → State σ → List Dec → Prop where
  | cons (st : State σ) (env : SemEnv Value) (d : Dec)
      (ds : List Dec)
      (hdiv : BigStepDecDiverges env st d) :
      BigStepDecsDiverges env st (d :: ds)
  | consVal (s1 s2 : State σ) (env : SemEnv Value) (d : Dec)
      (ds : List Dec) (newEnv : SemEnv Value)
      (heval : BigStepEvaluateDec false env s1 d (s2, .val newEnv))
      (hdiv : BigStepDecsDiverges (extendDecEnv newEnv env) s2 ds) :
      BigStepDecsDiverges env s1 (d :: ds)
end

/-- HOL `evaluate_dec_cases` (`bigStepScript.sml:387-544`): the generated case
    characterization of the `evaluate_dec` inductive block, covering both
    `evaluate_dec` and `evaluate_decs`. -/
@[hol "cakeml/semantics/alt_semantics/bigStepScript.sml" "evaluate_dec_cases" 387]
theorem bigStepEvaluateDec_cases {σ : Type} :
    (∀ (a0 : Bool) (a1 : SemEnv Value) (a2 : State σ) (a3 : Dec)
      (a4 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec a0 a1 a2 a3 a4 ↔
        (∃ (p : Pat) (e : AstHOL.Exp) (v : Value)
          (env' : List (VarN × Value)) (s2 : State σ) (locs : Locs),
          a3 = .dlet locs p e ∧
          a4 = (s2, .val { v := alistToNs env', c := nsEmpty }) ∧
          BigStepEvaluate a0 a1 a2 e (s2, .val v) ∧
          (patBindings p).Nodup ∧
          everyExp (oneConCheck a1.c) e = true ∧
          pmatch a1.c s2.refs p v [] = .match env') ∨
        (∃ (p : Pat) (e : AstHOL.Exp) (v : Value) (s2 : State σ)
          (locs : Locs),
          a3 = .dlet locs p e ∧
          a4 = (s2, .err (.raise bindExnV)) ∧
          BigStepEvaluate a0 a1 a2 e (s2, .val v) ∧
          (patBindings p).Nodup ∧
          everyExp (oneConCheck a1.c) e = true ∧
          pmatch a1.c s2.refs p v [] = .noMatch) ∨
        (∃ (p : Pat) (e : AstHOL.Exp) (v : Value) (s2 : State σ)
          (locs : Locs),
          a3 = .dlet locs p e ∧
          a4 = (s2, .err (.abort .typeError)) ∧
          BigStepEvaluate a0 a1 a2 e (s2, .val v) ∧
          (patBindings p).Nodup ∧
          everyExp (oneConCheck a1.c) e = true ∧
          pmatch a1.c s2.refs p v [] = .typeError) ∨
        (∃ (p : Pat) (e : AstHOL.Exp) (locs : Locs),
          a3 = .dlet locs p e ∧
          a4 = (a2, .err (.abort .typeError)) ∧
          ¬ ((patBindings p).Nodup ∧
            everyExp (oneConCheck a1.c) e = true)) ∨
        (∃ (p : Pat) (e : AstHOL.Exp) (err : ErrorResult Value)
          (s' : State σ) (locs : Locs),
          a3 = .dlet locs p e ∧
          a4 = (s', .err err) ∧
          BigStepEvaluate a0 a1 a2 e (s', .err err) ∧
          (patBindings p).Nodup ∧
          everyExp (oneConCheck a1.c) e = true) ∨
        (∃ (funs : List (VarN × VarN × AstHOL.Exp)) (locs : Locs),
          a3 = .dletrec locs funs ∧
          a4 = (a2, .val
            { v := buildRecEnv funs a1 nsEmpty, c := nsEmpty }) ∧
          (funs.map Prod.fst).Nodup ∧
          funs.all (fun (_, _, e) =>
            everyExp (oneConCheck a1.c) e) = true) ∨
        (∃ (funs : List (VarN × VarN × AstHOL.Exp)) (locs : Locs),
          a3 = .dletrec locs funs ∧
          a4 = (a2, .err (.abort .typeError)) ∧
          ¬ ((funs.map Prod.fst).Nodup ∧
            funs.all (fun (_, _, e) =>
              everyExp (oneConCheck a1.c) e) = true)) ∨
        (∃ (tds : TypeDef) (locs : Locs),
          a3 = .dtype locs tds ∧
          a4 = ({ a2 with nextTypeStamp := a2.nextTypeStamp + tds.length },
            .val { v := nsEmpty, c := buildTdefs a2.nextTypeStamp tds }) ∧
          tds.all checkDupCtors = true) ∨
        (∃ (tds : TypeDef) (locs : Locs),
          a3 = .dtype locs tds ∧
          a4 = (a2, .err (.abort .typeError)) ∧
          ¬ (tds.all checkDupCtors = true)) ∨
        (∃ (x : Value) (es' : Option EvalState) (n : VarN),
          a3 = .denv n ∧
          a4 = ({ a2 with evalState := es' },
            .val { v := nsSing n x, c := nsEmpty }) ∧
          declareEnv a2.evalState a1 = some (x, es')) ∨
        (∃ (n : VarN),
          a3 = .denv n ∧
          a4 = (a2, .err (.abort .typeError)) ∧
          declareEnv a2.evalState a1 = none) ∨
        (∃ (tvs : List TvarN) (tn : TypeN) (t : AstT) (locs : Locs),
          a3 = .dtabbrev locs tvs tn t ∧
          a4 = (a2, .val { v := nsEmpty, c := nsEmpty }) ∧ True) ∨
        (∃ (cn : ConN) (ts : List AstT) (locs : Locs),
          a3 = .dexn locs cn ts ∧
          a4 = ({ a2 with nextExnStamp := a2.nextExnStamp + 1 },
            .val { v := nsEmpty, c := nsSing cn (ts.length, .exnStamp a2.nextExnStamp) }) ∧
          True) ∨
        (∃ (s2 : State σ) (ds : List Dec) (mn : ModN)
          (newEnv : SemEnv Value),
          a3 = .dmod mn ds ∧
          a4 = (s2, .val
            { v := nsLift mn newEnv.v, c := nsLift mn newEnv.c }) ∧
          BigStepEvaluateDecs a0 a1 a2 ds (s2, .val newEnv)) ∨
        (∃ (s2 : State σ) (ds : List Dec) (mn : ModN)
          (err : ErrorResult Value),
          a3 = .dmod mn ds ∧
          a4 = (s2, .err err) ∧
          BigStepEvaluateDecs a0 a1 a2 ds (s2, .err err)) ∨
        (∃ (s2 : State σ) (lds ds : List Dec) (newEnv : SemEnv Value),
          a3 = .dlocal lds ds ∧
          BigStepEvaluateDecs a0 a1 a2 lds (s2, .val newEnv) ∧
          BigStepEvaluateDecs a0 (extendDecEnv newEnv a1) s2 ds a4) ∨
        (∃ (s2 : State σ) (lds ds : List Dec) (err : ErrorResult Value),
          a3 = .dlocal lds ds ∧
          a4 = (s2, .err err) ∧
          BigStepEvaluateDecs a0 a1 a2 lds (s2, .err err))) ∧
    (∀ (a5 : Bool) (a6 : SemEnv Value) (a7 : State σ) (a8 : List Dec)
      (a9 : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs a5 a6 a7 a8 a9 ↔
        (a8 = [] ∧ a9 = (a7, .val { v := nsEmpty, c := nsEmpty }) ∧ True) ∨
        (∃ (s2 : State σ) (d : Dec) (ds : List Dec)
          (e : ErrorResult Value),
          a8 = d :: ds ∧ a9 = (s2, .err e) ∧
          BigStepEvaluateDec a5 a6 a7 d (s2, .err e)) ∨
        (∃ (s2 s3 : State σ) (d : Dec) (ds : List Dec)
          (newEnv : SemEnv Value) (r : Result (SemEnv Value) Value),
          a8 = d :: ds ∧ a9 = (s3, combineDecResult newEnv r) ∧
          BigStepEvaluateDec a5 a6 a7 d (s2, .val newEnv) ∧
          BigStepEvaluateDecs a5 (extendDecEnv newEnv a6) s2 ds (s3, r))) := by
  constructor
  · intro a0 a1 a2 a3 a4
    constructor
    · intro h
      cases h
      all_goals grind
    · intro h
      grind [BigStepEvaluateDec.dletMatch, BigStepEvaluateDec.dletNoMatch,
        BigStepEvaluateDec.dletTypeError, BigStepEvaluateDec.dletBadBindings,
        BigStepEvaluateDec.dletErr, BigStepEvaluateDec.dletrecOk,
        BigStepEvaluateDec.dletrecBad, BigStepEvaluateDec.dtypeOk,
        BigStepEvaluateDec.dtypeBad, BigStepEvaluateDec.denvSome,
        BigStepEvaluateDec.denvNone, BigStepEvaluateDec.dtabbrev,
        BigStepEvaluateDec.dexn, BigStepEvaluateDec.dmodVal,
        BigStepEvaluateDec.dmodErr, BigStepEvaluateDec.dlocalOk,
        BigStepEvaluateDec.dlocalErr]
  · intro a5 a6 a7 a8 a9
    constructor
    · intro h
      cases h
      all_goals grind
    · intro h
      grind [BigStepEvaluateDecs.nil, BigStepEvaluateDecs.consErr,
        BigStepEvaluateDecs.consVal]

end Flapjack.AltSemantics
