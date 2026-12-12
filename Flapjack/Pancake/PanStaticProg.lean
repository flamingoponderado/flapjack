module

public import Flapjack.Pancake.PanStaticHOL

@[expose] public section

/-!
Exact port of HOL's `static_check_prog` (`cakeml/pancake/panStaticScript.sml:1048-1760`),
the per-program checker that walks a `ProgHOL` and returns its `ProgReturnHOL`
information.  Every clause keeps HOL's checks, messages and record fields; the
four `Call` overloads are the exact `ProgHOL.call` patterns, `reached_warnable`,
`next_is_reachable`, `next_now_unreachable`, `seq_loc_inf`, `branch_loc_inf`,
`seq_last_stmt` and `branch_last_stmt` are the tagged counterparts, and the
`mlmap` operations are the reviewed `Mlmap` wrappers.

`delete pret.var_delta vname` needs `Nonempty` instances at `MlS` and
`LocalInfoHOL`; `MlS` already has one, and `LocalInfoHOL`'s is declared here
because every HOL type is inhabited.  The warning type is `staterr`, matching
HOL's `static_result`.
-/

namespace Flapjack.Pancake.PanStaticHOL

open Flapjack.Pancake.PanLang
open Flapjack.Basis.Pure.MlString (ofString strcat)
open Flapjack.Basis.Pure.MlString.MlString (concat)
open Flapjack.Misc.ErrorLogMonad

/-- `local_info` is inhabited, as every HOL type is.  The only Lean use of the
    fact is `Mlmap.delete`'s rendering of HOL's total `ARB`, reached through
    `delete pret.var_delta vname` in `staticCheckProg`. -/
instance : Nonempty LocalInfoHOL := ⟨{ vshBd := .wordB .notBased }⟩

abbrev MlmapT := Flapjack.Basis.Pure.Mlmap.Mlmap

/-- HOL's "static analysis failed to convert in-scope shape" message, shared by
    the two `Call` handler bodies so neither exceeds the column limit. -/
abbrev implShapeMsg : MlS := ofString "static analysis failed to convert in-scope shape"

noncomputable abbrev mlCompare (s1 s2 : MlS) : Ordering :=
  Flapjack.Basis.Pure.MlString.Order.compare s1 s2

abbrev mlLookup {α β : Type} (m : MlmapT α β) (k : α) : Option β :=
  Flapjack.Basis.Pure.Mlmap.lookup m k

abbrev mlInsert {α β : Type} (m : MlmapT α β) (k : α) (v : β) : MlmapT α β :=
  Flapjack.Basis.Pure.Mlmap.insert m k v

abbrev mlSingleton {α β : Type} (cmp : α → α → Ordering) (k : α) (v : β) :
    MlmapT α β :=
  Flapjack.Basis.Pure.Mlmap.singleton cmp k v

abbrev mlEmpty {α β : Type} (cmp : α → α → Ordering) : MlmapT α β :=
  Flapjack.Basis.Pure.Mlmap.empty cmp

noncomputable abbrev mlDelete {α β : Type} [Nonempty α] [Nonempty β]
    (m : MlmapT α β)
    (k : α) : MlmapT α β :=
  Flapjack.Basis.Pure.Mlmap.delete m k

/-- Exact port of HOL `static_check_prog_def` (`panStaticScript.sml:1048-1760`). -/
@[hol "cakeml/pancake/panStaticScript.sml" "static_check_prog_def"]
noncomputable def staticCheckProg {width : Nat} [NeZero width] (ctxt : ContextHOL) :
    ProgHOL width → M ProgReturnHOL StaterrHOL StaterrHOL
  | .skip =>
      ret { exitsFun := false
            exitsLoop := false
            last := .otherLast
            varDelta := mlEmpty mlCompare
            currLoc := ctxt.loc }
  | .dec vname shape exp prog =>
      bind (checkRedecVar ctxt vname) (fun _ =>
        bind (checkShape ctxt.structs ctxt.loc ctxt.scope shape) (fun _ =>
          bind (staticCheckExp ctxt exp) (fun eret =>
            bind
              (if !(shBdHasShape shape eret.shBd) then
                error (.shapeErr (getShapeMismatchMsg
                  (concat [ofString "expression to initialise local variable ", vname])
                  (shBdToStr eret.shBd) (shapeToStrHOL shape) ctxt.loc ctxt.scope))
              else ret ())
              (fun _ =>
                let ctxt' : ContextHOL :=
                  { ctxt with
                    locals := (mlInsert ctxt.locals vname { vshBd := eret.shBd })
                    last := .otherLast }
                bind (staticCheckProg ctxt' prog) (fun pret =>
                  ret { exitsFun := pret.exitsFun
                        exitsLoop := pret.exitsLoop
                        last := pret.last
                        varDelta := mlDelete pret.varDelta vname
                        currLoc := pret.currLoc })))))
  | .decCall vname shape fname args prog =>
      bind (checkRedecVar ctxt vname) (fun _ =>
        bind (checkShape ctxt.structs ctxt.loc ctxt.scope shape) (fun _ =>
          bind (checkFunName ctxt fname) (fun finf =>
            bind (staticCheckExps ctxt args) (fun esret =>
              bind (checkFuncArgs ctxt fname finf.params esret.shBds) (fun _ =>
                bind
                  (open Classical in
                    if ¬(shape = finf.retShape) then
                      error (.shapeErr (getShapeMismatchMsg
                        (concat [ofString "result of function call ", fname,
                          ofString " to initialise local variable ", vname])
                        (shapeToStrHOL finf.retShape) (shapeToStrHOL shape)
                        ctxt.loc ctxt.scope))
                    else ret ())
                  (fun _ =>
                    bind
                      (match shBdFromSh ctxt.structs .trusted shape with
                        | some sb => ret sb
                        | none => error (.scopeErr (getImplementationErrMsg
                            (ofString "static analysis failed to convert in-scope shape")
                            ctxt.loc ctxt.scope)))
                      (fun sb =>
                        let ctxt' : ContextHOL :=
                          { ctxt with
                            locals := (mlInsert ctxt.locals vname { vshBd := sb })
                            last := .otherLast }
                        bind (staticCheckProg ctxt' prog) (fun pret =>
                          ret { exitsFun := pret.exitsFun
                                exitsLoop := pret.exitsLoop
                                last := pret.last
                                varDelta := mlDelete pret.varDelta vname
                                currLoc := pret.currLoc }))))))))
  | .assign .local vname exp =>
      bind (checkLocalVar ctxt vname) (fun vinf =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind
            (if !(shBdEqShapes vinf.vshBd eret.shBd) then
              error (.shapeErr (getShapeMismatchMsg
                (concat [ofString "expression assigned to local variable ", vname])
                (shBdToStr eret.shBd) (shBdToStr vinf.vshBd) ctxt.loc ctxt.scope))
            else ret ())
            (fun _ =>
              ret { exitsFun := false
                    exitsLoop := false
                    last := .otherLast
                    varDelta := (mlSingleton mlCompare vname
                      { vinf with vshBd := eret.shBd })
                    currLoc := ctxt.loc })))
  | .assign .global vname exp =>
      bind (checkGlobalVar ctxt vname) (fun vinf =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind
            (if !(shBdHasShape vinf.vshape eret.shBd) then
              error (.shapeErr (getShapeMismatchMsg
                (concat [ofString "expression assigned to global variable ", vname])
                (shBdToStr eret.shBd) (shapeToStrHOL vinf.vshape) ctxt.loc ctxt.scope))
            else ret ())
            (fun _ =>
              ret { exitsFun := false
                    exitsLoop := false
                    last := .otherLast
                    varDelta := mlEmpty mlCompare
                    currLoc := ctxt.loc })))
  | .call (some (some (.local, vname), hdl)) fname args =>
      bind (checkLocalVar ctxt vname) (fun vinf =>
        bind (checkFunName ctxt fname) (fun finf =>
          bind (staticCheckExps ctxt args) (fun esret =>
            bind (checkFuncArgs ctxt fname finf.params esret.shBds) (fun _ =>
              bind
                (if !(shBdHasShape finf.retShape vinf.vshBd) then
                  error (.shapeErr (getShapeMismatchMsg
                    (concat [ofString "result of function call ", fname,
                      ofString " assigned to local variable ", vname])
                    (shapeToStrHOL finf.retShape) (shBdToStr vinf.vshBd)
                    ctxt.loc ctxt.scope))
                else ret ())
                (fun _ =>
                  bind
                    (match hdl with
                      | none => ret ()
                      | some (eid, evar, prog) =>
                          bind
                            (match mlLookup ctxt.exns eid with
                              | none => error (.scopeErr (concat [ofString "exception ",
                                  eid, ofString " is not declared\n"]))
                              | some sh => ret sh)
                            (fun sh =>
                              bind (checkLocalVar ctxt evar) (fun evinf =>
                                bind
                                  (if !(shBdHasShape sh evinf.vshBd) then
                                    error (.shapeErr (concat [ofString "handler variable ",
                                      evar, ofString " does not match shape of exception ",
                                      eid, ofString "\n"]))
                                  else ret ())
                                  (fun _ =>
                                    bind
                                      (match shBdFromSh ctxt.structs .trusted sh with
                                        | some sb => ret sb
                                        | none => error (.scopeErr (getImplementationErrMsg
                                            implShapeMsg
                                            ctxt.loc ctxt.scope)))
                                      (fun sb =>
                                        bind
                                          (staticCheckProg
                                            { ctxt with locals :=
                                              (mlInsert ctxt.locals evar
                                                { evinf with vshBd := sb }) }
                                            prog)
                                          (fun _ => ret ()))))))
                    (fun _ =>
                      ret { exitsFun := false
                            exitsLoop := false
                            last := .otherLast
                            varDelta := (mlSingleton mlCompare vname
                              { vinf with vshBd := shBdFromBd .trusted vinf.vshBd })
                            currLoc := ctxt.loc }))))))
  | .call (some (some (.global, vname), hdl)) fname args =>
      bind (checkGlobalVar ctxt vname) (fun vinf =>
        bind (checkFunName ctxt fname) (fun finf =>
          bind (staticCheckExps ctxt args) (fun esret =>
            bind (checkFuncArgs ctxt fname finf.params esret.shBds) (fun _ =>
              bind
                (open Classical in
                  if ¬(vinf.vshape = finf.retShape) then
                    error (.shapeErr (getShapeMismatchMsg
                      (concat [ofString "result of function call ", fname,
                        ofString " assigned to global variable ", vname])
                      (shapeToStrHOL finf.retShape) (shapeToStrHOL vinf.vshape)
                      ctxt.loc ctxt.scope))
                  else ret ())
                (fun _ =>
                  bind
                    (match hdl with
                      | none => ret ()
                      | some (_eid, evar, prog) =>
                          bind (checkLocalVar ctxt evar) (fun evinf =>
                            bind
                              (staticCheckProg
                                { ctxt with locals :=
                                  (mlInsert ctxt.locals evar
                                    { evinf with vshBd := shBdFromBd .trusted evinf.vshBd }) }
                                prog)
                              (fun _ => ret ())))
                    (fun _ =>
                      ret { exitsFun := false
                            exitsLoop := false
                            last := .otherLast
                            varDelta := mlEmpty mlCompare
                            currLoc := ctxt.loc }))))))
  | .primitive vname pop es =>
      bind (checkLocalVar ctxt vname) (fun vinf =>
        bind (staticCheckExps ctxt es) (fun esret =>
          bind (checkPrimitiveArgs ctxt pop esret.shBds) (fun resSb =>
            bind
              (if !(shBdEqShapes vinf.vshBd resSb) then
                error (.shapeErr (getShapeMismatchMsg
                  (concat [ofString "result of primitive ", primopToStr pop,
                    ofString " assigned to local variable ", vname])
                  (shBdToStr resSb) (shBdToStr vinf.vshBd) ctxt.loc ctxt.scope))
              else ret ())
              (fun _ =>
                ret { exitsFun := false
                      exitsLoop := false
                      last := .otherLast
                      varDelta := (mlSingleton mlCompare vname
                        { vinf with vshBd := resSb })
                      currLoc := ctxt.loc }))))
  | .return exp =>
      bind (staticCheckExp ctxt exp) (fun eret =>
        bind
          (match ctxt.scope with
            | .funScope fname _ => checkFunName ctxt fname
            | _ => error (.genErr (getImplementationErrMsg
                (ofString "return found outside function scope") ctxt.loc ctxt.scope)))
          (fun finf =>
            bind
              (if !(shBdHasShape finf.retShape eret.shBd) then
                error (.shapeErr (getShapeMismatchMsg (ofString "expression to return")
                  (shBdToStr eret.shBd) (shapeToStrHOL finf.retShape) ctxt.loc ctxt.scope))
              else ret ())
              (fun _ =>
                ret { exitsFun := true
                      exitsLoop := false
                      last := .retLast
                      varDelta := mlEmpty mlCompare
                      currLoc := ctxt.loc })))
  | .call none fname args =>
      bind
        (match ctxt.scope with
          | .funScope caller _ => checkFunName ctxt caller
          | _ => error (.genErr (ofString "tail call found outside function scope")))
        (fun callerInf =>
          bind (checkFunName ctxt fname) (fun calleeInf =>
            bind (staticCheckExps ctxt args) (fun esret =>
              bind
                (open Classical in
                  if ¬(callerInf.retShape = calleeInf.retShape) then
                    error (.shapeErr (getShapeMismatchMsg
                      (concat [ofString "result of function call ", fname, ofString " to return"])
                      (shapeToStrHOL calleeInf.retShape) (shapeToStrHOL callerInf.retShape)
                      ctxt.loc ctxt.scope))
                  else ret ())
                (fun _ =>
                  bind (checkFuncArgs ctxt fname calleeInf.params esret.shBds) (fun _ =>
                    ret { exitsFun := true
                          exitsLoop := false
                          last := .tailLast
                          varDelta := mlEmpty mlCompare
                          currLoc := ctxt.loc })))))
  | .call (some (none, hdl)) fname args =>
      bind (checkFunName ctxt fname) (fun finf =>
        bind (staticCheckExps ctxt args) (fun esret =>
          bind (checkFuncArgs ctxt fname finf.params esret.shBds) (fun _ =>
            bind
              (match hdl with
                | none => ret ()
                | some (eid, evar, prog) =>
                    bind
                      (match mlLookup ctxt.exns eid with
                        | none => error (.scopeErr (concat [ofString "exception ", eid,
                            ofString " is not declared\n"]))
                        | some sh => ret sh)
                      (fun sh =>
                        bind (checkLocalVar ctxt evar) (fun evinf =>
                          bind
                            (if !(shBdHasShape sh evinf.vshBd) then
                              error (.shapeErr (concat [ofString "handler variable ", evar,
                                ofString " does not match shape of exception ", eid,
                                ofString "\n"]))
                            else ret ())
                            (fun _ =>
                              bind
                                (match shBdFromSh ctxt.structs .trusted sh with
                                  | some sb => ret sb
                                  | none => error (.scopeErr (getImplementationErrMsg
                                      implShapeMsg
                                      ctxt.loc ctxt.scope)))
                                (fun sb =>
                                  bind
                                    (staticCheckProg
                                      { ctxt with locals :=
                                        (mlInsert ctxt.locals evar
                                          { evinf with vshBd := sb }) }
                                      prog)
                                    (fun _ => ret ()))))))
              (fun _ =>
                ret { exitsFun := false
                      exitsLoop := false
                      last := .otherLast
                      varDelta := mlEmpty mlCompare
                      currLoc := ctxt.loc }))))
  | .extCall fname ptr1 len1 ptr2 len2 =>
      bind (staticCheckExps ctxt [ptr1, len1, ptr2, len2]) (fun esret =>
        bind
          (match esret.shBds.find? (fun sb => !(shBdHasShape .one sb)) with
            | some sb => error (.shapeErr (getNonWordMsg
                (concat [ofString "value for argument given to FFI ", fname])
                (shBdToStr sb) ctxt.loc ctxt.scope))
            | none => ret ())
          (fun _ =>
            ret { exitsFun := false
                  exitsLoop := false
                  last := .otherLast
                  varDelta := mlEmpty mlCompare
                  currLoc := ctxt.loc }))
  | .seq prog1 prog2 =>
      let (warnP1, ctxt1) := reachedWarnable prog1 ctxt
      bind
        (match warnP1 with
          | some ls => log (.warningErr (getUnreachMsg ctxt1.loc (lastToStr ls) ctxt1.scope))
          | none => ret ())
        (fun _ =>
          bind (staticCheckProg ctxt1 prog1) (fun pret1 =>
            let nextR := nextIsReachable ctxt1.isReachable pret1.last
            let ctxt2 : ContextHOL :=
              { ctxt1 with
                locals := seqLocInf ctxt1.locals pret1.varDelta
                isReachable := nextR
                last :=
                  if nextNowUnreachable ctxt1.isReachable nextR then pret1.last
                  else ctxt1.last
                loc := pret1.currLoc }
            let (warnP2, ctxt3) := reachedWarnable prog2 ctxt2
            bind
              (match warnP2 with
                | some ls => log (.warningErr (getUnreachMsg ctxt3.loc (lastToStr ls) ctxt1.scope))
                | none => ret ())
              (fun _ =>
                bind (staticCheckProg ctxt3 prog2) (fun pret2 =>
                  ret { exitsFun := pret1.exitsFun || pret2.exitsFun
                        exitsLoop := pret1.exitsLoop || pret2.exitsLoop
                        last := seqLastStmt pret1.last pret2.last
                        varDelta := seqLocInf pret1.varDelta pret2.varDelta
                        currLoc := pret2.currLoc }))))
  | .ite exp prog1 prog2 =>
      bind (staticCheckExp ctxt exp) (fun eret =>
        bind
          (if !(shBdHasShape .one eret.shBd) then
            error (.shapeErr (getNonWordMsg (ofString "if condition")
              (shBdToStr eret.shBd) ctxt.loc ctxt.scope))
          else ret ())
          (fun _ =>
            bind (staticCheckProg ctxt prog1) (fun pret1 =>
              bind (staticCheckProg { ctxt with loc := pret1.currLoc } prog2) (fun pret2 =>
                let doubleRet := pret1.exitsFun && pret2.exitsFun
                let doubleLoopExit := pret1.exitsLoop && pret2.exitsLoop
                ret { exitsFun := doubleRet
                      exitsLoop := doubleLoopExit
                      last := branchLastStmt doubleRet doubleLoopExit
                      varDelta := branchLocInf ctxt.locals pret1.varDelta pret2.varDelta
                      currLoc := pret2.currLoc }))))
  | .while exp prog =>
      bind (staticCheckExp ctxt exp) (fun eret =>
        bind
          (if !(shBdHasShape .one eret.shBd) then
            error (.shapeErr (getNonWordMsg (ofString "while condition")
              (shBdToStr eret.shBd) ctxt.loc ctxt.scope))
          else ret ())
          (fun _ =>
            bind (staticCheckProg { ctxt with inLoop := true } prog) (fun pret =>
              ret { exitsFun := false
                    exitsLoop := false
                    last := .otherLast
                    varDelta := branchLocInf ctxt.locals pret.varDelta
                      (mlEmpty mlCompare)
                    currLoc := ctxt.loc })))
  | .break =>
      bind
        (if !ctxt.inLoop then error (.genErr (getRogueMsg true ctxt.loc ctxt.scope))
        else ret ())
        (fun _ =>
          ret { exitsFun := false
                exitsLoop := true
                last := .breakLast
                varDelta := mlEmpty mlCompare
                currLoc := ctxt.loc })
  | .continue =>
      bind
        (if !ctxt.inLoop then error (.genErr (getRogueMsg false ctxt.loc ctxt.scope))
        else ret ())
        (fun _ =>
          ret { exitsFun := false
                exitsLoop := true
                last := .contLast
                varDelta := mlEmpty mlCompare
                currLoc := ctxt.loc })
  | .raise eid exp =>
      bind
        (match mlLookup ctxt.exns eid with
          | none => error (.scopeErr (concat [ofString "exception ", eid,
              ofString " is not declared\n"]))
          | some sh => ret sh)
        (fun sh =>
          bind (staticCheckExp ctxt exp) (fun eret =>
            bind
              (if !(shBdHasShape sh eret.shBd) then
                error (.shapeErr (concat [ofString "raised exception ", eid,
                  ofString " has wrong value shape\n"]))
              else ret ())
              (fun _ =>
                ret { exitsFun := true
                      exitsLoop := false
                      last := .raiseLast
                      varDelta := mlEmpty mlCompare
                      currLoc := ctxt.loc })))
  | .store addr exp =>
      bind (staticCheckExp ctxt addr) (fun aret =>
        bind (staticCheckExp ctxt exp) (fun _ =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .notBased => log (.warningErr
                  (getMemopMsg true false false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg true false true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              ret { exitsFun := false
                    exitsLoop := false
                    last := .otherLast
                    varDelta := mlEmpty mlCompare
                    currLoc := ctxt.loc })))
  | .store32 addr exp =>
      bind (staticCheckExp ctxt addr) (fun aret =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .notBased => log (.warningErr
                  (getMemopMsg true false false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg true false true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              bind
                (if !(shBdHasShape .one eret.shBd) then
                  error (.shapeErr (getNonWordMsg (ofString "store value")
                    (shBdToStr eret.shBd) ctxt.loc ctxt.scope))
                else ret ())
                (fun _ =>
                  ret { exitsFun := false
                        exitsLoop := false
                        last := .otherLast
                        varDelta := mlEmpty mlCompare
                        currLoc := ctxt.loc }))))
  | .storeByte addr exp =>
      bind (staticCheckExp ctxt addr) (fun aret =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .notBased => log (.warningErr
                  (getMemopMsg true false false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg true false true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              bind
                (if !(shBdHasShape .one eret.shBd) then
                  error (.shapeErr (getNonWordMsg (ofString "store value")
                    (shBdToStr eret.shBd) ctxt.loc ctxt.scope))
                else ret ())
                (fun _ =>
                  ret { exitsFun := false
                        exitsLoop := false
                        last := .otherLast
                        varDelta := mlEmpty mlCompare
                        currLoc := ctxt.loc }))))
  | .shMemLoad _ .local vname addr =>
      bind (checkLocalVar ctxt vname) (fun vinf =>
        bind (staticCheckExp ctxt addr) (fun aret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .based => log (.warningErr
                  (getMemopMsg false true false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg false true true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              bind
                (if !(shBdHasShape .one vinf.vshBd) then
                  error (.shapeErr (getNonWordMsg (ofString "load variable")
                    (shBdToStr vinf.vshBd) ctxt.loc ctxt.scope))
                else ret ())
                (fun _ =>
                  ret { exitsFun := false
                        exitsLoop := false
                        last := .otherLast
                        varDelta := (mlSingleton mlCompare vname
                          { vinf with vshBd := shBdFromBd .trusted vinf.vshBd })
                        currLoc := ctxt.loc }))))
  | .shMemLoad _ .global vname addr =>
      bind (checkGlobalVar ctxt vname) (fun vinf =>
        bind (staticCheckExp ctxt addr) (fun aret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "load address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .based => log (.warningErr
                  (getMemopMsg false true false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg false true true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              bind
                (open Classical in
                  if ¬(.one = vinf.vshape) then
                    error (.shapeErr (getNonWordMsg (ofString "load variable")
                      (shapeToStrHOL vinf.vshape) ctxt.loc ctxt.scope))
                  else ret ())
                (fun _ =>
                  ret { exitsFun := false
                        exitsLoop := false
                        last := .otherLast
                        varDelta := mlEmpty mlCompare
                        currLoc := ctxt.loc }))))
  | .shMemStore _ addr exp =>
      bind (staticCheckExp ctxt addr) (fun aret =>
        bind (staticCheckExp ctxt exp) (fun eret =>
          bind
            (match aret.shBd with
              | .structB _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .namedB _ _ => error (.shapeErr (getNonWordMsg
                  (ofString "store address") (shBdToStr aret.shBd) ctxt.loc ctxt.scope))
              | .wordB .based => log (.warningErr
                  (getMemopMsg false false false ctxt.loc ctxt.scope))
              | .wordB .notTrusted => log (.warningErr
                  (getMemopMsg false false true ctxt.loc ctxt.scope))
              | _ => ret ())
            (fun _ =>
              bind
                (if !(shBdHasShape .one eret.shBd) then
                  error (.shapeErr (getNonWordMsg (ofString "store value")
                    (shBdToStr eret.shBd) ctxt.loc ctxt.scope))
                else ret ())
                (fun _ =>
                  ret { exitsFun := false
                        exitsLoop := false
                        last := .otherLast
                        varDelta := mlEmpty mlCompare
                        currLoc := ctxt.loc }))))
  | .tick =>
      ret { exitsFun := false
            exitsLoop := false
            last := .invisLast
            varDelta := mlEmpty mlCompare
            currLoc := ctxt.loc }
  | .annot tag str =>
      let loc :=
        if tag = ofString "location" then
          concat [ofString "AT ", str, ofString ": "]
        else ctxt.loc
      ret { exitsFun := false
            exitsLoop := false
            last := .invisLast
            varDelta := mlEmpty mlCompare
            currLoc := loc }
  termination_by p => sizeOf p
  decreasing_by
    all_goals simp_wf
    any_goals omega

/-- Exact port of HOL `static_check_progs_def` (`panStaticScript.sml:1766-1814`):
    check every function body against the contexts built by
    `static_check_decls`, rejecting a body with a branch missing its return.
    HOL's `UNZIP fi.params` is the pair-let on `List.unzip`, `OPT_MMAP` the
    reviewed `List.mapM`, and `FOLDL` over the parameter list the `List.foldl`
    that inserts each parameter's shaped basedness. -/
@[hol "cakeml/pancake/panStaticScript.sml" "static_check_progs_def"]
noncomputable def staticCheckProgs {width : Nat} [NeZero width]
    (fctxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS FuncInfoHOL)
    (gctxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS GlobalInfoHOL)
    (sctxt : List (MlS × StructInfoHOLExact))
    (ectxt : Flapjack.Basis.Pure.Mlmap.Mlmap MlS ShapeHOL) :
    List (DeclHOL width) → M Unit StaterrHOL StaterrHOL
  | [] => ret ()
  | .name _ _ :: decls => staticCheckProgs fctxt gctxt sctxt ectxt decls
  | .exnDecl _ _ :: decls => staticCheckProgs fctxt gctxt sctxt ectxt decls
  | .decl _ _ _ :: decls => staticCheckProgs fctxt gctxt sctxt ectxt decls
  | .function fi :: decls =>
      let (paramNames, paramShapes) := fi.params.unzip
      bind
        (match List.mapM (shBdFromSh sctxt .trusted) paramShapes with
          | some sbs => ret (paramNames.zip sbs)
          | none => error (.scopeErr (getImplementationErrMsg
              implShapeMsg (ofString "") (.funScope fi.name (ofString "")))))
        (fun paramSbs =>
          let ctxt : ContextHOL :=
            { locals := List.foldl
                (fun m p => Flapjack.Basis.Pure.Mlmap.insert m p.1 { vshBd := p.2 })
                (Flapjack.Basis.Pure.Mlmap.empty mlCompare)
                paramSbs
              globals := gctxt
              exns := ectxt
              funcs := fctxt
              structs := sctxt
              scope := .funScope fi.name (ofString "")
              inLoop := false
              isReachable := .isReach
              last := .invisLast
              loc := ofString "" }
          bind (staticCheckProg ctxt fi.body) (fun progRet =>
            bind
              (if !(progRet.exitsFun) then
                error (.genErr (concat [ofString "branches missing return statement in ",
                  getScopeDesc (.funScope fi.name (ofString "")), ofString "\n"]))
              else ret ())
              (fun _ => staticCheckProgs fctxt gctxt sctxt ectxt decls)))
  termination_by ds => sizeOf ds
  decreasing_by
    all_goals simp_wf
    any_goals omega

/-- Exact port of HOL `static_check_def` (`panStaticScript.sml:1983-1994`): build
    the struct context with `static_check_names`, then the function, global and
    exception contexts with `static_check_decls` over three empty `mlmap`s, and
    check every function body with `static_check_progs`. -/
@[hol "cakeml/pancake/panStaticScript.sml" "static_check_def"]
noncomputable def staticCheck {width : Nat} [NeZero width]
    (decls : List (DeclHOL width)) : M Unit StaterrHOL StaterrHOL :=
  bind (staticCheckNames [] decls) (fun sctxt =>
    bind
      (staticCheckDecls
        (Flapjack.Basis.Pure.Mlmap.empty mlCompare)
        (Flapjack.Basis.Pure.Mlmap.empty mlCompare)
        sctxt
        (Flapjack.Basis.Pure.Mlmap.empty mlCompare)
        decls)
      (fun (fctxt, gctxt, ectxt) => staticCheckProgs fctxt gctxt sctxt ectxt decls))

end Flapjack.Pancake.PanStaticHOL
