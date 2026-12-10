module

public import Flapjack.Compiler.Backend.WordAlloc.SSAFixInconsistencies
public import Flapjack.Compiler.Backend.WordAlloc.SSASetup

@[expose] public section

/-!
# word_alloc SSA renaming helpers

Literal ports of `word_allocScript.sml:285-345`: `list_next_var_rename_move`,
`force_rename`, `mk_prio`, `ssa_reconcile` and `loop_setup`, over native
`WordLangProgHOL (BitVec width)` (positive width) and `Spt` maps. HOL `ZIP` is
`List.zip`; every `ZIP` here pairs two lists of equal length (a list and its
renaming), where HOL's `ZIP` is specified. `Move0` is `Move 0`. HOL `el = Skip`
is a match on `.skip`. The executed allocator uses `forceRename`, `ssaReconcile` and
`listNextVarRenameMove` through the checked codecs in `SSAStateRoute` and
`ProductionSSAStateRoute`. The production `mkPrio` and `loopSetup` replacements
remain part of the open full native SSA migration.
-/

namespace Flapjack.Compiler.Backend.WordAlloc

/-- Literal `list_next_var_rename_move` (`word_allocScript.sml:285-290`). -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "list_next_var_rename_move_def"
  (words_as_type_indexed_bitvec)]
def listNextVarRenameMove {width : Nat} [NeZero width] (ssa : Spt Nat) (n : Nat)
    (ls : List Nat) : WordLangProgHOL (BitVec width) × Spt Nat × Nat :=
  let curLs := ls.map (optionLookup ssa)
  let (newLs, ssa', n') := listNextVarRename ls ssa n
  (.move 0 (newLs.zip curLs), ssa', n')

/-- Literal `force_rename` (`word_allocScript.sml:294-298`). -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "force_rename_def"]
def forceRename {α : Type} : List (Nat × α) → Spt α → Spt α
  | [], ssa => ssa
  | (x, y) :: xs, ssa => forceRename xs (sptInsert x y ssa)

/-- Literal `mk_prio` (`word_allocScript.sml:300-305`): prefer the branch that
is literally `Skip`. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "mk_prio_def"
  (words_as_type_indexed_bitvec)]
def mkPrio {width : Nat} [NeZero width] (el er : WordLangProgHOL (BitVec width)) :
    Option (Unit ⊕ Unit) :=
  match el with
  | .skip => some (.inl ())
  | _ =>
    match er with
    | .skip => some (.inr ())
    | _ => none

/-- Literal `ssa_reconcile` (`word_allocScript.sml:318-326`): moves from the
current to the target renaming for the keys of `ns` present in the current map,
dropping identity moves. The key set's payload type is arbitrary, as in HOL. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "ssa_reconcile_def"
  (words_as_type_indexed_bitvec)]
def ssaReconcile {width : Nat} [NeZero width] {β : Type} (curSsa tgtSsa : Spt Nat)
    (ns : Spt β) : WordLangProgHOL (BitVec width) :=
  let vars := (sptToAList ns).map Prod.fst
  let moves := ((vars.map fun v =>
      match sptLookup v curSsa with
      | none => []
      | some curV => [(optionLookup tgtSsa v, curV)]).flatten).filter
    (fun (a, b) => decide (a ≠ b))
  if moves = [] then .skip else .move 1 moves

/-- Literal `loop_setup` (`word_allocScript.sml:332-345`). -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "loop_setup_def"
  (words_as_type_indexed_bitvec)]
def loopSetup {width : Nat} [NeZero width] (names exitNames : Spt Unit) (ssa : Spt Nat)
    (na : Nat) : WordLangProgHOL (BitVec width) × Spt Nat × Nat :=
  let allVarsLs := (sptToAList (sptUnion names exitNames)).map Prod.fst
  let extendLs := allVarsLs.filter fun v => (sptLookup v ssa).isNone
  let refreshLs := allVarsLs.filter fun v => (sptLookup v ssa).isSome
  let (freshPosLs, ssaExt, naExt) := listNextVarRename extendLs ssa na
  let fakeProg := (freshPosLs.map fun r => fakeMove r).foldr .seq .skip
  let (refreshMov, ssaRefreshed, naRefreshed) :=
    listNextVarRenameMove ssaExt naExt refreshLs
  (.seq fakeProg refreshMov, ssaRefreshed, naRefreshed)

/-- turbo: variables a word program may write or the SSA pass may rename,
over-approximated.  Calls, `alloc`, `install` and `ffi` count every variable
of their cutsets (the SSA pass renames those across the call).  Every
`inst` counts every integer register it mentions as a destination. -/
def progWrites {width : Nat} [NeZero width] :
    WordLangProgHOL (BitVec width) → List Nat
  | .move _ moves => moves.map Prod.fst
  | .inst (.const r _) => [r]
  | .inst (.arith (.binop _ r _ _)) | .inst (.arith (.shift _ r _ _))
  | .inst (.arith (.div r _ _)) => [r]
  | .inst (.arith (.longMul r1 r2 _ _)) | .inst (.arith (.longDiv r1 r2 _ _ _))
  | .inst (.arith (.addCarry r1 r2 _ _)) | .inst (.arith (.addOverflow r1 r2 _ _))
  | .inst (.arith (.subOverflow r1 r2 _ _)) => [r1, r2]
  | .inst (.mem _ r _) => [r]
  | .inst (.fp (.fpLess r _ _)) | .inst (.fp (.fpLessEqual r _ _))
  | .inst (.fp (.fpEqual r _ _)) => [r]
  | .inst (.fp (.fpMovToReg r1 r2 _)) => [r1, r2]
  | .inst _ => []
  | .assign n _ | .get n _ | .opCurrHeap _ n _ | .locValue n _ | .shareInst _ n _ => [n]
  | .alloc n cs => n :: (sptToAList (sptUnion cs.1 cs.2)).map Prod.fst
  | .storeConsts a b c d _ => [a, b, c, d]
  | .install a b c d cs => a :: b :: c :: d :: (sptToAList (sptUnion cs.1 cs.2)).map Prod.fst
  | .ffi _ _ _ _ _ cs => (sptToAList (sptUnion cs.1 cs.2)).map Prod.fst
  | .mustTerminate p => progWrites p
  | .seq p q | .ite _ _ _ p q => progWrites p ++ progWrites q
  | .loop _ p _ => progWrites p
  | .call returns _ _ handler =>
      (match returns with
       | none => []
       | some (vs, cs, retHandler, _, _) =>
           vs ++ (sptToAList (sptUnion cs.1 cs.2)).map Prod.fst ++ progWrites retHandler) ++
      (match handler with
       | none => []
       | some (n, h, _, _) => n :: progWrites h)
  | _ => []

/-- turbo: a live variable whose SSA name `loopSetupW` keeps: the body cannot
write it and no other live variable has the same SSA name. -/
def loopKeep (writes allVarsLs : List Nat) (ssa : Spt Nat) (v : Nat) : Bool :=
  !writes.contains v && (sptLookup v ssa).isSome &&
    allVarsLs.all fun w => w == v || sptLookup w ssa != sptLookup v ssa

/-- turbo: `loopSetup` that keeps the SSA name of a live variable the body
cannot write (`writes` over-approximates the body's writes) when no other live
variable has the same SSA name, so the entry map stays injective on the live
variables; the back edge then needs no reconciling move for it.  Every other
live variable is refreshed as in `loopSetup`. -/
def loopSetupW {width : Nat} [NeZero width] (writes : List Nat)
    (names exitNames : Spt Unit) (ssa : Spt Nat)
    (na : Nat) : WordLangProgHOL (BitVec width) × Spt Nat × Nat :=
  let allVarsLs := (sptToAList (sptUnion names exitNames)).map Prod.fst
  let extendLs := allVarsLs.filter fun v => (sptLookup v ssa).isNone
  let refreshLs := allVarsLs.filter fun v =>
    (sptLookup v ssa).isSome && !loopKeep writes allVarsLs ssa v
  let (freshPosLs, ssaExt, naExt) := listNextVarRename extendLs ssa na
  let fakeProg := (freshPosLs.map fun r => fakeMove r).foldr .seq .skip
  let (refreshMov, ssaRefreshed, naRefreshed) :=
    listNextVarRenameMove ssaExt naExt refreshLs
  (.seq fakeProg refreshMov, ssaRefreshed, naRefreshed)

end Flapjack.Compiler.Backend.WordAlloc
