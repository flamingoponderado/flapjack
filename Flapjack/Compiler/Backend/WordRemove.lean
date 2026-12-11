module

public import Flapjack.HolRef
public import Flapjack.Pancake.WordLang

@[expose] public section

/-!
# `word_remove`: removing `MustTerminate`

Counterpart of `cakeml/compiler/backend/word_removeScript.sml`. The executed
allocator pipeline runs this native pass after allocation through its codec.
Totality of that codec on native allocator output remains tracked separately.
-/

namespace Flapjack.Compiler.Backend.WordRemove

/-- Exact HOL `remove_must_terminate_def` (`word_removeScript.sml:16-31`), clause by
clause with HOL's final catchall: `MustTerminate p` is replaced by its body, and
the recursion descends through `Seq`, `If`, both `Call` bodies and `Loop`. -/
@[hol "cakeml/compiler/backend/word_removeScript.sml" "remove_must_terminate_def"
  (words_as_type_indexed_bitvec)]
def removeMustTerminate {width : Nat} [NeZero width] :
    WordLangProgHOL (BitVec width) → WordLangProgHOL (BitVec width)
  | .seq p0 p1 => .seq (removeMustTerminate p0) (removeMustTerminate p1)
  | .ite cmp r1 ri e2 e3 => .ite cmp r1 ri (removeMustTerminate e2) (removeMustTerminate e3)
  | .mustTerminate p => removeMustTerminate p
  | .call ret dest args h =>
      let ret := match ret with
        | none => none
        | some (v, cutset, retHandler, l1, l2) =>
            some (v, cutset, removeMustTerminate retHandler, l1, l2)
      let h := match h with
        | none => none
        | some (v, prog, l1, l2) => some (v, removeMustTerminate prog, l1, l2)
      .call ret dest args h
  | .loop names body exitNames => .loop names (removeMustTerminate body) exitNames
  | prog => prog

/-- HOL `remove_must_terminate_pmatch` (`word_removeScript.sml:33`): the
    removal pass written in the original `pmatch` form, including both nested
    `Call` handler matches. -/
@[hol "cakeml/compiler/backend/word_removeScript.sml" "remove_must_terminate_pmatch"
  (words_as_type_indexed_bitvec)]
theorem removeMustTerminate_pmatch {width : Nat} [NeZero width]
    (prog : WordLangProgHOL (BitVec width)) :
    removeMustTerminate prog = (match prog with
      | .seq p0 p1 => .seq (removeMustTerminate p0) (removeMustTerminate p1)
      | .ite cmp r1 ri e2 e3 =>
          .ite cmp r1 ri (removeMustTerminate e2) (removeMustTerminate e3)
      | .mustTerminate p => removeMustTerminate p
      | .call ret dest args h =>
          (let ret := match ret with
            | none => none
            | some (v, cutset, retHandler, l1, l2) =>
                some (v, cutset, removeMustTerminate retHandler, l1, l2)
          let h := match h with
            | none => none
            | some (v, prog, l1, l2) => some (v, removeMustTerminate prog, l1, l2)
          .call ret dest args h)
      | .loop names body exitNames => .loop names (removeMustTerminate body) exitNames
      | prog => prog) := by
  cases prog with
  | skip => rfl
  | move _ _ => rfl
  | inst _ => rfl
  | assign _ _ => rfl
  | get _ _ => rfl
  | set _ _ => rfl
  | store _ _ => rfl
  | mustTerminate _ => rfl
  | call r t a h =>
    cases r with
    | none =>
      cases h with
      | none => rfl
      | some x => rfl
    | some x =>
      cases h with
      | none => rfl
      | some y => rfl
  | seq _ _ => rfl
  | ite _ _ _ _ _ => rfl
  | loop _ _ _ => rfl
  | alloc _ _ => rfl
  | storeConsts _ _ _ _ _ => rfl
  | raise _ => rfl
  | «return» _ _ => rfl
  | «break» _ => rfl
  | «continue» _ => rfl
  | tick => rfl
  | opCurrHeap _ _ _ => rfl
  | locValue _ _ => rfl
  | install _ _ _ _ _ => rfl
  | codeBufferWrite _ _ => rfl
  | dataBufferWrite _ _ => rfl
  | ffi _ _ _ _ _ _ => rfl
  | shareInst _ _ _ => rfl

end Flapjack.Compiler.Backend.WordRemove
