module

public import Flapjack.Pancake.WordLang

@[expose] public section

namespace Flapjack.WordAlloc

/-- Literal preference collection over the native program. Move priority and
pair order are retained and an arbitrary initial accumulator is preserved.
The exceptional handler precedes the returning handler in the output; calls
without a return contribute no preferences, even with a handler. This native
collector does not replace the executed allocator. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "get_prefs_def"
  (words_as_type_indexed_bitvec)]
def getPrefs {width : Nat} [NeZero width] :
    WordLangProgHOL (BitVec width) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | .move priority moves, accumulator =>
      moves.map (fun (x, y) => (priority, x, y)) ++ accumulator
  | .mustTerminate body, accumulator => getPrefs body accumulator
  | .seq first second, accumulator => getPrefs first (getPrefs second accumulator)
  | .ite _ _ _ first second, accumulator => getPrefs first (getPrefs second accumulator)
  | .call (some (_, _, returned, _, _)) _ _ handler, accumulator =>
      match handler with
      | none => getPrefs returned accumulator
      | some (_, body, _, _) => getPrefs body (getPrefs returned accumulator)
  | .loop _ body _, accumulator => getPrefs body accumulator
  | _, accumulator => accumulator

/-- HOL `get_prefs_pmatch` (`word_allocScript.sml:1219`): the preference
    collection in the original `pmatch` form, clause for clause with the
    reviewed `get_prefs_def` row. -/
@[hol "cakeml/compiler/backend/word_allocScript.sml" "get_prefs_pmatch"
  (words_as_type_indexed_bitvec)]
theorem getPrefs_pmatch {width : Nat} [NeZero width]
    (s : WordLangProgHOL (BitVec width)) (acc : List (Nat × Nat × Nat)) :
    getPrefs s acc = (match s with
      | .move priority moves => moves.map (fun (x, y) => (priority, x, y)) ++ acc
      | .mustTerminate body => getPrefs body acc
      | .seq first second => getPrefs first (getPrefs second acc)
      | .ite _ _ _ first second => getPrefs first (getPrefs second acc)
      | .call (some (_, _, returned, _, _)) _ _ none => getPrefs returned acc
      | .call (some (_, _, returned, _, _)) _ _ (some (_, body, _, _)) =>
          getPrefs body (getPrefs returned acc)
      | .loop _ body _ => getPrefs body acc
      | _ => acc) := by
  rw [getPrefs.eq_def]
  cases s
  case call ret target args handler =>
    cases ret with
    | none => rfl
    | some r =>
      cases handler with
      | none => rfl
      | some h => rfl
  all_goals rfl

end Flapjack.WordAlloc
