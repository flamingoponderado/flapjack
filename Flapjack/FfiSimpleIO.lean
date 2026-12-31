module

public import Flapjack.FfiHOL
public import Flapjack.Misc.LList

@[expose] public section

/-!
Source-shaped port of `cakeml/semantics/ffi/simpleIOScript.sml`.
-/

namespace Flapjack

open Classical Flapjack.Basis.Pure.MlString

/-- HOL `Datatype: simpleIO` (`simpleIOScript.sml:8-10`) has record fields
    `input` and `output : word8 llist`. `word8` is fixed `BitVec 8` and HOL's
    `llist` is `HolLList`, preserving field order. Length note: HOL is 3 lines
    (8-10), Lean is 4 lines. -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "simpleIO"]
structure SimpleIO where
  input : HolLList (BitVec 8)
  output : HolLList (BitVec 8)

set_option linter.unusedVariables false in
/-- Original `isEof_def` (`simpleIOScript.sml:12-16`): an empty input list
    finalises with `FFI_failed`, otherwise return a single flag byte before the
    remaining input. `[||]` is `HolLList.lnil`. Length note: HOL is 6 lines
    (12-17), Lean is 7 lines (about 1.2x). -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "isEof_def"]
noncomputable def simpleIOIsEof (st : SimpleIO)
    (conf input : List (BitVec 8)) : HolOracleResult SimpleIO :=
  match input with
  | [] => .final .failed
  | x :: xs =>
      .ret st (((if st.input = HolLList.lnil then (1 : BitVec 8) else 0) :: xs))

set_option linter.unusedVariables false in
/-- Original `getChar_def` (`simpleIOScript.sml:19-27`): consume the head of
    the input lazy list and return it before the remaining input. `LHD`/`LTL`
    are `HolLList.lhd`/`HolLList.ltl` and `THE` is `holThe` with the lazy-list
    type's own inhabitedness supplied locally. Length note: HOL is 10 lines
    (19-28), Lean is 11 lines (about 1.1x). -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "getChar_def"]
noncomputable def simpleIOGetChar (st : SimpleIO)
    (conf input : List (BitVec 8)) : HolOracleResult SimpleIO :=
  letI : Nonempty (HolLList (BitVec 8)) := ⟨HolLList.lnil⟩
  match input with
  | [] => .final .failed
  | x :: xs =>
      match HolLList.lhd st.input with
      | none => .final .failed
      | some y =>
          .ret { st with input := holThe (HolLList.ltl st.input) } (y :: xs)

set_option linter.unusedVariables false in
/-- Original `putChar_def` (`simpleIOScript.sml:30-34`): prepend the first
    input byte to the output lazy list and return the input unchanged. `x:::xs`
    is `HolLList.lcons x xs`. Length note: HOL is 6 lines (30-35), Lean is 6
    lines (1.0x). -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "putChar_def"]
def simpleIOPutChar (st : SimpleIO) (conf input : List (BitVec 8)) :
    HolOracleResult SimpleIO :=
  match input with
  | [] => .final .failed
  | x :: _ => .ret { st with output := HolLList.lcons x st.output } input

set_option linter.unusedVariables false in
/-- Original `exit_def` (`simpleIOScript.sml:37-38`): always finalises with
    `FFI_diverged`, with the result-state type independent, as in HOL. Length
    note: HOL is 3 lines (37-39), Lean is 4 lines (about 1.3x). -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "exit_def"]
def simpleIOExit {α : Type} (st : SimpleIO) (conf input : List (BitVec 8)) :
    HolOracleResult α :=
  .final .diverged

set_option linter.unusedVariables false in
/-- Original `simpleIO_oracle_def` (`simpleIOScript.sml:41-48`): dispatch the
    external-call name string to the four simple IO oracles, with `FFI_failed`
    for an unknown name. HOL `string` is a `char list`, rendered as
    `List HolChar`, and literals use `(ofString ...).explode`. Length note: HOL
    is 8 lines (41-48), Lean is 8 lines (1.0x). -/
@[hol "cakeml/semantics/ffi/simpleIOScript.sml" "simpleIO_oracle_def"]
noncomputable def simpleIOOracle (s : List HolChar) (st : SimpleIO)
    (conf input : List (BitVec 8)) : HolOracleResult SimpleIO :=
  if s = (ofString "isEof").explode then simpleIOIsEof st conf input
  else if s = (ofString "getChar").explode then simpleIOGetChar st conf input
  else if s = (ofString "putChar").explode then simpleIOPutChar st conf input
  else if s = (ofString "exit").explode then simpleIOExit st conf input
  else .final .failed

end Flapjack
