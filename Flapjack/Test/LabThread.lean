module

public import Flapjack.Compiler.Backend.LabThread
public import Flapjack.Compiler.Encoders.X64.Target
import all Flapjack.Compiler.Backend.LabThread
import all Flapjack.Compiler.Backend.LabLang
import all Flapjack.Compiler.Encoders.Asm

@[expose] public section

/-! A jump to a jump goes to the final target (`LabThread`, `docs/TURBO-OPTIMIZATIONS.md` item 18). -/
namespace Flapjack.Test.LabThread
open Flapjack Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabThread
open Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.X64

/-- The kind of a line and its label, enough to compare. -/
private def view (code : List (Section (CodeLine 64))) : List (Nat × List (Nat × Nat × Nat)) :=
  code.map fun sec => (sec.sectionId, sec.lines.map fun
    | .label s l _ => (0, s, l)
    | .labAsm (.jump (.lab s l)) _ _ _ => (1, s, l)
    | .labAsm (.jumpCmp _ _ _ (.lab s l)) _ _ _ => (2, s, l)
    | .labAsm (.call (.lab s l)) _ _ _ => (3, s, l)
    | .labAsm (.locValue _ (.lab s l)) _ _ _ => (4, s, l)
    | _ => (5, 0, 0))

private def lab (s l : Nat) : CodeLine 64 := .label s l 0
private def jump (s l : Nat) : CodeLine 64 := .labAsm (.jump (.lab s l)) 0 [] 0
private def branch (s l : Nat) : CodeLine 64 := .labAsm (.jumpCmp .equal 1 (.imm 0) (.lab s l)) 0 [] 0
private def call (s l : Nat) : CodeLine 64 := .labAsm (.call (.lab s l)) 0 [] 0
private def address (s l : Nat) : CodeLine 64 := .labAsm (.locValue 2 (.lab s l)) 0 [] 0
private def set (n : Nat) : CodeLine 64 := .asm (.asmi (.inst (.const n 7))) [] 0
private def halt : CodeLine 64 := .labAsm .halt 0 [] 0
private def install : CodeLine 64 := .labAsm .install 0 [] 0

/-- Two skipped jumps, over a section boundary; addresses and calls keep their label. -/
example : view (threadJumps [⟨1, [branch 1 1, jump 1 1, call 1 1, address 1 1, lab 1 1, lab 1 2, jump 2 1]⟩,
      ⟨2, [set 1, lab 2 1, jump 2 2, set 2, lab 2 2, halt]⟩]) =
  view [⟨1, [branch 2 2, jump 2 2, call 1 1, address 1 1, lab 1 1, lab 1 2, jump 2 2]⟩,
      ⟨2, [set 1, lab 2 1, jump 2 2, set 2, lab 2 2, halt]⟩] := by
  decide +kernel

/-- A loop of jumps, and a jump into it, stay. -/
example : let code : List (Section (CodeLine 64)) := [⟨1, [branch 1 3, lab 1 1, jump 1 2, lab 1 2, jump 1 1, lab 1 3, jump 1 1, lab 1 4,
      jump 1 4]⟩]
    view (threadJumps code) = view code := by
  decide +kernel

/-- The start of a section (label 0), a missing label and the end of the code are not followed. -/
example : let code : List (Section (CodeLine 64)) := [⟨1, [jump 2 0, jump 3 1, jump 2 1]⟩, ⟨2, [jump 1 1, lab 2 1]⟩]
    view (threadJumps code) = view code := by
  decide +kernel

/-- Of two equal labels the first counts, as in `locToPc`. -/
example : view (threadJumps [⟨1, [jump 1 1, lab 1 1, halt, lab 1 1, jump 1 2, lab 1 2, halt]⟩]) =
  view [⟨1, [jump 1 1, lab 1 1, halt, lab 1 1, jump 1 2, lab 1 2, halt]⟩] := by
  decide +kernel

/-- Code that installs code is left alone. -/
example : let code : List (Section (CodeLine 64)) := [⟨1, [jump 1 1, lab 1 1, jump 1 2, lab 1 2, install]⟩]
    view (prepare x64Config 0 code) = view code := by
  decide +kernel

end Flapjack.Test.LabThread
