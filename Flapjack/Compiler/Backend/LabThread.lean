module

public import Flapjack.Compiler.Backend.LabFilter
public import Flapjack.Compiler.Backend.LabAddr
public import Flapjack.Misc.Sptree

@[expose] public section

/-!
# A jump to a jump goes to the final target

`threadJumps` changes the target of a `Jump` or `JumpCmp`: if the first instruction after
the label is a `Jump` as well, the label of that one is taken, and so on. The code between
stays where it is, no label moves, and `Call`, `LocValue` and code addresses
are left alone. Flapjack pass, not in CakeML (`docs/TURBO-OPTIMIZATIONS.md` item 18).

`follow` has a bound. A jump whose chain is longer than that, which includes every jump
that leads into a loop of jumps, keeps its target.
-/

namespace Flapjack.Compiler.Backend.LabThread

open Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString
open Flapjack

/-- A line of code at the carriers of `lab_to_target`. -/
abbrev CodeLine (width : Nat) [NeZero width] :=
  Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
    (AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)

/-- For a label, the target of the `Jump` that is the first instruction after it, if it is one. -/
abbrev JumpMap := Spt (Spt (Option Lab))

def JumpMap.find (jumps : JumpMap) (sectionId labelId : Nat) : Option Lab :=
  match sptLookup sectionId jumps with
  | none => none
  | some labels => (sptLookup labelId labels).getD none

def JumpMap.note (jumps : JumpMap) (sectionId labelId : Nat) (target : Option Lab) : JumpMap :=
  sptInsert sectionId
    (sptInsert labelId target ((sptLookup sectionId jumps).getD .ln)) jumps

/-- One line, for a traversal from the last line to the first. The second component is the
target if the next instruction is a `Jump`. A label 0 stands for the start of its
section, whatever lines are there, so it is left out. -/
def noteLine {width : Nat} [NeZero width] (line : CodeLine width)
    (acc : JumpMap × Option Lab) : JumpMap × Option Lab :=
  match line with
  | .label sectionId labelId _ =>
      (if labelId = 0 then acc.1 else acc.1.note sectionId labelId acc.2, acc.2)
  | .labAsm (.jump target) _ _ _ => (acc.1, some target)
  | _ => (acc.1, none)

def jumpMap {width : Nat} [NeZero width] (code : List (Section (CodeLine width))) : JumpMap :=
  code.foldr (fun sec jumps => (sec.lines.foldr noteLine (jumps, none)).1) .ln

/-- The end of a chain of jumps, `none` if it has more than `bound` of them. -/
def follow (jumps : JumpMap) : Nat → Lab → Option Lab
  | 0, _ => none
  | bound + 1, .lab sectionId labelId =>
      match jumps.find sectionId labelId with
      | some target => follow jumps bound target
      | none => some (.lab sectionId labelId)

def finalTarget (jumps : JumpMap) (target : Lab) : Lab :=
  (follow jumps 32 target).getD target

def threadLine {width : Nat} [NeZero width] (jumps : JumpMap) : CodeLine width → CodeLine width
  | .labAsm (.jump target) w bytes len => .labAsm (.jump (finalTarget jumps target)) w bytes len
  | .labAsm (.jumpCmp cmp register operand target) w bytes len =>
      .labAsm (.jumpCmp cmp register operand (finalTarget jumps target)) w bytes len
  | line => line

/-- Change every line, keep the sections. -/
def mapLines {width : Nat} [NeZero width] (change : CodeLine width → CodeLine width)
    (code : List (Section (CodeLine width))) : List (Section (CodeLine width)) :=
  code.map fun sec => ⟨sec.sectionId, sec.lines.map change⟩

/-- The pass. -/
def threadJumps {width : Nat} [NeZero width] (code : List (Section (CodeLine width))) :
    List (Section (CodeLine width)) :=
  let jumps := jumpMap code
  mapLines (threadLine jumps) code

def isInstall {width : Nat} [NeZero width] : CodeLine width → Bool
  | .labAsm .install _ _ _ => true
  | _ => false

/-- Code that installs more code is left alone: a label could be defined again there, and the
correctness proof leaves that out. -/
def thread {width : Nat} [NeZero width] (code : List (Section (CodeLine width))) :
    List (Section (CodeLine width)) :=
  if code.any fun sec => sec.lines.any isInstall then code else threadJumps code

/-- What `lab_to_target` does before it computes positions. `LabFuse` looks for lines next to each
other, so the `Skip`s that `LabAddr` leaves are removed before it; the last filter removes its own.
`foreign` has registers that no FFI call reads. -/
def prepare {width : Nat} [NeZero width] (config : AsmConfigExact width) (foreign : LabFuse.Dead)
    (code : List (Section (CodeLine width))) : List (Section (CodeLine width)) :=
  LabFilter.filterSkip (LabFuse.fuse config foreign (LabFilter.filterSkip
    (LabAddr.fold config foreign (thread (LabFilter.filterSkip code)))))

end Flapjack.Compiler.Backend.LabThread
