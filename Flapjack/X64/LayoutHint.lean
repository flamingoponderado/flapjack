import Flapjack.X64.ColourAlloc

/-! # Untrusted layout hints: driver side

`x64main --labels OUT` writes one line per conditional of `stack_to_lab` that has a label of its
own, in the order of the machine code: `section label side general`. `side` is 1 if the
conditional jump goes to the `then` branch in the code without hints, else 0; `general` is 1 if
both branches are there and both can reach the end. Within a section the k-th line belongs to the
k-th conditional jump whose target is such a label; a line `section - 0 0` stands for a
conditional jump to another label.

`x64main --layout FILE` reads lines `section label hint` (see `StackToLab.flattenHOL`).

Nothing here is trusted: `x64CLIOutput_correct` holds for every hint. -/

namespace Flapjack.X64.LayoutHint
open Flapjack Flapjack.Compiler.Backend Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Backend.StackToLab Flapjack.Compiler.Backend.LabSem
open Flapjack.Pancake.Proofs.PanToTarget Flapjack.Pancake.PanLang

/-- The labelled program for a hint, as `fromStack` makes it. -/
def labProgs (col : List (Option (Spt Nat))) (source : String) :
    Option ((Nat → Nat → Nat) → LabSem.LabProgHOL 64) :=
  match Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source with
  | .error _ => none
  | .ok declarations =>
      let asmConf := Compiler.Encoders.X64.x64Config
      let config := X64Config.pancakeX64BackendConfigCol col .ln
      let program := panToWordCompileProgHOL asmConf.isa
        (Pancake.PanToTarget.mainFirstHOL (declarations.map declToHOL))
      let (_, wordProgram) := WordToWord.compileWith Flapjack.RegAlloc.regAllocExecutable
        config.wordToWordConf asmConf program
      let (_, _, _, stack) := WordToStack.Native.compileNative asmConf false wordProgram
      -- `StackToLab.compile` up to the last step
      let named := StackNames.compileHOL config.stackConf.regNames
        (StackRemove.compileHOL config.stackConf.jump asmConf.addrOffset
          (isGenGc config.dataConf.gcKind) (2 * DataToWord.maxHeapLimit 64 config.dataConf - 1)
          (asmConf.regCount - (asmConf.avoidRegs.length + 3)) BvlToBvi.initGlobalsLocation
          (StackAlloc.compile config.dataConf (StackRawCall.compile stack)))
      some fun lay => named.map (progToSectionHOL lay)

/-- The conditional jumps of a section with their targets, in order. -/
def jumps (s : Section (LabLineHOL 64)) : List (Compiler.Encoders.Asm.HolCmp × Nat × Nat) :=
  s.lines.filterMap fun
    | .labAsm (.jumpCmp c _ _ (.lab n l)) _ _ _ => some (c, n, l)
    | _ => none

def labels (s : Section (LabLineHOL 64)) : Std.HashSet Nat :=
  s.lines.foldl (fun m l => match l with
    | .label _ l _ => m.insert l
    | _ => m) {}

/-- The comparisons of the jumps to each label of the section itself. -/
def byLabel (s : Section (LabLineHOL 64)) :
    Std.HashMap Nat (List Compiler.Encoders.Asm.HolCmp) :=
  (jumps s).foldl (fun m (c, n, l) =>
    if n = s.sectionId then m.insert l (c :: m.getD l []) else m) {}

def dump (col : List (Option (Spt Nat))) (source : String) : Option (Array String) := do
  let f ← labProgs col source
  let mut out := #[]
  for (s, e, t) in (f fun _ _ => 0).zip ((f fun _ _ => 1).zip (f fun _ _ => 2)) do
    let ls := labels s
    let ec := byLabel e
    let tc := byLabel t
    for (c, n, l) in jumps s do
      -- a conditional's own label has one jump; hints 1 and 2 give it opposite comparisons
      let cold := if n = s.sectionId then (ec.getD l [], tc.getD l []) else ([], [])
      match cold with
      | ([a], [b]) =>
          if a == b then out := out.push s!"{s.sectionId} - 0 0\n"
          else
            let side := if b == c then 1 else 0
            out := out.push s!"{s.sectionId} {l} {side} {if ls.contains (l + 1) then 1 else 0}\n"
      | _ => out := out.push s!"{s.sectionId} - 0 0\n"
  return out

def read (txt : String) : Spt (Spt Nat) :=
  (txt.splitOn "\n").foldl (fun m line =>
    match (line.splitOn " ").filterMap String.toNat? with
    | [s, l, h] => sptInsert s (sptInsert l h ((sptLookup s m).getD .ln)) m
    | _ => m) .ln

end Flapjack.X64.LayoutHint
