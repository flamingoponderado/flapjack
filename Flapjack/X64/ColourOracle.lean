import Flapjack.X64.NativeCLIAdapter

/-! # Untrusted register-colouring oracle: driver side

`x64main --dump OUT` writes, for every function, what an external allocator needs to
propose a colouring (clash tree, forced edges, stack-only names, preferences, weighted
occurrences and weighted moves of the program that reaches `word_alloc`).
`x64main --colours FILE` reads one proposed colouring per function and passes the table
to `X64.NativeCLI.output`.

Nothing in this file is trusted or verified. `x64CLIOutput_correct` holds for every
colouring table: `word_alloc` uses a colouring only when the verified check
`oracleColourOk` accepts it and runs the verified allocator otherwise. A wrong dump or
a wrong colouring can only make the code slower. Flapjack driver infrastructure; no HOL
declaration. -/

namespace Flapjack.X64.ColourOracle
open Flapjack Flapjack.RegAlloc Flapjack.Compiler.Encoders.Asm
open Flapjack.Compiler.Backend Flapjack.Compiler.Backend.WordToWord
open Flapjack.Pancake.Proofs.PanToTarget Flapjack.Pancake.PanLang

/-- The program `word_alloc` receives: the passes of `compileSingleWith` before
allocation. -/
def preAlloc {width : Nat} [NeZero width] (twoRegArith : Bool) (c : AsmConfigExact width)
    (p : Nat × Nat × WordLangProgHOL (BitVec width)) : WordLangProgHOL (BitVec width) :=
  let (_, argCount, prog) := p
  let prog := WordInst.foldLoadOffset c (WordSimp.compileExp prog)
  let maxv := maxVarHOL prog + 1
  let instProg := WordInst.instSelectExecutable c maxv prog
  let ssaProg := WordAlloc.fullSsaCcTrans argCount instProg
  let rmSsaProg := WordAlloc.removeDeadProg ssaProg
  let cseProg := WordCse.wordCommonSubexpElim rmSsaProg
  let cpProg := WordCopy.copyProp cseProg
  let twoProg := WordInst.threeToTwoRegProg twoRegArith cpProg
  let unreachProg := WordUnreach.removeUnreach twoProg
  WordAlloc.removeDeadProg unreachProg

def nsList (s : NumSet) : List Nat := (sptToAList s).map Prod.fst

def showL (l : List Nat) : String := " ".intercalate (l.map toString)

partial def treeStr : ClashTree → String
  | .delta w r => s!"(D {showL w} | {showL r})"
  | .set s => s!"(S {showL (nsList s)})"
  | .branch none l r => s!"(B - {treeStr l} {treeStr r})"
  | .branch (some s) l r => s!"(B ({showL (nsList s)}) {treeStr l} {treeStr r})"
  | .seq l r => s!"(Q {treeStr l} {treeStr r})"

partial def deltaVars : ClashTree → List Nat
  | .delta w r => w ++ r
  | .set _ => []
  | .branch _ l r => deltaVars l ++ deltaVars r
  | .seq l r => deltaVars l ++ deltaVars r

/-- Does control leave through this program (return, raise, tail call, break)? -/
partial def exits : WordLangProgHOL (BitVec 64) → Bool
  | .seq a b => exits b || exits a
  | .mustTerminate b => exits b
  | .ite _ _ _ t e => exits t && exits e
  | .call none _ _ _ => true
  | .return _ _ => true
  | .raise _ => true
  | .break _ => true
  | _ => false

/-- Occurrence weights (8^loop depth) and weighted moves. -/
partial def walk (w : Nat) : WordLangProgHOL (BitVec 64) →
    List (Nat × Nat) × List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | p, (ws, ms) =>
    let d := w
    match p with
    | .seq a b => walk d b (walk d a (ws, ms))
    | .mustTerminate b => walk d b (ws, ms)
    | .loop _ b _ => walk (min (w * 8) (2 ^ 44)) b (ws, ms)
    | .ite _ c r t e =>
        let ws := (c, w) :: (match r with | .reg x => [(x, w)] | .imm _ => []) ++ ws
        let h := max 1 (w / 2)
        let cold := max 1 (w / 2)
        let (wt, we) :=
          match exits t, exits e with
          | true, false => (cold, w)
          | false, true => (w, cold)
          | _, _ => (h, h)
        walk we e (walk wt t (ws, ms))
    | .move _ mv =>
        (mv.foldl (fun acc (x, y) => (x, w) :: (y, w) :: acc) ws,
         mv.map (fun (x, y) => (w, x, y)) ++ ms)
    | .call ret _ args h =>
        let ws := args.map (fun a => (a, w)) ++ ws
        let st := match ret with
          | none => (ws, ms)
          | some (vs, _, body, _, _) => walk d body (vs.map (fun a => (a, w)) ++ ws, ms)
        match h with
        | none => st
        | some (v, body, _, _) => walk d body ((v, w) :: st.1, st.2)
    | _ =>
        let t := WordAlloc.getClashTree p []
        ((deltaVars t).map (fun v => (v, w)) ++ ws, ms)

def x64c := Flapjack.Compiler.Encoders.X64.x64Config
def kRegs : Nat := x64c.regCount - (5 + x64c.avoidRegs.length)

def dumpFun (i : Nat) (p : Nat × Nat × WordLangProgHOL (BitVec 64)) : String :=
  let rm := preAlloc x64c.twoRegArith x64c p
  let tree := WordAlloc.getClashTree rm []
  let fs := WordAlloc.getStackOnly rm
  let forced := WordAlloc.getForced x64c rm []
  let prefs := WordAlloc.getPrefs rm []
  let (ws, ms) := walk (2 ^ 20) rm ([], [])
  String.intercalate "\n" [
    s!"F {i} {p.1} {p.2.1} {kRegs}",
    s!"T {treeStr tree}",
    s!"X {showL (forced.foldr (fun (a, b) acc => a :: b :: acc) [])}",
    s!"O {showL (nsList fs)}",
    s!"P {showL (prefs.foldr (fun (a, b, c) acc => a :: b :: c :: acc) [])}",
    s!"W {showL (ws.foldr (fun (a, b) acc => a :: b :: acc) [])}",
    s!"M {showL (ms.foldr (fun (a, b, c) acc => a :: b :: c :: acc) [])}"] ++ "\n"

def parseCols (txt : String) : Std.HashMap Nat (Spt Nat) := Id.run do
  let mut m : Std.HashMap Nat (Spt Nat) := {}
  for line in txt.splitOn "\n" do
    let ws := (line.splitOn " ").filter (· ≠ "") |>.filterMap String.toNat?
    match ws with
    | i :: rest =>
        let rec go : List Nat → Spt Nat → Spt Nat
          | a :: b :: r, s => go r (sptInsert a b s)
          | _, s => s
        m := m.insert i (go rest .ln)
    | [] => pure ()
  return m


/-- All functions `word_to_word` compiles, in its order. -/
def wordProgs (source : String) : Option (List (Nat × Nat × WordLangProgHOL (BitVec 64))) :=
  match Parser.parseTopDecs (fun value => BitVec.ofInt 64 value) source with
  | .error _ => none
  | .ok declarations =>
      some (panToWordCompileProgHOL x64c.isa
        (Pancake.PanToTarget.mainFirstHOL (declarations.map declToHOL)))

/-- The dump for `x64main --dump`. -/
def dump (source : String) : Option (List String) :=
  (wordProgs source).map fun progs => (progs.zipIdx).map fun (p, i) => dumpFun i p

/-- The colouring table for a colouring file: entry `i` is the colouring on the line
that starts with `i`. The table has one entry per line index up to the largest. -/
def table (txt : String) : List (Option (Spt Nat)) :=
  let m := parseCols txt
  let n := m.fold (fun acc i _ => max acc (i + 1)) 0
  (List.range n).map fun i => m.get? i

/-- Diagnostics for `x64main --check-colours`: how many colourings of the table the
verified check accepts (this repeats the passes before allocation). -/
def checkTable (source : String) (col : List (Option (Spt Nat))) : Option (Nat × Nat × List Nat) :=
  (wordProgs source).map fun progs =>
    let res := (progs.zip (col ++ List.replicate (progs.length - col.length) none)).zipIdx.map
      fun ((p, c), i) =>
        match c with
        | none => (0, [])
        | some c =>
            let rm := preAlloc x64c.twoRegArith x64c p
            match WordAlloc.oracleColourOk kRegs (some c) (WordAlloc.getClashTree rm [])
                rm (WordAlloc.getForced x64c rm []) with
            | none => (1, [i])
            | some _ => (1, [])
    (progs.length, (res.map (·.1)).sum, res.flatMap (·.2))

end Flapjack.X64.ColourOracle
