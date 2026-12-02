import Flapjack.Compiler.Backend.ClosKnown.KnownOp
namespace Flapjack.Compiler.Backend.ClosKnown
open ClosLang

theorem t (op : Op) (args : List ValApprox) (globals : Spt ValApprox) :
    knownOpHOL op args globals = (match op with
      | .globOp (.global n) =>
          if args.isEmpty then
            (match sptLookup n globals with
             | none => (.other, globals)
             | some x => (x, globals))
          else (.other, globals)
      | .globOp (.setGlobal n) =>
          (match args with
           | [] => (.other, globals)
           | a :: _ =>
               match sptLookup n globals with
               | none => (.other, sptInsert n a globals)
               | some other => (.other, sptInsert n (mergeHOL other a) globals))
      | .blockOp (.cons tag) => (.tuple tag args, globals)
      | .intOp (.const n) => (.int n, globals)
      | .memOp .el =>
          (match args with
           | [.tuple _ xs, .int i] =>
               if h : 0 ≤ i ∧ i < Int.ofNat xs.length then
                 (xs[i.toNat]'((Int.toNat_lt h.1).2 h.2), globals)
               else (.other, globals)
           | .impossible :: _ => (.impossible, globals)
           | _ :: .impossible :: _ => (.impossible, globals)
           | _ => (.other, globals))
      | _ => (.other, globals)) := by
  cases op with
  | globOp g => cases g <;> (try (cases args with | nil => simp [knownOpHOL] | cons a as => simp [knownOpHOL]))
  | blockOp b => cases b <;> simp [knownOpHOL]
  | intOp i => cases i <;> simp [knownOpHOL]
  | memOp m => cases m <;> simp only [knownOpHOL] <;> split <;> simp_all
  | _ => simp [knownOpHOL]
end Flapjack.Compiler.Backend.ClosKnown
