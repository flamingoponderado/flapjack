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
               | some old => (.other, sptInsert n (mergeHOL old a) globals))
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
  | globOp g =>
    cases g with
    | global n =>
      cases args with
      | nil =>
        cases h : sptLookup n globals <;> simp [knownOpHOL, h]
      | cons a as => simp [knownOpHOL]
    | setGlobal n =>
      cases args with
      | nil => simp [knownOpHOL]
      | cons a as =>
        cases h : sptLookup n globals <;> simp [knownOpHOL, h]
    | _ => simp [knownOpHOL]
  | blockOp b => cases b <;> simp [knownOpHOL]
  | intOp i => cases i <;> simp [knownOpHOL]
  | memOp m =>
    cases m with
    | el =>
      cases args with
      | nil => simp [knownOpHOL]
      | cons a as =>
        cases a with
        | tuple tag xs =>
          cases as with
          | nil => simp [knownOpHOL]
          | cons b bs =>
            cases b with
            | int i =>
              cases bs with
              | nil => simp [knownOpHOL]
              | cons c cs => simp [knownOpHOL]
            | _ => simp [knownOpHOL]
        | impossible => simp [knownOpHOL]
        | _ =>
          cases as with
          | nil => simp [knownOpHOL]
          | cons b bs =>
            cases b with
            | impossible => simp [knownOpHOL]
            | _ => simp [knownOpHOL]
    | _ => simp [knownOpHOL]
  | _ => simp [knownOpHOL]
end Flapjack.Compiler.Backend.ClosKnown
