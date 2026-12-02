import Flapjack.Compiler.Backend.WordSimp
open Flapjack Flapjack.Compiler.Backend.WordSimp Flapjack.Compiler.Backend

example {width : Nat} [NeZero width] (p1 prog : WordLangProgHOL (BitVec width)) :
    seqAssoc p1 prog = (match prog with
      | .skip => p1
      | .seq q1 q2 => seqAssoc (seqAssoc p1 q1) q2
      | .ite v n r q1 q2 => smartSeqHOL p1 (.ite v n r (seqAssoc .skip q1) (seqAssoc .skip q2))
      | .mustTerminate q => smartSeqHOL p1 (.mustTerminate (seqAssoc .skip q))
      | .call retProg dest args handler =>
          smartSeqHOL p1 (.call
            (match retProg with
              | none => none
              | some (x1, x2, q1, x3, x4) => some (x1, x2, seqAssoc .skip q1, x3, x4))
            dest args
            (match handler with
              | none => none
              | some (y1, q2, y2, y3) => some (y1, seqAssoc .skip q2, y2, y3)))
      | .loop names body exitNames => smartSeqHOL p1 (.loop names (seqAssoc .skip body) exitNames)
      | other => smartSeqHOL p1 other) := by
  cases prog with
  | skip => rfl
  | seq q1 q2 => rfl
  | ite v n r q1 q2 => rfl
  | mustTerminate q => rfl
  | call retProg dest args handler =>
    cases retProg with
    | none =>
      cases handler with
      | none => rfl
      | some triple =>
        obtain ⟨y1, q2, y2, y3⟩ := triple
        rfl
    | some quad =>
      obtain ⟨x1, x2, q1, x3, x4⟩ := quad
      cases handler with
      | none => rfl
      | some triple =>
        obtain ⟨y1, q2, y2, y3⟩ := triple
        rfl
  | loop names body exitNames => rfl
  | _ => rfl

example {width : Nat} [NeZero width] (p : WordLangProgHOL (BitVec width)) :
    destSeq p = (match p with
      | .seq p1 p2 => (p1, p2)
      | p => (.skip, p)) := by
  cases p with
  | seq p1 p2 => rfl
  | _ => rfl

example {width : Nat} [NeZero width] (p : WordLangProgHOL (BitVec width)) :
    destIf p = (match p with
      | .ite x1 x2 x3 p1 p2 => some (x1, x2, x3, p1, p2)
      | _ => none) := by
  rfl

example {width : Nat} [NeZero width] (p : WordLangProgHOL (BitVec width)) :
    destIfEqImm p = (match destIf p with
      | some (.equal, n, .imm w, p1, p2) => some (n, w, p1, p2)
      | _ => none) := by
  rfl

example {width : Nat} [NeZero width] (n : Nat) (p : WordLangProgHOL (BitVec width)) :
    destSeqAssignConst n p = (let (p1, p2) := destSeq p
      match p2 with
      | .assign m (.const w) => if m = n then some (p1, w) else none
      | _ => none) := by
  rfl
