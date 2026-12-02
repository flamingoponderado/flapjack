import Flapjack.Misc.Sptree
namespace Flapjack

theorem sptUnion_unit_sym_test (t1 t2 : Spt Unit) : sptUnion t1 t2 = sptUnion t2 t1 := by
  induction t1 generalizing t2 with
  | ln => cases t2 <;> simp [sptUnion]
  | ls v =>
      cases v
      cases t2 <;> simp [sptUnion]
  | bn l r ihl ihr =>
      cases t2 with
      | ln => simp [sptUnion]
      | ls _ => simp [sptUnion]
      | bn l2 r2 => simp [sptUnion, ihl l2, ihr r2]
      | bs l2 _ r2 => simp [sptUnion, ihl l2, ihr r2]
  | bs l v r ihl ihr =>
      cases v
      cases t2 with
      | ln => simp [sptUnion]
      | ls _ => simp [sptUnion]
      | bn l2 r2 => simp [sptUnion, ihl l2, ihr r2]
      | bs l2 _ r2 => simp [sptUnion, ihl l2, ihr r2]

end Flapjack
