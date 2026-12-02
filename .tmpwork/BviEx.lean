import Flapjack.Compiler.Backend.BviInline.Source

open Flapjack.Compiler.Backend.BviInline Flapjack.Compiler.Backend.Bvi

theorem canonical_four_result_wrapper :
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0])) = true := by
  decide

theorem malformed_wrappers_rejected :
    wrapperOk 10 3
      (.letCall 4 0 10 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2, .var 3])) = false ∧
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 2, .var 1]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2, .var 3])) = false ∧
    wrapperOk 10 3
      (.letCall 4 0 11 [.var 0, .var 1, .var 2]
        (.op (.blockOp (.cons 7)) [.var 0, .var 1, .var 2])) = false ∧
    wrapperOk 10 3 (.return [.var 0, .var 1, .var 2]) = false := by
  decide

theorem final_tick_cleanup_example :
    removeTicksSource
      (.tick (.call 2 (some 10) [.tick (.var 0)]
        (some (.letCall 1 3 11 [.tick (.var 1)] (.return [.var 0]))))) =
      .call 0 (some 10) [.var 0]
        (some (.letCall 1 0 11 [.var 1] (.return [.var 0]))) := by
  simp [removeTicksSource, removeTicksListSource]

theorem inline_boundary_examples :
    inlineExpSource
      (Flapjack.sptInsert 10 (3,
        .letCall 4 0 11 [.var 0, .var 1, .var 2]
          (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0])) .ln)
      (.call 2 (some 10) [.var 4, .var 5, .var 6] none) =
        .let [.var 4, .var 5, .var 6]
          (mkTick 3
            (.letCall 4 0 11 [.var 0, .var 1, .var 2]
              (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0]))) ∧
    inlineExpSource
      (Flapjack.sptInsert 10 (3,
        .letCall 4 0 11 [.var 0, .var 1, .var 2]
          (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0])) .ln)
      (.call 2 (some 10) [.var 4, .var 5, .var 6] (some (.var 0))) =
        .call 2 (some 10) [.var 4, .var 5, .var 6] (some (.var 0)) ∧
    inlineExpSource
      (Flapjack.sptInsert 10 (3,
        .letCall 4 0 11 [.var 0, .var 1, .var 2]
          (.op (.blockOp (.cons 7)) [.var 3, .var 2, .var 1, .var 0])) .ln)
      (.letCall 1 2 10 [.var 4, .var 5, .var 6] (.return [.var 0])) =
        .letCall 1 2 10 [.var 4, .var 5, .var 6] (.return [.var 0]) := by
  simp [inlineExpSource, inlineExpsSource, Flapjack.sptLookup, Flapjack.sptInsert]
