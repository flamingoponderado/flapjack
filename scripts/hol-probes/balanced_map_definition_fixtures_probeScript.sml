load "balanced_mapTheory";
open HolKernel Parse boolLib bossLib BasicProvers balanced_mapTheory;
val _ = Globals.linewidth := 1000000;

fun emit_eval label tm =
  (print (label ^ "="); print_term (rand (concl (EVAL tm))); print "\n");

val _ = emit_eval "bmf_insertR_equal" ``insertR (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) 3 77 (Bin 1 3 30 Tip Tip)``;
val _ = emit_eval "bmf_insertR_less" ``insertR (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) 2 20 (Bin 2 3 30 (Bin 1 1 10 Tip Tip) Tip)``;
val _ = emit_eval "bmf_insertR_greater" ``insertR (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) 4 40 (Bin 2 3 30 Tip (Bin 1 5 50 Tip Tip))``;
val _ = emit_eval "bmf_insertR_rebalance" ``insertR (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;

val _ = emit_eval "bmf_link_tip_left" ``link 3 30 (Tip :(num,num)balanced_map) (Bin 1 5 50 Tip Tip)``;
val _ = emit_eval "bmf_link_tip_right" ``link 4 40 (Bin 1 3 30 Tip Tip) (Tip :(num,num)balanced_map)``;
val _ = emit_eval "bmf_link_rebalance_left" ``link 2 20 (Bin 1 1 10 Tip Tip) (Bin 5 10 100 (Bin 3 5 50 (Bin 1 4 40 Tip Tip) (Bin 1 6 60 Tip Tip)) (Bin 1 11 110 Tip Tip))``;
val _ = emit_eval "bmf_link_rebalance_right" ``link 8 80 (Bin 5 4 40 (Bin 1 2 20 Tip Tip) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip))) (Bin 1 10 100 Tip Tip)``;

val _ = emit_eval "bmf_filterLt_equal" ``filterLt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 4) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_filterLt_cut" ``filterLt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 5) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_filterLt_none" ``filterLt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;
val _ = emit_eval "bmf_filterGt_equal" ``filterGt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 4) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_filterGt_cut" ``filterGt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 3) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_filterGt_none" ``filterGt (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;

val _ = emit_eval "bmf_trim_greater" ``trim (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 5) (NONE :num option) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_trim_lesser" ``trim (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (SOME 3) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_trim_middle" ``trim (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 4) (SOME 6) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip)))``;
val _ = emit_eval "bmf_trim_none" ``trim (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (NONE :num option) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;

val _ = emit_eval "bmf_hedgeUnion_same" ``hedgeUnion (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (NONE :num option) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;
val _ = emit_eval "bmf_hedgeUnion_alt" ``hedgeUnion (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (NONE :num option) (NONE :num option) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip))``;
val _ = emit_eval "bmf_hedgeUnion_bounds" ``hedgeUnion (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (SOME 2) (SOME 3) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip))) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip))``;

val _ = emit_eval "bmf_union_left" ``union (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip))``;
val _ = emit_eval "bmf_union_right" ``union (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip)) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;
val _ = emit_eval "bmf_union_tip_left" ``union (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (Tip :(num,num)balanced_map) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip))``;
val _ = emit_eval "bmf_union_tip_right" ``union (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Tip :(num,num)balanced_map)``;
val _ = emit_eval "bmf_union_large" ``union (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (Bin 7 4 40 (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 6 60 (Bin 1 5 50 Tip Tip) (Bin 1 7 70 Tip Tip))) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip))``;

val _ = emit_eval "bmf_unionWithKey_alt" ``unionWithKey (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (\k:num x:num y:num. x * 1000 + y) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 3 2 200 (Bin 1 1 100 Tip Tip) (Bin 1 3 300 Tip Tip))``;
val _ = emit_eval "bmf_unionWithKey_disjoint" ``unionWithKey (\x:num y:num. if x < y then Less else if x = y then Equal else Greater) (\k:num x:num y:num. x + y) (Bin 3 2 20 (Bin 1 1 10 Tip Tip) (Bin 1 3 30 Tip Tip)) (Bin 2 4 400 (Bin 1 5 500 Tip Tip) Tip)``;
