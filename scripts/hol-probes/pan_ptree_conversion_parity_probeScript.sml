(* Direct HOL EVAL observations of parse_topdecs_to_ast on small Pancake
   sources, for the faithful PanPtreeConversion source-to-declaration parity
   test.  The result type's word dimension is fixed to 64 bits explicitly so
   EVAL can evaluate the i2w word constants. *)
load "bossLib";
load "preamble";
load "panPtreeConversionTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open panPtreeConversionTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

fun print_eval label q =
  let val th = EVAL q in
    print (label ^ "=");
    print_term (rconc th);
    print "\n"
  end;

val _ = print_eval "pan_parse_var"
  ``(parse_topdecs_to_ast "var 1 x = 1;"
    : 64 word decl list + (mlstring # locs) list)``;
val _ = print_eval "pan_parse_struct_exn"
  ``(parse_topdecs_to_ast "struct Pair { 1 left, 1 right } exception E : 1;"
    : 64 word decl list + (mlstring # locs) list)``;
val _ = print_eval "pan_parse_fun"
  ``(parse_topdecs_to_ast "fun f(1 a) { return a + b; }"
    : 64 word decl list + (mlstring # locs) list)``;
val _ = print_eval "pan_parse_load32"
  ``(parse_topdecs_to_ast "fun f() { var 1 z = 7; return ld32 z; }"
    : 64 word decl list + (mlstring # locs) list)``;
val _ = print_eval "pan_parse_store32"
  ``(parse_topdecs_to_ast "fun f() { var 1 z = 7; st32 z, z; }"
    : 64 word decl list + (mlstring # locs) list)``;
