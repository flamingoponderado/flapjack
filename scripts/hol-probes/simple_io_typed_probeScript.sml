(* Typed captures for simpleIOScript.sml. The simpleIO theory is unbuilt in the
   probe tree, so the datatype and definitions are replayed from the pinned
   source over ffiTheory and the llist library. *)
load "preamble";
load "ffiTheory";
open HolKernel Parse boolLib bossLib;
open preamble ffiTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_simple_io_probe";

Datatype:
  simpleIO = <| input : word8 llist; output : word8 llist |>
End

Definition isEof_def:
  isEof st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::xs => Oracle_return st ((if st.input = [||] then 1w else 0w)::xs)
End

Definition getChar_def:
  getChar st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::xs =>
        case LHD st.input of
        | NONE => Oracle_final FFI_failed
        | SOME y =>
            Oracle_return (st with input := THE (LTL st.input)) (y::xs)
End

Definition putChar_def:
  putChar st (conf :word8 list) input =
    case input of
    | [] => Oracle_final FFI_failed
    | x::v1 => Oracle_return (st with output := x:::st.output) input
End

Definition exit_def:
  exit (st :simpleIO) (conf :word8 list) (input :word8 list) =
    Oracle_final FFI_diverged
End

Definition simpleIO_oracle_def:
  simpleIO_oracle s st conf input =
    if s = "isEof" then isEof st conf input
    else if s = "getChar" then getChar st conf input
    else if s = "putChar" then putChar st conf input
    else if s = "exit" then exit st conf input
    else Oracle_final FFI_failed
End

fun dt_label label name =
  let
    val ty = mk_type (name, [])
    val cs = TypeBase.constructors_of ty
  in
    (print (label ^ "=");
      print (String.concatWith "; "
        (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
      print "\n")
  end;

fun emit label th = (print (label ^ "="); print_term (concl th); print "\n");

val _ = dt_label "simpleIO_typed" "simpleIO";
val _ = emit "isEof_def_typed" isEof_def;
val _ = emit "getChar_def_typed" getChar_def;
val _ = emit "putChar_def_typed" putChar_def;
val _ = emit "exit_def_typed" exit_def;
val _ = emit "simpleIO_oracle_def_typed" simpleIO_oracle_def;
