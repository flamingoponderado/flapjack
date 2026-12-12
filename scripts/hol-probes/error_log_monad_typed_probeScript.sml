(* Typed captures for HOL's error result datatype and the errorLog monad
   (task 273). `error` comes from errorMonadTheory; `M` is the theory's `Type`
   abbreviation, read from the pinned source text under $HOL4; the rest are the
   exported definitions of errorLogMonadTheory. *)
load "errorMonadTheory";
load "errorLogMonadTheory";
open HolKernel Parse boolLib bossLib;
open errorMonadTheory;
open errorLogMonadTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun dt_label label name =
  let
    fun try n =
      let val ty = mk_type (name, List.tabulate (n, fn _ => alpha))
      in SOME (TypeBase.constructors_of ty) end handle _ => NONE
    fun first [] = NONE | first (n::ns) = case try n of SOME c => SOME c | NONE => first ns
  in
    case first [0,1,2,3,4] of
      NONE => raise Fail (label ^ " is not a datatype")
    | SOME cs => (print (label ^ "=");
        print (String.concatWith "; " (map (fn c => let val (n,t) = dest_const c in n ^ ":" ^ type_to_string t end) cs));
        print "\n")
  end;

fun emit_exported label name =
  case DB.lookup {Thy="errorLogMonad",Name=name} of
    NONE => raise Fail ("missing export " ^ name)
  | SOME (th,_) => emit label th;

fun strip_leading s =
  Substring.string (Substring.dropl (fn c => c = #" " orelse c = #"\t")
    (Substring.full s));

val hol_dir = case OS.Process.getEnv "HOL4" of
    SOME p => p
  | NONE => raise Fail "HOL4 is required";

fun source_text_of relpath =
  let
    val stream = TextIO.openIn (OS.Path.concat (hol_dir, relpath))
    val text = TextIO.inputAll stream
  in TextIO.closeIn stream; text end;

val source_lines = String.fields (fn c => c = #"\n")
  (source_text_of "src/monad/more_monads/errorLogMonadScript.sml");

fun type_label label thy name =
  let
    val prefix = "Type " ^ name ^ " ="
    fun dropLeading str =
      let fun go [] = [] | go (c :: cs) = if c = #" " orelse c = #"\t" then go cs else c :: cs
      in String.implode (go (String.explode str)) end
    fun scan [] = raise Fail ("missing type abbreviation " ^ name)
      | scan (l :: ls) =
          let val t = strip_leading l in
            if not (String.isPrefix prefix t) then scan ls
            else
              let
                val s = dropLeading (String.extract (t, String.size prefix, NONE))
                val n = String.size s
                fun byte i = Char.ord (String.sub (s, i))
                val curlyOpen = n >= 3 andalso byte 0 = 226 andalso byte 1 = 128
                  andalso byte 2 = 156
                val backOpen = n >= 2 andalso String.sub (s, 0) = #"`"
                  andalso String.sub (s, 1) = #"`"
                val openLen = if curlyOpen then 3 else if backOpen then 2
                  else raise Fail "no type quote"
                fun closing i =
                  if i + openLen > n then raise Fail "no closing type quote"
                  else if curlyOpen andalso byte i = 226 andalso byte (i+1) = 128
                    andalso byte (i+2) = 157 then i
                  else if (not curlyOpen) andalso String.sub (s, i) = #"`"
                    andalso String.sub (s, i+1) = #"`" then i
                  else closing (i + 1)
                val j = closing openLen
                val body = String.substring (s, openLen, j - openLen)
                val rhs = Parse.Type [QUOTE body]
              in
                print (label ^ "=Type " ^ name ^ " = " ^ type_to_string rhs ^ "\n")
              end
          end
  in scan source_lines end;

val _ = dt_label "error_typed" "error";
val _ = type_label "M_typed" "errorLogMonad" "M";
val _ = emit_exported "return_def_typed" "return_def";
val _ = emit_exported "log_def_typed" "log_def";
val _ = emit_exported "error_def_typed" "error_def";
val _ = emit_exported "bind_def_typed" "bind_def";
val _ = emit_exported "silently_def_typed" "silently_def";
val _ = emit_exported "choice_def_typed" "choice_def";
