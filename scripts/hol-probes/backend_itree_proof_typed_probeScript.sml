(* Typed source declarations for backend_itreeProof.

   backend_itreeProofTheory pulls in nearly all backend proofs (including
   backendProof and lab_to_targetProof), so this probe does not build or load
   it.  Instead it loads only the theories the finished declarations need and
   replays the original source text of backend_itreeProofScript.sml verbatim:
   the Definition/CoInductive/Inductive blocks below are copied unchanged, and
   theorem statements are replayed as terms (with the original ML
   post-processing for list_oracle_apply and trace_rel_simps) so HOL infers
   their types.  Proofs are not replayed; this is a type capture for source
   review, not a HOL-to-Lean equivalence proof. *)
load "preamble";
load "semanticsTheory";
load "semanticsPropsTheory";
load "ffiTheory";
load "itree_semanticsTheory";
load "itree_semanticsPropsTheory";
load "itree_semanticsEquivTheory";
load "targetSemTheory";
load "target_itreeSemTheory";
load "target_itreePropsTheory";
load "targetPropsTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open semanticsTheory semanticsPropsTheory ffiTheory;
open itree_semanticsTheory itree_semanticsPropsTheory itree_semanticsEquivTheory;
open targetSemTheory target_itreeSemTheory target_itreePropsTheory targetPropsTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;

val _ = new_theory "flapjack_backend_itree_source_replay";

fun fetchTarget name = DB.lookup {Thy="targetProps",Name=name};

fun show label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun showTerm label tm = (print (label ^ "="); print_term tm; print "\n");

fun emit_exported label name =
  case fetchTarget name of
    NONE => raise Fail (label ^ " is not exported by targetProps")
  | SOME (th,_) => show label th;

(*********** Definitions (verbatim source replay) **********)

CoInductive prune:
  prune P exact Div                          Div                  ∧
  prune P exact (Ret Termination)            (Ret Termination)    ∧
  prune P exact (Ret itree_semantics$Error)  (Ret Error)          ∧
  prune P F     t                            (Ret OutOfMemory)    ∧
  prune P exact (Ret (FinalFFI x y))         (Ret (FinalFFI x y)) ∧
  ((∀x. P x ⇒ prune P exact (f x) (g x)) ⇒ prune P exact (Vis d f) (Vis d g))
End

Definition same_up_to_oom_def:
  (same_up_to_oom exact a b ys ⇔
     (a = Div ∧ b = Div) ∨
     (a = Ret Termination ∧ b = Ret Termination) ∨
     (a = Ret (itree_semantics$Error) ∧ b = Ret Error) ∨
     (¬exact ∧ b = Ret OutOfMemory) ∨
     (∃x y. a = Ret (FinalFFI x y) ∧ b = Ret (FinalFFI x y)) ∨
     ∃d f g.
       a = Vis d f ∧ b = Vis d g ∧
       case ys of [] => T | x::xs => same_up_to_oom exact (f x) (g x) xs)
End

Definition bisimilar_up_to_oom_def:
  bisimilar_up_to_oom exact P a b = ∀xs. EVERY P xs ⇒ same_up_to_oom exact a b xs
End

Definition list_oracle_def:
  list_oracle name [] bytes1 bytes2 = Oracle_final FFI_diverged ∧
  list_oracle name (INR x::rest) bytes1 bytes2 = Oracle_return rest x ∧
  list_oracle name (INL l::rest) bytes1 bytes2 = Oracle_final l
End

Definition make_ffi_def:
  make_ffi xs = <|
       io_events := [] ;
       ffi_state := xs ;
       oracle := list_oracle
     |>
End

Inductive trace_rel:
  trace_rel exact (io, NONE) (io, NONE) ∧

  trace_rel exact (io, SOME itree_semantics$Termination) (io, SOME Termination) ∧
  trace_rel exact (io, SOME $ FinalFFI e r) (io, SOME $ FinalFFI e r) ∧

  (isPREFIX io' io ⇒
    trace_rel F (io, res) (io', SOME OutOfMemory))
End

CoInductive ffi_invariant:
  ((∀e input. x ≠ f e input) ⇒ ffi_invariant f (Ret x)) ∧
  ffi_invariant f Div ∧
  ((∀outcome. g (INL outcome) = Ret $ f e outcome) ∧
   (∀input. LENGTH input ≠ LENGTH (SND $ SND e) ⇒ g (INR input) = Ret $ f e FFI_failed) ∧
   (∀input. LENGTH input = LENGTH (SND $ SND e) ⇒ ffi_invariant f (g (INR input)))
      ⇒ ffi_invariant f (Vis e g))
End

CoInductive ffi_respects_convention:
  (∀s ws1 ws2 st' ws final.
    (f s st ws1 ws2 = Oracle_return st' ws ⇒
      P (INR ws) ∧ ffi_respects_convention P (f,st')) ∧
    (f s st ws1 ws2 = Oracle_final final ⇒ P (INL final)))
  ⇒ ffi_respects_convention P (f,st)
End

(*********** Typed captures **********)

val _ = show "prune_typed" prune_rules;
val _ = show "prune_cases_typed" prune_cases;
val _ = show "prune_coind_typed" prune_coind;
val _ = show "same_up_to_oom_def_typed" same_up_to_oom_def;
val _ = show "bisimilar_up_to_oom_def_typed" bisimilar_up_to_oom_def;
val _ = show "list_oracle_def_typed" list_oracle_def;
val _ = show "make_ffi_def_typed" make_ffi_def;
val _ = show "trace_rel_typed" trace_rel_rules;
val _ = show "trace_rel_cases_typed" trace_rel_cases;
val _ = show "trace_rel_ind_typed" trace_rel_ind;
val _ = show "ffi_invariant_typed" ffi_invariant_rules;
val _ = show "ffi_invariant_coind_typed" ffi_invariant_coind;
val _ = show "ffi_respects_convention_typed" ffi_respects_convention_rules;
val _ = show "ffi_respects_convention_coind_typed"
  ffi_respects_convention_coind;

(* Theorem statements are replayed verbatim as terms. *)
val _ = let
  val tm = ``bisimilar_up_to_oom exact P a b ⇔ prune P exact a b``
  in showTerm "prune_eq_bisimilar_up_to_oom_typed" tm end;

val _ = let
  val tm = ``(make_ffi l).oracle = list_oracle ∧
      (make_ffi l).io_events = [] ∧
      (make_ffi l).ffi_state = l``
  in showTerm "make_ffi_simps_typed" tm end;

val _ = let
  val th = SIMP_CONV (srw_ss()) [DefnBase.one_line_ify NONE list_oracle_def]
    ``list_oracle name l ws1 ws2``
  in showTerm "list_oracle_apply_typed" (concl th) end;

val _ = let
  val th = trace_rel_rules |> CONJUNCTS |> butlast |> LIST_CONJ
  in showTerm "trace_rel_simps_typed" (concl th) end;

val _ = let
  val tm = ``trace_rel exact a b ⇒ isPREFIX (FST b) (FST a)``
  in showTerm "trace_rel_prefix_typed" tm end;

val _ = let
  val tm = ``trace_rel exact (io1::ios1, res1) (io2::ios2, res2) ⇔
      io1 = io2 ∧ trace_rel exact (ios1, res1) (ios2, res2)``
  in showTerm "trace_rel_CONS_typed" tm end;

val _ = let
  val tm = ``ffi_invariant f (Ret x) = (∀e input. x ≠ f e input) ∧
    ffi_invariant f Div = T ∧
    ffi_invariant f (Vis e g) = (
       (∀outcome. g (INL outcome) = Ret (f e outcome)) ∧
       (∀input.
          LENGTH input ≠ LENGTH (SND (SND e)) ⇒
          g (INR input) = Ret (f e FFI_failed)) ∧
       ∀input.
         LENGTH input = LENGTH (SND (SND e)) ⇒
         ffi_invariant f (g (INR input)))``
  in showTerm "ffi_invariant_simps_typed" tm end;

val _ = let
  val tm = ``ffi_invariant FinalFFI (itree_of st env prog)``
  in showTerm "ffi_invariant_itree_of_typed" tm end;

val _ = let
  val tm = ``ffi_invariant FinalFFI (machine_sem_itree (mc,ms))``
  in showTerm "ffi_invariant_machine_sem_itree_typed" tm end;

val _ = let
  val tm = ``extend_with_resource_limit' exact behaviours behaviour ∧
      (∀io. behaviour ≠ Terminate Resource_limit_hit io) ⇒
      behaviours behaviour``
  in showTerm "extend_no_oom_typed" tm end;

val _ = let
  val tm = ``∀n P ffi io t.
      ffi_respects_convention P ffi ∧
      safe_itree P t
    ⇒ trace_prefix n ffi t ≠ (io, SOME Error)``
  in showTerm "safe_itree_trace_prefix_Error_typed" tm end;

val _ = let
  val tm = ``∀exact ffi_st src trgt.
      ffi_invariant FinalFFI src ∧
      ffi_invariant FinalFFI trgt ∧
      EVERY P ffi_st ∧
      (∀n.
        trace_rel exact
          (trace_prefix n (list_oracle, ffi_st) src)
          (trace_prefix n (list_oracle, ffi_st) trgt))
    ⇒ same_up_to_oom exact src trgt ffi_st``
  in showTerm "trace_rel_IMP_bisimilar_up_to_oom_typed" tm end;

Overload inr = ``λP. SUM_ALL (K T) P``
val _ = let
  val tm = ``s.eval_state = NONE ∧
    (∀f:(((ffi_outcome + word8 list) list) ffi_state).
      ffi_respects_convention (inr P) (f.oracle, f.ffi_state) ⇒
      Fail ∉ semantics_prog (s with ffi := f) env prog ∧
      machine_sem (mc:(α,β,γ) machine_config) f ms ⊆
        extend_with_resource_limit' safe_for_space
          (semantics_prog (s with ffi := f) env prog))
    ⇒ prune (inr P) safe_for_space (itree_of s env prog) (machine_sem_itree (mc,ms))``
  in showTerm "oracle_IMP_itree_preservation_typed" tm end;

val _ = emit_exported "machine_sem_total_typed" "machine_sem_total";
