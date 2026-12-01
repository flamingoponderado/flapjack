(* Typed captures for the pan_itreeSem definitions that the itree port needs
   first: the bstate helpers, mrec, the statement handlers, itree_evaluate,
   ext/bst and the ltree/comp_ffi/div/trace_prefix boundary.  The theory is
   built in the pinned CakeML tree; see scripts/hol-probes/README.md. *)
load "preamble";
load "pan_itreeSemTheory";
open HolKernel Parse boolLib bossLib;
open preamble;
open pan_itreeSemTheory;
val _ = Globals.linewidth := 1000000;
val _ = show_types := true;

fun emit label th = (print (label ^ "=");
  app (fn h => (print_term h; print " ==> ")) (hyp th);
  print_term (concl th); print "\n");

fun ctorsOf d =
  let
    fun try n =
      (TypeBase.constructors_of
         (mk_type (d, List.tabulate (n, fn _ => alpha)))
       handle _ => [])
    fun first [] = []
      | first (n :: ns) =
          let val cs = try n in if null cs then first ns else cs end
  in first [0, 1, 2, 3, 4] end;

fun emitDatatype label name =
  let val cs = ctorsOf name in
    if null cs then false
    else
      (print (label ^ "=");
       print (String.concatWith "; "
         (List.map (fn c =>
            let val (n, t) = dest_const c
            in n ^ ":" ^ type_to_string t end) cs));
       print "\n"; true)
  end;

val _ = emit "empty_locals_def_typed" pan_itreeSemTheory.empty_locals_def;
(* the bstate record datatype: its constructor carries the field order/types *)
val _ = if emitDatatype "bstate_typed" "bstate" then ()
  else print "bstate_typed=<not found>\n";
val _ = emit "set_var_def_typed" pan_itreeSemTheory.set_var_def;
val _ = emit "set_global_def_typed" pan_itreeSemTheory.set_global_def;
val _ = emit "set_kvar_def_typed" pan_itreeSemTheory.set_kvar_def;
val _ = emit "lookup_kvar_def_typed" pan_itreeSemTheory.lookup_kvar_def;
val _ = emit "is_valid_value_def_typed" pan_itreeSemTheory.is_valid_value_def;
val _ = emit "eval_def_typed" pan_itreeSemTheory.eval_def;
val _ = emit "mrec_def_typed" pan_itreeSemTheory.mrec_def;
val _ = emit "mrec_simps_typed" pan_itreeSemTheory.mrec_simps;
val _ = emit "mrec_bind_typed" pan_itreeSemTheory.mrec_bind;
val _ = emit "h_prog_dec_def_typed" pan_itreeSemTheory.h_prog_dec_def;
val _ = emit "h_prog_seq_def_typed" pan_itreeSemTheory.h_prog_seq_def;
val _ = emit "h_prog_assign_def_typed" pan_itreeSemTheory.h_prog_assign_def;
val _ = emit "h_prog_primitive_def_typed" pan_itreeSemTheory.h_prog_primitive_def;
val _ = emit "h_prog_store_def_typed" pan_itreeSemTheory.h_prog_store_def;
val _ = emit "h_prog_store_byte_def_typed" pan_itreeSemTheory.h_prog_store_byte_def;
val _ = emit "h_prog_store_32_def_typed" pan_itreeSemTheory.h_prog_store_32_def;
val _ = emit "h_prog_cond_def_typed" pan_itreeSemTheory.h_prog_cond_def;
val _ = emit "h_prog_while_def_typed" pan_itreeSemTheory.h_prog_while_def;
val _ = emit "h_handle_call_ret_def_typed" pan_itreeSemTheory.h_handle_call_ret_def;
val _ = emit "h_prog_call_def_typed" pan_itreeSemTheory.h_prog_call_def;
val _ = emit "h_handle_deccall_ret_def_typed" pan_itreeSemTheory.h_handle_deccall_ret_def;
val _ = emit "h_prog_deccall_def_typed" pan_itreeSemTheory.h_prog_deccall_def;
val _ = emit "h_prog_ext_call_def_typed" pan_itreeSemTheory.h_prog_ext_call_def;
val _ = emit "h_prog_raise_def_typed" pan_itreeSemTheory.h_prog_raise_def;
val _ = emit "h_prog_return_def_typed" pan_itreeSemTheory.h_prog_return_def;
val _ = emit "h_prog_sh_mem_load_def_typed" pan_itreeSemTheory.h_prog_sh_mem_load_def;
val _ = emit "h_prog_sh_mem_store_def_typed" pan_itreeSemTheory.h_prog_sh_mem_store_def;
val _ = emit "h_prog_def_typed" pan_itreeSemTheory.h_prog_def;
val _ = emit "itree_unfold_FUNPOW_Tau_typed" pan_itreeSemTheory.itree_unfold_FUNPOW_Tau;
val _ = emit "itree_evaluate_def_typed" pan_itreeSemTheory.itree_evaluate_def;
val _ = emit "ext_def_typed" pan_itreeSemTheory.ext_def;
val _ = emit "bst_def_typed" pan_itreeSemTheory.bst_def;
val _ = (print "mrec_sem_typed=";
  print (type_to_string (type_of ``mrec_sem``)); print "\n");
val _ = emit "ltree_def_typed" pan_itreeSemTheory.ltree_def;
val _ = emit "div_def_typed" pan_itreeSemTheory.div_def;
val _ = emit "FUNPOW_Ret_simp2_typed" pan_itreeSemTheory.FUNPOW_Ret_simp2;
val _ = emit "mrec_Ret_INR_typed" pan_itreeSemTheory.mrec_Ret_INR;
val _ = emit "mrec_While_typed" pan_itreeSemTheory.mrec_While;
val _ = emit "FUNPOW_Ret_strip_typed" pan_itreeSemTheory.FUNPOW_Ret_strip;
val _ = emit "FUNPOW_Ret_simp_typed" pan_itreeSemTheory.FUNPOW_Ret_simp;
val _ = emit "FUNPOW_Tau_Ret_eq_simp_typed" pan_itreeSemTheory.FUNPOW_Tau_Ret_eq_simp;
val _ = emit "bind_FUNPOW_Ret_typed" pan_itreeSemTheory.bind_FUNPOW_Ret;
val _ = emit "FUNPOW_Tau_Vis_eq_simp_typed" pan_itreeSemTheory.FUNPOW_Tau_Vis_eq_simp;
val _ = emit "FUNPOW_Vis_strip_typed" pan_itreeSemTheory.FUNPOW_Vis_strip;
val _ = emit "FUNPOW_Vis_simp_typed" pan_itreeSemTheory.FUNPOW_Vis_simp;
val _ = emit "bind_FUNPOW_Vis_typed" pan_itreeSemTheory.bind_FUNPOW_Vis;
val _ = emit "itree_bind_cases_typed" pan_itreeSemTheory.itree_bind_cases;
val _ = emit "mrec_FUNPOW_Ret_INR_typed" pan_itreeSemTheory.mrec_FUNPOW_Ret_INR;
val _ = emit "ltree_simps_typed" pan_itreeSemTheory.ltree_simps;
val _ = emit "nondiv_eq_Ret_typed" pan_itreeSemTheory.nondiv_eq_Ret;
val _ = emit "div_Tau_typed" pan_itreeSemTheory.div_Tau;
val _ = emit "div_Ret_typed" pan_itreeSemTheory.div_Ret;
val _ = emit "mrec_Assign_typed" pan_itreeSemTheory.mrec_Assign;
val _ = emit "mrec_Primitive_typed" pan_itreeSemTheory.mrec_Primitive;
val _ = emit "mrec_Store_typed" pan_itreeSemTheory.mrec_Store;
val _ = emit "mrec_StoreByte_typed" pan_itreeSemTheory.mrec_StoreByte;
val _ = emit "mrec_Store32_typed" pan_itreeSemTheory.mrec_Store32;
val _ = emit "mrec_ShMemLoad_typed" pan_itreeSemTheory.mrec_ShMemLoad;
val _ = emit "mrec_ShMemStore_typed" pan_itreeSemTheory.mrec_ShMemStore;
val _ = emit "mrec_Skip_loop_spin_typed" pan_itreeSemTheory.mrec_Skip_loop_spin;
val _ = emit "Skip_loop_spin_typed" pan_itreeSemTheory.Skip_loop_spin;
val _ = emit "mrec_Seq_typed" pan_itreeSemTheory.mrec_Seq;
val _ = emit "mrec_Dec_typed" pan_itreeSemTheory.mrec_Dec;
val _ = emit "mrec_If_typed" pan_itreeSemTheory.mrec_If;
val _ = emit "mrec_Return_typed" pan_itreeSemTheory.mrec_Return;
val _ = emit "mrec_Raise_typed" pan_itreeSemTheory.mrec_Raise;
val _ = emit "mrec_prog_simps_typed" pan_itreeSemTheory.mrec_prog_simps;
val _ = emit "mrec_prog_triv_typed" pan_itreeSemTheory.mrec_prog_triv;
val _ = emit "mrec_Call_typed" pan_itreeSemTheory.mrec_Call;
val _ = emit "mrec_DecCall_typed" pan_itreeSemTheory.mrec_DecCall;
val _ = emit "mrec_h_handle_call_ret_lemma_typed"
  pan_itreeSemTheory.mrec_h_handle_call_ret_lemma;
val _ = emit "mrec_h_handle_deccall_ret_lemma_typed"
  pan_itreeSemTheory.mrec_h_handle_deccall_ret_lemma;
val _ = emit "mrec_ExtCall_typed" pan_itreeSemTheory.mrec_ExtCall;
val _ = emit "mrec_prog_nonrec_typed" pan_itreeSemTheory.mrec_prog_nonrec;
val _ = emit "comp_ffi_def_typed" pan_itreeSemTheory.comp_ffi_def;
val _ = emit "comp_ffi_simps_typed" pan_itreeSemTheory.comp_ffi_simps;
val _ = emit "trace_prefix_def_typed" pan_itreeSemTheory.trace_prefix_def;
val _ = emit "trace_prefix_simps_typed" pan_itreeSemTheory.trace_prefix_simps;
val _ = emit "trace_prefix0_def_typed" pan_itreeSemTheory.trace_prefix0_def;
val _ = emit "trace_prefix0_simps_typed" pan_itreeSemTheory.trace_prefix0_simps;
val _ = emit "ext_access_typed" pan_itreeSemTheory.ext_access;
val _ = emit "bst_access_typed" pan_itreeSemTheory.bst_access;
val _ = emit "ext_normalise_typed" pan_itreeSemTheory.ext_normalise;
val _ = emit "bst_normalise_typed" pan_itreeSemTheory.bst_normalise;
val _ = emit "ext_bst_id_typed" pan_itreeSemTheory.ext_bst_id;
val _ = emit "bst_ext_id_typed" pan_itreeSemTheory.bst_ext_id;
val _ = emit "eval_ext_typed" pan_itreeSemTheory.eval_ext;
val _ = emit "opt_mmap_eval_ext_typed" pan_itreeSemTheory.opt_mmap_eval_ext;
val _ = emit "eval_bst_typed" pan_itreeSemTheory.eval_bst;
val _ = emit "opt_mmap_eval_bst_typed" pan_itreeSemTheory.opt_mmap_eval_bst;
val _ = emit "eval_eq_typed" pan_itreeSemTheory.eval_eq;
val _ = emit "empty_locals_defs_typed" pan_itreeSemTheory.empty_locals_defs;
val _ = emit "set_var_defs_typed" pan_itreeSemTheory.set_var_defs;
val _ = emit "set_global_defs_typed" pan_itreeSemTheory.set_global_defs;
val _ = emit "set_kvar_defs_typed" pan_itreeSemTheory.set_kvar_defs;
val _ = emit "lookup_kvar_defs_typed" pan_itreeSemTheory.lookup_kvar_defs;
val _ = emit "is_valid_value_defs_typed" pan_itreeSemTheory.is_valid_value_defs;
val _ = emit "kvar_defs2_typed" pan_itreeSemTheory.kvar_defs2;
