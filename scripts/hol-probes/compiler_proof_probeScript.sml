(* Typed statement capture for compilerProofScript.sml. *)
load "preamble";
val _ = loadPath := (valOf (OS.Process.getEnv "CAKEML") ^ "/semantics") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/semantics/proofs") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/parsing") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/backend") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/backend/semantics") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/encoders/asm") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/inference") ::
  (valOf (OS.Process.getEnv "CAKEML") ^ "/compiler/inference/proofs") :: !loadPath;
load "semanticsTheory";
load "primTypesTheory";
load "typeSoundInvariantsTheory";
load "cmlParseTheory";
load "inferTheory";
load "inferPropsTheory";
load "envRelTheory";
load "backendTheory";
load "targetSemTheory";
load "asmTheory";
load "finite_mapTheory";
open HolKernel Parse boolLib bossLib;
open preamble inferTheory inferPropsTheory envRelTheory semanticsTheory
  typeSystemTheory;
val _ = Globals.linewidth := 1000000;
val _ = Globals.show_types := true;
val _ = new_theory "flapjack_compiler_proof_probe";

(* compilerProofTheory and type_dCanonTheory are unbuilt in the probe tree.
   Replay the compiler configuration record and the unbuilt predicates with
   their source types so the source statement can be typed over the loaded
   original backend, targetSem, semantics, typeSoundInvariants, inferProps
   and envRel theories. *)
Datatype:
  config =
    <| inferencer_config : inf_env
     ; backend_config : backend$config
     ; asm_config : α asm_config
     ; input_is_sexp       : bool
     ; exclude_prelude     : bool
     ; skip_type_inference : bool
     ; only_print_types    : bool
     ; only_print_sexp     : bool
     |>
End

Definition set_tids_tenv_def:
  set_tids_tenv (tids : num -> bool) (tenv : type_env) ⇔ T
End

Definition backend_config_ok_def:
  backend_config_ok (asm : 'a asm_config) (c : backend$config) ⇔ T
End
Definition mc_conf_ok_def:
  mc_conf_ok (mc : ('a, 'b, 'c) targetSem$machine_config) ⇔ T
End
Definition mc_init_ok_def:
  mc_init_ok (asm : 'a asm_config) (c : backend$config)
    (mc : ('a, 'b, 'c) targetSem$machine_config) ⇔ T
End

Definition initial_condition_def:
  initial_condition (st:'ffi semantics$state) (cc:α config) mc ⇔
    (st.sem_st,st.sem_env) = THE (prim_sem_env st.sem_st.ffi) ∧
    (?ctMap.
      type_sound_invariant st.sem_st st.sem_env ctMap FEMPTY {} st.tenv ∧
      FRANGE ((SND o SND) o_f ctMap) ⊆ st.type_ids) ∧
    env_rel st.tenv cc.inferencer_config ∧
    st.type_ids = count start_type_id ∧
    set_tids_tenv (count start_type_id) st.tenv ∧
    inf_set_tids_ienv (count start_type_id) cc.inferencer_config ∧
    ¬cc.input_is_sexp ∧
    ¬cc.exclude_prelude ∧
    ¬cc.skip_type_inference ∧
    ¬cc.only_print_types ∧
    ¬cc.only_print_sexp ∧
    backend_config_ok cc.asm_config cc.backend_config ∧
    mc_conf_ok mc ∧ mc_init_ok cc.asm_config cc.backend_config mc
End

val _ = print "infertype_prog_correct_typed=";
val _ = print_term (Parse.Term `
  env_rel st.tenv ienv ∧
  st.type_ids = count start_type_id ∧
  inf_set_tids_ienv (count start_type_id) ienv ∧
  set_tids_tenv (count start_type_id) st.tenv
  ⇒
  ∃c' x. infertype_prog ienv p =
    if can_type_prog st p then M_success c' else M_failure x`);
val _ = print "\n";

val _ = print "compiler_parse_prog_correct_typed=";
val _ = print_term (Parse.Term `(parse_prog s = Failure y1 y2 ⇒ parse s = NONE) ∧
    (parse_prog s = Success x1 a x2 ⇒ parse s = SOME a)`);
val _ = print "\n";

val _ = print "initial_condition_def_typed=";
val _ = print_term (concl initial_condition_def);
val _ = print "\n";
