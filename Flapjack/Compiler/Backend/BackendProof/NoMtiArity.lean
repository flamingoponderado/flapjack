module

public import Flapjack.Compiler.Backend.Semantics.ClosProps.NoMti
public import Flapjack.Compiler.Backend.Semantics.ClosProps.Syntactic.LabelsAndArity

@[expose] public section

/-! backendProofScript.sml: `no_mti_IMP_obeys_max_app` and
`EVERY_no_mti_IMP_obeys_max_app`, the arity facts linking the original
pre-multi-argument syntax invariant to the application-arity bound. -/
namespace Flapjack.Compiler.Backend.BackendProof
open Flapjack.Compiler.Backend.ClosProps
open Flapjack.Compiler.Backend.ClosLang

/-- Original `no_mti_IMP_obeys_max_app` (`backendProofScript.sml:201`): an
expression admitted before multi-argument introduction obeys the arity bound at
every positive bound. HOL uses the mutual induction principle of
`obeys_max_app_def` (`ho_match_mp_tac obeys_max_app_ind`); Lean applies the
same generated principle with the two list motives supplied explicitly. The
proof is about four times the HOL script, which the manifest discloses. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "no_mti_IMP_obeys_max_app"]
theorem noMti_imp_obeysMaxApp (m : Nat) (exp : Exp) :
    0 < m ∧ noMti exp → obeysMaxApp m exp := by
  refine obeysMaxApp.induct
    (fun e => 0 < m ∧ noMti e → obeysMaxApp m e)
    (fun fs => 0 < m ∧ noMtiFuns fs → obeysMaxAppFuns m fs)
    (fun xs => 0 < m ∧ noMtiList xs → obeysMaxAppList m xs)
    (fun _ _ => by simp [noMti, obeysMaxApp])
    (fun _ a b c ih_a ih_b ih_c => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, ha, hb, hc⟩
      exact ⟨ih_a ⟨hm, ha⟩, ih_b ⟨hm, hb⟩, ih_c ⟨hm, hc⟩⟩)
    (fun _ bindings body ih_bindings ih_body => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, hb, hbody⟩
      exact ⟨ih_bindings ⟨hm, hb⟩, ih_body ⟨hm, hbody⟩⟩)
    (fun _ body ih => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, h⟩
      exact ih ⟨hm, h⟩)
    (fun _ body ih => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, h⟩
      exact ih ⟨hm, h⟩)
    (fun _ _ _ _ body ih => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, _, _, _, h⟩
      exact ih ⟨hm, h⟩)
    (fun _ a b ih_a ih_b => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, ha, hb⟩
      exact ⟨ih_a ⟨hm, ha⟩, ih_b ⟨hm, hb⟩⟩)
    (fun _ _ _ args _ => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨_, h⟩
      exact h.elim)
    (fun _ _ args ih => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, h⟩
      exact ih ⟨hm, h⟩)
    (fun _ _ fn args ih_fn ih_args => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, hlen, _, hargs, hfn⟩
      exact ⟨by omega, ih_fn ⟨hm, hfn⟩, ih_args ⟨hm, hargs⟩⟩)
    (fun _ _ _ bindings body ih_bindings ih_body => by
      simp only [noMti, obeysMaxApp]
      rintro ⟨hm, hbody, _, _, hfuns⟩
      exact ⟨ih_bindings ⟨hm, hfuns⟩, ih_body ⟨hm, hbody⟩⟩)
    (by simp [noMtiFuns, obeysMaxAppFuns])
    (fun _ body rest ih_body ih_rest => by
      simp only [noMtiFuns, obeysMaxAppFuns]
      rintro ⟨hm, _, hbody, hrest⟩
      exact ⟨ih_body ⟨hm, hbody⟩, ih_rest ⟨hm, hrest⟩⟩)
    (by simp [noMtiList, obeysMaxAppList])
    (fun e es ih_e ih_es => by
      simp only [noMtiList, obeysMaxAppList]
      rintro ⟨hm, he, hes⟩
      exact ⟨ih_e ⟨hm, he⟩, ih_es ⟨hm, hes⟩⟩)
    exp

/-- Original `EVERY_no_mti_IMP_obeys_max_app` (`backendProofScript.sml:213`):
pointwise arity for an expression list. HOL binds a vacuous `e3 :α` that its
statement never uses; it is omitted here (vacuous for this statement). HOL's
`EVERY no_mti exps` and `EVERY (obeys_max_app m) exps` are the pointwise
`∀ e ∈ exps` forms. -/
@[hol "cakeml/compiler/backend/proofs/backendProofScript.sml" "EVERY_no_mti_IMP_obeys_max_app"]
theorem every_noMti_imp_obeysMaxApp (m : Nat) (exps : List Exp) :
    0 < m ∧ (∀ e ∈ exps, noMti e) → ∀ e ∈ exps, obeysMaxApp m e := by
  rintro ⟨hm, hall⟩ e he
  exact noMti_imp_obeysMaxApp m e ⟨hm, hall e he⟩

end Flapjack.Compiler.Backend.BackendProof
