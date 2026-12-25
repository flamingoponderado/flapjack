module

public import Flapjack.Misc.SetCoe
public import Flapjack.Compiler.Backend.ClosToBvl.Proofs.Oracle
public import Flapjack.Compiler.Backend.BackendProps.OracleMonotonic
public import Flapjack.Compiler.Backend.ClosMti.Proofs.GlobalTraversal
public import Flapjack.Compiler.Backend.ClosMti.Proofs.TotalView
public import Flapjack.Compiler.Backend.ClosNumber.Proofs.GlobalInvariants
public import Flapjack.Misc.Bag
import Flapjack.Misc.Sptree.ToAList
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

@[expose] public section

/-! Domains and freshness of code accumulated from an oracle. -/
namespace Flapjack.Compiler.Backend.ClosToBvl
open Flapjack ClosLang ClosProps BackendProps

/-- Optional multi-argument introduction preserves the global-write bag. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "compile_elist_globals"]
theorem mtiCompile_elistGlobals (enabled : Bool) (maxApp : Nat) (es : List ClosLang.Exp) :
    elistGlobals (ClosMti.compile enabled maxApp es) = elistGlobals es :=
  ClosMti.compile_preserves_elist_globals maxApp enabled es

/-- Accumulated code contains exactly the labels from earlier oracle entries. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "domain_nth_code"]
theorem domain_nthCode {C A : Type} (n : Nat) (orac : Nat → C × List (Nat × A)) :
    sptDomain (nthCode orac n) =
      ⋃₀ {s : Set Nat | s ∈ (List.range n).map (fun i => ({x | x ∈ (orac i).2.map Prod.fst} : Set Nat))} := by
  induction n generalizing orac with
  | zero =>
    ext x
    change sptDomain (nthCode orac 0) x ↔
      ∃ s : Set Nat, s ∈ (List.range 0).map (fun i => ({x | x ∈ (orac i).2.map Prod.fst} : Set Nat)) ∧ x ∈ s
    simp [nthCode, sptDomain]
  | succ n ih =>
    ext x
    change sptDomain (nthCode orac (n + 1)) x ↔
      ∃ s : Set Nat, s ∈ (List.range (n + 1)).map (fun i => ({x | x ∈ (orac i).2.map Prod.fst} : Set Nat)) ∧ x ∈ s
    simp only [nthCode, sptDomain_sptUnion, sptDomainFromAList, ih]
    change (x ∈ (orac 0).2.map Prod.fst ∨
      ∃ s : Set Nat, s ∈ (List.range n).map
        (fun i => ({x | x ∈ (orac (i + 1)).2.map Prod.fst} : Set Nat)) ∧ x ∈ s) ↔ _
    simp [List.range_succ_eq_map, Function.comp_def]

/-- A monotone oracle avoids all labels in the initial and previously accumulated code. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "DISJOINT_nth_code_monotonic"]
theorem disjoint_nthCode_monotonic {C A : Type}
    (init : Spt A) (orac : Nat → C × List (Nat × A)) (v : List (Nat × A)) (n : Nat)
    (h : oracleMonotonic (fun entry : C × List (Nat × A) => {x | x ∈ entry.2.map Prod.fst})
      (· < ·) (sptDomain init) orac ∧ v = (orac n).2) :
    ∀ x, ¬ (sptDomain (sptUnion init (nthCode orac n)) x ∧ x ∈ v.map Prod.fst) := by
  obtain ⟨mono, rfl⟩ := h
  intro x ⟨inUnion, current⟩
  change sptMem x (sptUnion init (nthCode orac n)) at inUnion
  rw [sptMem_sptUnion] at inUnion
  rcases inUnion with present | past
  · have lt := mono.2 n x x present current
    omega
  · change sptDomain (nthCode orac n) x at past
    rw [domain_nthCode] at past
    change ∃ s : Set Nat,
      s ∈ (List.range n).map (fun i => ({x | x ∈ (orac i).2.map Prod.fst} : Set Nat)) ∧ x ∈ s at past
    obtain ⟨s, smem, xmem⟩ := past
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp smem
    have hi := List.mem_range.mp hi
    have lt := mono.1 i n x x hi xmem current
    omega

/-- Ordered lower and upper sets are disjoint. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "DISJOINT_LE_GT"]
theorem disjoint_le_gt (A : Set Nat) (n : Nat) (B : Set Nat)
    (h : (∀ x, x ∈ A → x ≤ n) ∧ (∀ x, x ∈ B → n < x)) :
    ∀ x, ¬ (x ∈ A ∧ x ∈ B) := by
  intro x ⟨left, right⟩
  exact (Nat.not_lt_of_ge (h.1 x left)) (h.2 x right)

/-- An oracle remains monotone when its initial set is restricted. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "oracle_monotonic_init_subset"]
theorem oracleMonotonic_initSubset {α β : Type} (f : α → Set β) (R : β → β → Prop)
    (St : Set β) (co : Nat → α) (St' : Set β)
    (h : oracleMonotonic f R St co ∧ St' ⊆ St) : oracleMonotonic f R St' co := by
  exact oracleMonotonic_subset St' St f co f co R ⟨h.2, fun _ => Set.Subset.rfl⟩ h.1

/-- Optional multi-argument introduction preserves the global-write oracle order. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "cond_mti_monotonic_elist_globals"]
theorem condMti_monotonic_elistGlobals {α β : Type} (es : List ClosLang.Exp)
    (co : Nat → α × (List ClosLang.Exp × List β)) (enabled : Bool) (maxApp : Nat)
    (h : oracleMonotonic (fun entry => setOfBag (elistGlobals entry.2.1)) (· < ·)
      (Set.ofPred (setOfBag (elistGlobals es))) co) :
    oracleMonotonic (fun entry => setOfBag (elistGlobals entry.2.1)) (· < ·)
      (Set.ofPred (setOfBag (elistGlobals (ClosMti.compile enabled maxApp es))))
      (pureCo (ClosMti.condCompileInc enabled maxApp) ∘ co) := by
  apply oracleMonotonic_subset _ _ _ _ _ _ _ ?_ h
  constructor
  · simp only [ClosMti.compile_preserves_elist_globals]
    exact fun _ hx => hx
  · intro n x hx
    cases enabled <;>
      simpa [Function.comp_def, pureCo, ClosMti.condCompileInc, ClosMti.compileInc,
        ClosMti.intro_multi_preserves_elist_globals] using hx

/-- Renumbering preserves the global-write bag of an expression list. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "elist_globals_SND_renumber_code_locs_list"]
theorem elistGlobals_renumberList (start : Nat) (es : List ClosLang.Exp) :
    elistGlobals (ClosNumber.renumberList start es).2 = elistGlobals es := by
  exact ClosNumber.renumberCodeLocs_elistGlobals.1 start es
    (ClosNumber.renumberList start es).1 (ClosNumber.renumberList start es).2 (Prod.eta _).symm

/-- Incremental numbering preserves the global-write bag. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "elist_globals_SND_ncompile_inc"]
theorem numberCompileInc_globals (start : Nat) (es : List ClosLang.Exp) :
    elistGlobals (ClosNumber.compileInc start es).2 = elistGlobals es := by
  have h := elistGlobals_renumberList (makeEven (start + max es.length 1)) es
  simp [ClosNumber.compileInc, elistGlobals, setGlobals, opGlobalBag,
    FlatProps.emptyGlobalBag, FlatProps.unionGlobalBag, h]
  funext key
  simp [bagUnion, emptyBag]

/-- Incremental numbering preserves closure global-write safety. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "number_compile_inc_esgc_free"]
theorem numberCompileInc_esgcFree (es : List ClosLang.Exp) (start : Nat) :
    (∀ e ∈ es, esgcFree e) → ∀ e ∈ (ClosNumber.compileInc start es).2, esgcFree e := by
  intro input
  have h := ClosNumber.renumberCodeLocs_esgcFree.1
    (makeEven (start + max es.length 1)) es
    (ClosNumber.renumberList (makeEven (start + max es.length 1)) es).1
    (ClosNumber.renumberList (makeEven (start + max es.length 1)) es).2 ⟨(Prod.eta _).symm, input⟩
  simpa [ClosNumber.compileInc, esgcFree, esgcFreeList] using h

/-- Incremental numbering preserves the global-write oracle order. -/
@[hol "cakeml/compiler/backend/proofs/clos_to_bvlProofScript.sml" "number_monotonic_elist_globals"]
theorem numberMonotonic_elistGlobals {α β : Type} (St : Set Nat)
    (co : Nat → (Nat × α) × (List ClosLang.Exp × β))
    (h : oracleMonotonic (fun entry => setOfBag (elistGlobals entry.2.1)) (· < ·) St co) :
    oracleMonotonic (fun entry => setOfBag (elistGlobals entry.2.1)) (· < ·) St
      (stateCo (ClosNumber.ignoreTable ClosNumber.compileInc) co) := by
  apply oracleMonotonic_subset _ _ _ _ _ _ _ ?_ h
  constructor
  · exact fun _ hx => hx
  · intro n x hx
    simpa [stateCo, ClosNumber.ignoreTable, numberCompileInc_globals] using hx

end Flapjack.Compiler.Backend.ClosToBvl
