module

public import Flapjack.CakeParser.PegCompleteReassoc
public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Shared helpers for the `pegComplete` completeness theorems
(`papp_complete`, `dtype_complete`, `peg_linfix_complete`, `eapp_complete`). -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- The `cmlG` rule of `nPConApp`. -/
theorem cmlG_lookup_PConApp :
    cmlG.rules.lookup (mkNT .nPConApp) =
      some (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nConstructorName)] ∨
          rhs = [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-- `nTbase` is never nullable. -/
theorem not_nullable_Tbase : ¬ nullable cmlG [.nt (mkNT .nTbase)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_Tbase] at hlook
  obtain rfl := Option.some.inj hlook
  have hmem' : (∃ m, r = [.tok (.tyvarT m)]) ∨
      r = [.nt (mkNT .nTyOp)] ∨
      r = [.tok .lparT, .nt (mkNT .nTypeList2), .tok .rparT,
        .nt (mkNT .nTyOp)] ∨
      r = [.tok .lparT, .nt (mkNT .nType), .tok .rparT] := by
    simpa using hmem
  rcases hmem' with ⟨m, rfl⟩ | rfl | rfl | rfl
  · exact nullable_CONS_TOK cmlG (.tyvarT m) [] hr
  · exact not_nullable_TyOp hr
  · exact nullable_CONS_TOK cmlG .lparT
      [.nt (mkNT .nTypeList2), .tok .rparT, .nt (mkNT .nTyOp)] hr
  · exact nullable_CONS_TOK cmlG .lparT [.nt (mkNT .nType), .tok .rparT] hr

/-- `nDType` is never nullable. -/
theorem not_nullable_DType : ¬ nullable cmlG [.nt (mkNT .nDType)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  rw [cmlG_lookup_DType] at hlook
  obtain rfl := Option.some.inj hlook
  have hmem' : r = [.nt (mkNT .nDType), .nt (mkNT .nTyOp)] ∨
      r = [.nt (mkNT .nTbase)] := by
    simpa using hmem
  rcases hmem' with rfl | rfl
  · rw [mkNT, nullable_CONS_NT] at hr
    exact not_nullable_TyOp hr.1
  · exact not_nullable_Tbase hr

/-- `nPConApp` stops exactly where `nPbase` cannot start. -/
theorem stoppers_nPConApp_eq :
    stoppers .nPConApp = (firstSet cmlG [.nt (mkNT .nPbase)])ᶜ := by
  ext tk
  simp [stoppers, firstSet_nPbase, Set.mem_compl_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  tauto

/-- Failure of a nonterminal parse on an input whose head is not in its first
    set. Handles the empty input by non-`Peg0` totality. -/
theorem nt_failure_of_notin (N : Nonterminal) (hnot : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG)
    (i : List (Token × Locs))
    (hstop : i ≠ [] → (holHd i).1 ∉ firstSet cmlG [.nt (mkNT N)]) :
    ∃ fl fe, PegEval cmlPEG (i, .nt (mkNT N) id) (.failure fl fe) := by
  cases i with
  | nil =>
    exact notPeg0PegEvalNilNone (.nt (mkNT N) id) cmlPEG
      ⟨hnot, hmem, PEG_wellformed⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hnt : tk ∉ firstSet cmlG [.nt (mkNT N)] := by
      simpa [holHd] using hstop (by simp)
    simpa [pnt] using peg_respects_firstSets (mkNT N) tl tk l ⟨hnt, hnot, hmem⟩

/-- `leftmostGen` is unchanged by a `nDType` left fold. -/
theorem leftmostGen_foldl (acc : PT) (args : List PT) :
    leftmostGen (args.foldl (fun a b => mkNd (mkNT .nDType) [a, b]) acc) =
      leftmostGen acc := by
  induction args generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (mkNd (mkNT .nDType) [acc, x]), leftmostGen_mkNd_DType]

/-- `leftInsert2Gen` distributes over a `nDType` left fold. -/
theorem leftInsert2Gen_foldl (pt : PT) (P : Sum Nonterminal Nat)
    (acc : PT) (args : List PT) :
    leftInsert2Gen pt (args.foldl (fun a b => mkNd P [a, b]) acc) =
      args.foldl (fun a b => mkNd P [a, b]) (leftInsert2Gen pt acc) := by
  induction args generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (mkNd P [acc, x])]
    have hpair :
        leftInsert2Gen pt (mkNd P [acc, x]) =
          mkNd P [leftInsert2Gen pt acc, x] := by
      change leftInsert2Gen pt (.node (P, treeListLoc [acc, x]) [acc, x]) =
        mkNd P [leftInsert2Gen pt acc, x]
      rw [leftInsert2Gen_node_cons_cons]
    rw [hpair]

/-- Insertion into a single `nDType` wrapper over a one-child node. -/
theorem leftInsert2Gen_mkNd_DType (bpt : PT) (n : Sum Nonterminal Nat) (sub : PT) :
    leftInsert2Gen bpt (mkNd (mkNT .nDType) [mkNd n [sub]]) =
      mkNd (mkNT .nDType) [mkNd (mkNT .nDType) [bpt], sub] := by
  simp [leftInsert2Gen, mkNd]

/-- `leftInsert1Gen` distributes over a left fold of `mkNd` nodes. -/
theorem leftInsert1Gen_foldl (pt : PT) (P : Sum Nonterminal Nat)
    (acc : PT) (args : List PT) :
    leftInsert1Gen pt (args.foldl (fun a b => mkNd P [a, b]) acc) =
      args.foldl (fun a b => mkNd P [a, b]) (leftInsert1Gen pt acc) := by
  induction args generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (mkNd P [acc, x])]
    have hpair : leftInsert1Gen pt (mkNd P [acc, x]) =
        mkNd P [leftInsert1Gen pt acc, x] := by
      change leftInsert1Gen pt (.node (P, treeListLoc [acc, x]) [acc, x]) =
        mkNd P [leftInsert1Gen pt acc, x]
      rw [leftInsert1Gen_node_cons]
    rw [hpair]

/-- Insertion into a single-child `nEapp` node. -/
theorem leftInsert1Gen_mkNd_single (pt x : PT) (P : Sum Nonterminal Nat) :
    leftInsert1Gen pt (mkNd P [x]) = mkNd P [mkNd P [pt], x] := by
  change leftInsert1Gen pt (.node (P, treeListLoc [x]) [x]) =
    mkNd P [mkNd P [pt], x]
  rw [leftInsert1Gen_node_single]

end Flapjack.CakeParser
