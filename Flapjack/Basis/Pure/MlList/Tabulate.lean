module

public import Flapjack.HolRef
public import Flapjack.Misc.List

@[expose] public section

/-!
# Cake `mllist$tabulate`

Lean counterparts of `tabulate_aux_def` and `tabulate_def` in
`cakeml/basis/pure/mllistScript.sml:486-507`, including HOL's termination
measure `m - n`, together with the source theorems `tabulate_aux_GENLIST` and
`tabulate_GENLIST`.

HOL writes the generated sequence as `GENLIST (f o FUNPOW SUC n) (m - n)`;
`FUNPOW SUC n` is the function `fun i => i + n`, so the Lean statement spells
that composed function out as `fun i => f (i + n)`.
-/

namespace Flapjack.Basis.Pure.MlList

/-- Original `tabulate_aux_def`: build the list `[f n, f (n + 1), ...]` up to
index `m` from an accumulator.  HOL's `let` bindings are the direct arguments. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "tabulate_aux_def"]
def tabulateAux {α : Type} (n m : Nat) (f : Nat → α) (acc : List α) : List α :=
  if n ≥ m then acc.reverse else tabulateAux (n + 1) m f (f n :: acc)
termination_by m - n
decreasing_by omega

/-- Original `tabulate_def`: tabulate from zero with an empty accumulator. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "tabulate_def"]
def tabulate {α : Type} (n : Nat) (f : Nat → α) : List α :=
  tabulateAux 0 n f []

/-- Flapjack infrastructure: the head/tail split of a mapped range. -/
private theorem map_range_succ {α : Type} (g : Nat → α) (k : Nat) :
    (List.range (k + 1)).map g = g 0 :: (List.range k).map (fun i => g (i + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_right_comm, List.range_succ_eq_map]
    simp [List.map_map]

/-- Flapjack infrastructure: `tabulateAux` builds the mapped range onto the
reversed accumulator. -/
private theorem tabulateAux_range {α : Type} (n m : Nat) (f : Nat → α) (acc : List α) :
    tabulateAux n m f acc
      = acc.reverse ++ (List.range (m - n)).map (fun i => f (i + n)) := by
  induction h : (m - n) using Nat.strongRecOn generalizing n acc with
  | _ k ih =>
    rw [tabulateAux]
    split
    · rename_i hge
      have hk : k = 0 := by omega
      rw [hk]
      simp
    · rename_i hlt
      have h1 : (f n :: acc).reverse = acc.reverse ++ [f n] := by simp
      have hstep := ih (m - (n + 1)) (by omega) (n + 1) (f n :: acc) (by omega)
      have hk : k = m - (n + 1) + 1 := by omega
      rw [hstep, h1, hk, map_range_succ]
      simp [List.append_assoc, Nat.add_right_comm, Nat.add_assoc]

/-- Original `tabulate_aux_GENLIST`. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "tabulate_aux_GENLIST"]
theorem tabulateAux_genlist {α : Type} (n m : Nat) (f : Nat → α) (acc : List α) :
    tabulateAux n m f acc
      = acc.reverse ++ genlist (fun i => f (i + n)) (m - n) := by
  rw [tabulateAux_range, genlist_range]

/-- Original `tabulate_GENLIST`. -/
@[hol "cakeml/basis/pure/mllistScript.sml" "tabulate_GENLIST"]
theorem tabulate_genlist {α : Type} (n : Nat) (f : Nat → α) :
    tabulate n f = genlist f n := by
  rw [tabulate, tabulateAux_genlist]
  simp [genlist_range]

end Flapjack.Basis.Pure.MlList
