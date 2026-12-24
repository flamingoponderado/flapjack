module

public import Flapjack.Misc.FindIndex.Bounds
public import Flapjack.Misc.ListEl

@[expose] public section

namespace Flapjack.Misc

/-- Original `find_index_in_FILTER_ZIP_EQ` (`cakeml/misc/miscScript.sml:1276`): if the
    zipped pairs of `l1` and `v1` filter down to `l2`, then the positions at which a
    target `x` is found in `l1` and in `l2`'s key list index the same pair. HOL's `ZIP`
    is `List.zip`, `MAP FST` is `List.map Prod.fst`, `FILTER (P o FST)` is
    `List.filter (fun p => P p.1)`, and total `EL` is `holEl` (the `[Nonempty α]` and
    `[Nonempty β]` instances render HOL's always-inhabited types). -/
@[hol "cakeml/misc/miscScript.sml" "find_index_in_FILTER_ZIP_EQ"
  (total_function_inhabitants := [α, β])]
theorem findIndexInFilterZipEq {α β : Type} [DecidableEq α] [Nonempty α] [Nonempty β] :
    ∀ (P : α → Bool) (l1 : List α) (l2 : List (α × β)) (x : α) (n1 n2 : Nat)
      (v1 : List β) (j1 j2 : Nat),
      (l1.length = v1.length ∧
        (l1.zip v1).filter (fun p => P p.1) = l2 ∧
        findIndex x l1 n1 = some (n1 + j1) ∧
        findIndex x (l2.map Prod.fst) n2 = some (n2 + j2) ∧
        P x = true) →
      j1 < l1.length ∧ j2 < l2.length ∧ holEl j1 (l1.zip v1) = holEl j2 l2 := by
  intro P l1
  induction l1 with
  | nil =>
    intro l2 x n1 n2 v1 j1 j2 h
    obtain ⟨hlen, hfil, hfi, hfj, hpx⟩ := h
    simp [findIndex] at hfi
  | cons h t ih =>
    intro l2 x n1 n2 v1 j1 j2 h
    obtain ⟨hlen, hfil, hfi, hfj, hpx⟩ := h
    cases v1 with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons] at hlen
      have htlen : t.length = vs.length := by omega
      by_cases hx : h = x
      · subst hx
        have hj1 : j1 = 0 := by
          rw [findIndex, ite_eq_left rfl] at hfi
          have h0 : n1 + j1 = n1 := Option.some.inj hfi.symm
          omega
        have hfil2 : l2 = (h, v) :: (t.zip vs).filter (fun p => P p.1) := by
          rw [← hfil, List.zip_cons_cons, List.filter_cons, ite_eq_left (by simpa using hpx)]
        have hj2 : j2 = 0 := by
          rw [hfil2, List.map_cons, findIndex, ite_eq_left rfl] at hfj
          have h0 : n2 + j2 = n2 := Option.some.inj hfj.symm
          omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hj1]
          exact Nat.zero_lt_succ _
        · rw [hj2, hfil2]
          exact Nat.zero_lt_succ _
        · rw [hj1, hj2, hfil2]
          simp [holEl, holHd]
      · rw [findIndex] at hfi
        rw [ite_eq_right hx] at hfi
        cases j1 with
        | zero =>
          have hb := (findIndexLessLength t x (n1 + 1) n1 hfi).1
          omega
        | succ k =>
          rw [show n1 + (k + 1) = (n1 + 1) + k by omega] at hfi
          have hzip : (h :: t).zip (v :: vs) = (h, v) :: t.zip vs := List.zip_cons_cons ..
          by_cases hph : P h = true
          · have hfil2 : l2 = (h, v) :: (t.zip vs).filter (fun p => P p.1) := by
              rw [← hfil, hzip, List.filter_cons, ite_eq_left (by simpa using hph)]
            rw [hfil2, List.map_cons, findIndex, ite_eq_right (by simpa using hx)] at hfj
            cases j2 with
            | zero =>
              have hb := (findIndexLessLength _ x (n2 + 1) n2 hfj).1
              omega
            | succ k2 =>
              rw [show n2 + (k2 + 1) = (n2 + 1) + k2 by omega] at hfj
              have ihk := ih ((t.zip vs).filter (fun p => P p.1)) x (n1 + 1) (n2 + 1) vs k k2
                ⟨htlen, rfl, hfi, hfj, hpx⟩
              obtain ⟨hb1, hb2, heq⟩ := ihk
              refine ⟨?_, ?_, ?_⟩
              · simpa using Nat.succ_lt_succ hb1
              · rw [hfil2]
                simpa using Nat.succ_lt_succ hb2
              · rw [hfil2, hzip]
                simpa [holEl] using heq
          · have hfil2 : l2 = (t.zip vs).filter (fun p => P p.1) := by
              rw [← hfil, hzip, List.filter_cons, ite_eq_right (by simpa using hph)]
            have ihk := ih l2 x (n1 + 1) n2 vs k j2
              ⟨htlen, hfil2.symm, hfi, hfj, hpx⟩
            obtain ⟨hb1, hb2, heq⟩ := ihk
            refine ⟨?_, ?_, ?_⟩
            · simpa using Nat.succ_lt_succ hb1
            · exact hb2
            · rw [hzip]
              simpa [holEl] using heq

end Flapjack.Misc
