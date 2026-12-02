import Flapjack.Misc.Sptree
namespace Flapjack

private theorem sptInsert_ln_even {α : Type} {x : Nat} (y : α)
    (h0 : x ≠ 0) (he : x % 2 = 0) :
    sptInsert x y Spt.ln = (sptInsert ((x - 1) / 2) y Spt.ln).bn Spt.ln := by
  conv =>
    lhs
    rw [sptInsert.eq_1, if_neg h0, if_pos he]

private theorem sptInsert_ln_odd {α : Type} {x : Nat} (y : α)
    (h0 : x ≠ 0) (he : x % 2 ≠ 0) :
    sptInsert x y Spt.ln = Spt.ln.bn (sptInsert ((x - 1) / 2) y Spt.ln) := by
  conv =>
    lhs
    rw [sptInsert.eq_1, if_neg h0, if_neg he]

/-- Inserting into the empty tree commutes with union (HOL `union_insert_LN`,
`hol4/src/finite_maps/sptreeScript.sml:1523`). -/
theorem sptUnion_sptInsert_ln {α : Type} (x : Nat) :
    ∀ (y : α) (t2 : Spt α), sptUnion (sptInsert x y Spt.ln) t2 = sptInsert x y t2 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y t2
    by_cases h0 : x = 0
    · subst h0
      cases t2 with
      | ln => simp [sptUnion]
      | ls v => simp [sptInsert, sptUnion]
      | bn l r => simp [sptInsert, sptUnion]
      | bs l v r => simp [sptInsert, sptUnion]
    · have hk : (x - 1) / 2 < x := by
        have hpos : 0 < x := Nat.pos_of_ne_zero h0
        have hdiv : (x - 1) / 2 ≤ x - 1 := Nat.div_le_self _ _
        have hlt : x - 1 < x := Nat.sub_lt hpos (by decide)
        omega
      by_cases he : x % 2 = 0
      · cases t2 with
        | ln =>
          rw [sptInsert_ln_even y h0 he]
          simp [sptUnion]
        | ls v =>
          rw [sptInsert_ln_even y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_2, if_neg h0, if_pos he]
          simp [sptUnion]
        | bn l r =>
          rw [sptInsert_ln_even y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_3, if_neg h0, if_pos he]
          simp only [sptUnion]
          rw [ih _ hk y l]
        | bs l v r =>
          rw [sptInsert_ln_even y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_4, if_neg h0, if_pos he]
          simp only [sptUnion]
          rw [ih _ hk y l]
      · cases t2 with
        | ln =>
          rw [sptInsert_ln_odd y h0 he]
          simp [sptUnion]
        | ls v =>
          rw [sptInsert_ln_odd y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_2, if_neg h0, if_neg he]
          simp [sptUnion]
        | bn l r =>
          rw [sptInsert_ln_odd y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_3, if_neg h0, if_neg he]
          simp only [sptUnion]
          rw [ih _ hk y r]
        | bs l v r =>
          rw [sptInsert_ln_odd y h0 he]
          conv =>
            rhs
            rw [sptInsert.eq_4, if_neg h0, if_neg he]
          simp only [sptUnion]
          rw [ih _ hk y r]

end Flapjack
