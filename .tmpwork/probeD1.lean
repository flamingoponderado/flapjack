import Flapjack.Misc.Sptree.Range
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Lattice

@[expose] public section

namespace Flapjack

noncomputable def sptCopyShape {α β : Type} : Spt α → Spt β → Spt α
  | .ln, .ln => .ln
  | .ln, .ls _ => .ln
  | .ln, .bn t1 t2 => .bn (sptCopyShape .ln t1) (sptCopyShape .ln t2)
  | .ln, .bs _ _ _ => .ln
  | .ls x, .ln => .ls x
  | .ls x, .ls _ => .ls x
  | .ls x, .bn _ _ => .ls x
  | .ls x, .bs t1 _ t2 => .bs (sptCopyShape .ln t1) x (sptCopyShape .ln t2)
  | .bn u1 u2, .ln =>
      if sptDomain (.bn u1 u2) = (fun _ => False) then .ln else .bn u1 u2
  | .bn u1 u2, .ls _ => .bn u1 u2
  | .bn u1 u2, .bn t1 t2 => .bn (sptCopyShape u1 t1) (sptCopyShape u2 t2)
  | .bn u1 u2, .bs _ _ _ => .bn u1 u2
  | .bs u1 x u2, .ln => .bs u1 x u2
  | .bs u1 x u2, .ls _ =>
      if sptDomain (.bn u1 u2) = (fun _ => False) then .ls x else .bs u1 x u2
  | .bs u1 x u2, .bn _ _ => .bs u1 x u2
  | .bs u1 x u2, .bs t1 _ t2 => .bs (sptCopyShape u1 t1) x (sptCopyShape u2 t2)

private theorem lookup_copy_shape_LN {α β : Type} (t2 : Spt β) (n : Nat) :
    sptLookup n (sptCopyShape (.ln : Spt α) t2) = none := by
  cases t2 with
  | ln => rfl
  | ls _ => rfl
  | bn t1 t2 =>
    simp only [sptCopyShape, sptLookup]
    rw [lookup_copy_shape_LN t1 ((n - 1) / 2), lookup_copy_shape_LN t2 ((n - 1) / 2)]
    simp
  | bs t1 _ t2 =>
    simp only [sptCopyShape, sptLookup]
    rw [lookup_copy_shape_LN t1 ((n - 1) / 2), lookup_copy_shape_LN t2 ((n - 1) / 2)]
    simp

theorem lookupCopyShape {α β : Type} (t1 : Spt α) (t2 : Spt β) (n : Nat) :
    sptLookup n (sptCopyShape t1 t2) = sptLookup n t1 := by
  cases t1 with
  | ln => exact lookup_copy_shape_LN t2 n
  | ls x =>
    cases t2 <;> rfl
  | bn u1 u2 =>
    cases t2 with
    | ln =>
      simp only [sptCopyShape]
      split
      · rename_i hempty
        rw [sptLookup]
        split
        · rfl
        · split
          · have h1 : ¬ sptDomain u1 ((n - 1) / 2) := by
              intro hd
              rw [← hempty]
              simp only [sptDomain]
              simp [hd]
            rw [(sptDomain_iff_lookup u1 ((n - 1) / 2)).mp hd]
          · have h2 : ¬ sptDomain u2 ((n - 1) / 2) := by
              intro hd
              rw [← hempty]
              simp only [sptDomain]
              simp [hd]
            rw [(sptDomain_iff_lookup u2 ((n - 1) / 2)).mp hd]
      · rfl
    | ls _ => rfl
    | bn t1 t2 =>
      simp only [sptCopyShape, sptLookup]
      rw [lookupCopyShape u1 t1 ((n - 1) / 2), lookupCopyShape u2 t2 ((n - 1) / 2)]
    | bs _ _ _ => rfl
  | bs u1 x u2 =>
    cases t2 with
    | ln => rfl
    | ls _ =>
      simp only [sptCopyShape]
      split
      · rename_i hempty
        rw [sptLookup]
        split
        · rfl
        · split
          · have h1 : ¬ sptDomain u1 ((n - 1) / 2) := by
              intro hd
              rw [← hempty]
              simp only [sptDomain]
              simp [hd]
            rw [(sptDomain_iff_lookup u1 ((n - 1) / 2)).mp hd]
          · have h2 : ¬ sptDomain u2 ((n - 1) / 2) := by
              intro hd
              rw [← hempty]
              simp only [sptDomain]
              simp [hd]
            rw [(sptDomain_iff_lookup u2 ((n - 1) / 2)).mp hd]
      · rfl
    | bn _ _ => rfl
    | bs t1 _ t2 =>
      simp only [sptCopyShape, sptLookup]
      rw [lookupCopyShape u1 t1 ((n - 1) / 2), lookupCopyShape u2 t2 ((n - 1) / 2)]

end Flapjack
