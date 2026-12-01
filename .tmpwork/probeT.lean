import Flapjack.Basis.Pure.MlString.Ops

@[expose] public section

namespace Flapjack.Basis.Pure.MlString

open MlString

noncomputable def fA (f : HolChar → Bool) (s : MlString) (i j n : Nat) :
    List MlString :=
  if j < n then
    if f (strsub s j) then
      substring s i (j - i) :: fA f s (j + 1) (j + 1) n
    else fA f s i (j + 1) n
  else [substring s i (j - i)]
termination_by n - j
decreasing_by
  all_goals
    simp_wf
    omega

theorem probeT (f : HolChar → Bool) (s : MlString) (i j n : Nat) (h : j < n) :
    fA f s i j n = if f (strsub s j) then
      substring s i (j - i) :: fA f s (j + 1) (j + 1) n
    else fA f s i (j + 1) n := by
  rw [fA.eq_def]
  rw [if_pos h]

end Flapjack.Basis.Pure.MlString
