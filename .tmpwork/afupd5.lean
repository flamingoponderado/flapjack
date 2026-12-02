import Flapjack.FiniteMap.AlistExact.Lookup
import Flapjack.Misc.ListEl

namespace Flapjack

open Classical in
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_def"]
noncomputable def afUpdKey {K V : Type} (k : K) (f : V → V) : List (K × V) → List (K × V)
  | [] => []
  | (entryKey, value) :: rest =>
    if k = entryKey then (k, f value) :: rest
    else (entryKey, value) :: afUpdKey k f rest

open Classical in
@[hol "HOL/src/finite_maps/alistScript.sml" "AFUPDKEY_ALOOKUP"]
theorem afUpdKey_alookup {K V : Type} (k1 k2 : K) (f : V → V) (al : List (K × V)) :
    holALookup (afUpdKey k2 f al) k1 =
      match holALookup al k1 with
      | none => none
      | some v => if k1 = k2 then some (f v) else some v := by
  classical
  induction al with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨entryKey, value⟩ := entry
    by_cases hkk : k2 = entryKey
    · rw [show afUpdKey k2 f ((entryKey, value) :: rest) = (k2, f value) :: rest by
        simp [afUpdKey, hkk]]
      by_cases hk1 : k1 = k2
      · have hkey : k1 = entryKey := hk1.trans hkk
        have hke : entryKey = k2 := hkk.symm
        simp only [holALookup, hkey, hk1, hke]
      · have hkey : k1 ≠ entryKey := by
          intro h; exact hk1 (h.trans hkk.symm)
        simp only [holALookup, if_neg hkey, if_neg hk1]
        cases holALookup rest k1 with
        | none => rfl
        | some v => rfl
    · rw [show afUpdKey k2 f ((entryKey, value) :: rest) =
          (entryKey, value) :: afUpdKey k2 f rest by simp [afUpdKey, hkk]]
      by_cases hk1 : k1 = entryKey
      · have hne : ¬(entryKey = k2) := by intro h; exact hkk h.symm
        simp only [holALookup, hk1, if_neg hne]
      · simp only [holALookup, if_neg hk1]
        rw [ih]

end Flapjack
