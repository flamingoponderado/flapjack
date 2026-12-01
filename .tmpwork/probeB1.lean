import Flapjack.Misc.BasicFacts
import Flapjack.Misc.UpdateList
import Flapjack.Misc.Enumerate
import Flapjack.Misc.PredSet
import Flapjack.Misc.Permutes
import Flapjack.Misc.Sptree
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Insert

@[expose] public section

namespace Flapjack

open Flapjack.Misc.UpdateList

private theorem updateList_congr {α β : Type} [DecidableEq α] (f g : α → β) (x : α)
    (h : f x = g x) : ∀ ls : List (α × β), updateList f ls x = updateList g ls x := by
  intro ls
  induction ls generalizing f g with
  | nil => exact h
  | cons hd tl ih =>
    have hx : (fun y => if hd.1 = y then hd.2 else f y) x =
        (fun y => if hd.1 = y then hd.2 else g y) x := by
      simp only [h]
    exact ih _ _ hx

private theorem updateList_head_ne {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β)
    (rest : List (α × β)) (k' : α) (h : k ≠ k') :
    updateList f ((k, v) :: rest) k' = updateList f rest k' := by
  have hstep : updateList f ((k, v) :: rest) =
      updateList (fun y => if k = y then v else f y) rest := rfl
  rw [hstep]
  apply updateList_congr
  rw [if_neg h]

private theorem updateList_same_head {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β)
    (rest : List (α × β)) (h : k ∉ rest.map Prod.fst) :
    updateList f ((k, v) :: rest) k = v := by
  have hstep : updateList f ((k, v) :: rest) =
      updateList (fun y => if k = y then v else f y) rest := rfl
  rw [hstep, updateList_not_mem rest _ k h]
  rw [if_pos rfl]

theorem mapUpdateListZipSame {α β : Type} [DecidableEq α] (ks : List α) (vs : List β) :
    ∀ f : α → β, ks.length = vs.length ∧ ks.Nodup →
      ks.map (fun k => updateList f (List.zip ks vs) k) = vs := by
  induction ks generalizing vs with
  | nil =>
    intro f h
    obtain ⟨hlen, -⟩ := h
    cases vs with
    | nil => rfl
    | cons v vs => simp at hlen
  | cons k ks ih =>
    intro f h
    obtain ⟨hlen, hnodup⟩ := h
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons] at hlen
      have hlen' : ks.length = vs.length := by omega
      obtain ⟨hk, hnodup'⟩ := List.nodup_cons.mp hnodup
      rw [List.zip_cons_cons, List.map_cons]
      have hmap : ks.map (fun k' => updateList f ((k, v) :: List.zip ks vs) k') =
          ks.map (fun k' => updateList f (List.zip ks vs) k') := by
        apply List.map_congr_left
        intro k' hk'
        exact updateList_head_ne f k v (List.zip ks vs) k' (by
          intro heq
          exact hk (heq ▸ hk'))
      have hzip : k ∉ (List.zip ks vs).map Prod.fst := by
        rw [List.map_fst_zip (by omega)]
        exact hk
      rw [hmap, ih vs f ⟨hlen', hnodup'⟩,
        updateList_same_head f k v (List.zip ks vs) hzip]

theorem mapFstEnumerate {A : Type} (k : Nat) :
    ∀ ls : List A, (enumerate k ls).map Prod.fst = (List.range ls.length).map (fun i => k + i)
  | [] => rfl
  | x :: xs => by
      rw [enumerate, List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_cons]
      rw [mapFstEnumerate (k + 1) xs, Nat.add_zero]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply]
      omega

theorem cardImageEqBij {α β : Type} (f : α → β) (s : Set α) (hfin : s.Finite)
    (hcard : (f '' s).ncard = s.ncard) : holBij f s (f '' s) := by
  have hinj : Set.InjOn f s := Set.injOn_of_ncard_image_eq (hs := hfin) hcard
  unfold holBij holInj holSurj
  refine ⟨⟨fun x hx => ⟨x, hx, rfl⟩, fun x y hxy heq => hinj hxy.1 hxy.2 heq⟩,
    ⟨fun x hx => ⟨x, hx, rfl⟩, ?_⟩⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

theorem cardImageIdBij {α : Type} (f : α → α) (s : Set α) (hfin : s.Finite)
    (h : (∀ x ∈ s, f x ∈ s) ∧ (f '' s).ncard = s.ncard) : holPermutes f s := by
  obtain ⟨hsub, hcard⟩ := h
  have himage : f '' s = s := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (ht := hfin)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact hsub x hx
    · omega
  unfold holPermutes
  have hbij := cardImageEqBij f s hfin hcard
  rw [himage] at hbij
  exact hbij

theorem bijUpdate {α β : Type} [DecidableEq α] (f : α → β) (s : Set α) (t : Set β)
    (x : α) (y : β) (h : holBij f s t) (hx : x ∉ s) (hy : y ∉ t) :
    holBij (fun z => if z = x then y else f z) (insert x s : Set α) (insert y t : Set β) := by
  classical
  unfold holBij holInj holSurj at h ⊢
  obtain ⟨⟨hmap, hinj⟩, ⟨-, hsurj⟩⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro z hz
    have hz' : z ∈ (insert x s : Set α) := hz
    rw [Set.mem_insert_iff] at hz'
    show (if z = x then y else f z) ∈ (insert y t : Set β)
    rw [Set.mem_insert_iff]
    by_cases h1 : z = x
    · exact Or.inl (by simp [h1])
    · simp only [if_neg h1]
      exact Or.inr (hmap z (hz'.resolve_left h1))
  · intro z1 z2 hz heq
    obtain ⟨hz1, hz2⟩ := hz
    have hz1' : z1 ∈ (insert x s : Set α) := hz1
    have hz2' : z2 ∈ (insert x s : Set α) := hz2
    rw [Set.mem_insert_iff] at hz1' hz2'
    by_cases h1 : z1 = x
    · subst z1
      by_cases h2 : z2 = x
      · exact h2.symm
      · have hval : f z2 = y := by
          have hcopy := heq
          simp only [if_neg h2, if_true] at hcopy
          exact hcopy.symm
        exact (hy (hval ▸ hmap _ (hz2'.resolve_left h2))).elim
    · by_cases h2 : z2 = x
      · subst z2
        have hval : f z1 = y := by
          have hcopy := heq
          simp only [if_neg h1, if_true] at hcopy
          exact hcopy
        exact (hy (hval ▸ hmap _ (hz1'.resolve_left h1))).elim
      · have hval : f z1 = f z2 := by
          have hcopy := heq
          simp only [if_neg h1, if_neg h2] at hcopy
          exact hcopy
        exact hinj _ _ ⟨hz1'.resolve_left h1, hz2'.resolve_left h2⟩ hval
  · intro z hz
    have hz' : z ∈ (insert x s : Set α) := hz
    rw [Set.mem_insert_iff] at hz'
    show (if z = x then y else f z) ∈ (insert y t : Set β)
    rw [Set.mem_insert_iff]
    by_cases h1 : z = x
    · exact Or.inl (by simp [h1])
    · simp only [if_neg h1]
      exact Or.inr (hmap z (hz'.resolve_left h1))
  · intro z hz
    have hz' : z ∈ (insert y t : Set β) := hz
    rw [Set.mem_insert_iff] at hz'
    rcases hz' with rfl | hz'
    · exact ⟨x, Set.mem_insert x s, by simp⟩
    · obtain ⟨z0, hz0, hz0eq⟩ := hsurj z hz'
      have hne : z0 ≠ x := by
        intro heq
        exact hx (heq ▸ hz0)
      refine ⟨z0, Set.mem_insert_of_mem x hz0, ?_⟩
      simp only [if_neg hne]
      exact hz0eq

theorem injUpdate {α β : Type} [DecidableEq α] (f : α → β) (s : Set α) (t : Set β)
    (x : α) (y : β) (h : holInj f s t) (_hx : x ∉ s) (hy : y ∉ t) :
    holInj (fun z => if z = x then y else f z) (insert x s : Set α) (insert y t : Set β) := by
  classical
  unfold holInj at h ⊢
  obtain ⟨hmap, hinj⟩ := h
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz' : z ∈ (insert x s : Set α) := hz
    rw [Set.mem_insert_iff] at hz'
    show (if z = x then y else f z) ∈ (insert y t : Set β)
    rw [Set.mem_insert_iff]
    by_cases h1 : z = x
    · exact Or.inl (by simp [h1])
    · simp only [if_neg h1]
      exact Or.inr (hmap z (hz'.resolve_left h1))
  · intro z1 z2 hz heq
    obtain ⟨hz1, hz2⟩ := hz
    have hz1' : z1 ∈ (insert x s : Set α) := hz1
    have hz2' : z2 ∈ (insert x s : Set α) := hz2
    rw [Set.mem_insert_iff] at hz1' hz2'
    by_cases h1 : z1 = x
    · subst z1
      by_cases h2 : z2 = x
      · exact h2.symm
      · have hval : f z2 = y := by
          have hcopy := heq
          simp only [if_neg h2, if_true] at hcopy
          exact hcopy.symm
        exact (hy (hval ▸ hmap _ (hz2'.resolve_left h2))).elim
    · by_cases h2 : z2 = x
      · subst z2
        have hval : f z1 = y := by
          have hcopy := heq
          simp only [if_neg h1, if_true] at hcopy
          exact hcopy
        exact (hy (hval ▸ hmap _ (hz1'.resolve_left h1))).elim
      · have hval : f z1 = f z2 := by
          have hcopy := heq
          simp only [if_neg h1, if_neg h2] at hcopy
          exact hcopy
        exact hinj _ _ ⟨hz1'.resolve_left h1, hz2'.resolve_left h2⟩ hval

private theorem sptLookup_none_of_size_zero {α : Type} :
    ∀ t : Spt α, sptSize t = 0 → ∀ n, sptLookup n t = none
  | .ln, _, _ => rfl
  | .ls _, h, _ => by simp at h
  | .bn l r, h, n => by
      simp only [sptSize_bn] at h
      have hl : sptSize l = 0 := by omega
      have hr : sptSize r = 0 := by omega
      simp only [sptLookup, sptLookup_none_of_size_zero l hl,
        sptLookup_none_of_size_zero r hr]
      simp
  | .bs l v r, h, n => by
      simp only [sptSize_bs] at h
      omega

theorem lookupZero {α : Type} (n : Nat) (t : Spt α) (x : α)
    (h : sptLookup n t = some x) : sptSize t ≠ 0 := by
  intro hz
  have hnone := sptLookup_none_of_size_zero t hz n
  rw [h] at hnone
  simp at hnone

end Flapjack
