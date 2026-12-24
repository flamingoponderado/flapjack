module

public import Flapjack.Compiler.Backend.GcShared

@[expose] public section

/-! Status preservation for abstract forwarding-pointer updates. -/
namespace Flapjack.Compiler.Backend

/-- Replacing the data element at a heap prefix preserves the rest of the
heap and carries the original status through unchanged. -/
@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "gc_forward_ptr_thm"]
theorem gcForwardPtr_thm {α β : Type} (before after : List (HeapElement α β))
    (ys : List (HeapAddress α)) (len : Nat) (data : β)
    (address : Nat) (value : α) (ok : Bool) :
    gcForwardPtr (heapLength before) (before ++ .dataElement ys len data :: after) address value ok =
      (before ++ .forwardPointer address value len :: after, ok) := by
  induction before with
  | nil => simp [gcForwardPtr, heapLength, elLength]
  | cons head tail ih =>
    simp only [List.cons_append, heapLength, List.map_cons, List.sum_cons]
    have positive : 0 < elLength head := by cases head <;> simp [elLength]
    simp only [gcForwardPtr]
    have nonzero : elLength head + (List.map elLength tail).sum ≠ 0 := by omega
    have notInside : ¬ elLength head + (List.map elLength tail).sum < elLength head := by omega
    simp only [nonzero, notInside, ↓reduceIte]
    have sub : elLength head + (List.map elLength tail).sum - elLength head = heapLength tail := by
      simp [heapLength]
    rw [sub, ih]

@[hol "cakeml/compiler/backend/gc/gc_sharedScript.sml" "gc_forward_ptr_ok"]
theorem gcForwardPtr_ok {α β : Type} (heap : List (HeapElement α β))
    (offset address : Nat) (value : α) (ok : Bool) (result : List (HeapElement α β))
    (run : gcForwardPtr offset heap address value ok = (result, true)) : ok = true := by
  induction heap generalizing offset result with
  | nil => simp [gcForwardPtr] at run
  | cons head tail ih =>
    simp only [gcForwardPtr] at run
    split at run
    · cases head <;> simp_all
    · split at run
      · simp at run
      · cases next : gcForwardPtr (offset - elLength head) tail address value ok with
        | mk tail' status =>
          simp only [next, Prod.mk.injEq] at run
          obtain ⟨_, rfl⟩ := run
          exact ih _ tail' next

/-- HOL `gc_forward_ptr_lookup_DataElement` (`[local]` in
    `gen_gc_partialScript.sml:3008`): the forwarding-pointer update replaces one
    element by a pointer of the same word length, so any data element visible
    afterwards was already visible before. -/
theorem gcForwardPtr_lookup_dataElement {α β : Type} (hs : List (HeapElement α β))
    (n : Nat) (x : Nat) (a : α) (heap : List (HeapElement α β))
    (n1 : Nat) (xs : List (HeapAddress α)) (l' : Nat) (d : β)
    (run : gcForwardPtr n hs x a true = (heap, true))
    (found : heapLookup n1 heap = some (.dataElement xs l' d)) :
    heapLookup n1 hs = some (.dataElement xs l' d) := by
  induction hs generalizing n heap n1 with
  | nil => simp [gcForwardPtr] at run
  | cons head tail ih =>
      simp only [gcForwardPtr] at run
      by_cases h0 : n = 0
      · rw [ite_eq_left h0] at run
        cases head with
        | unused len => simp at run
        | forwardPointer p v len => simp at run
        | dataElement ys len dd =>
            simp only [elLength, Prod.mk.injEq, Nat.add_sub_cancel] at run
            obtain ⟨heapEq, _⟩ := run
            subst heapEq
            simp only [heapLookup, elLength] at found ⊢
            by_cases h1 : n1 = 0
            · simp only [ite_eq_left h1] at found ⊢
              cases found
            · by_cases h2 : n1 < len + 1
              · simp_all
              · simp_all
      · by_cases h2 : n < elLength head
        · rw [ite_eq_right h0, ite_eq_left h2] at run
          simp at run
        · rw [ite_eq_right h0, ite_eq_right h2] at run
          cases step : gcForwardPtr (n - elLength head) tail x a true with
          | mk ys ok' =>
              simp only [step, Prod.mk.injEq] at run
              obtain ⟨heapEq, okEq⟩ := run
              subst heapEq
              have stepTrue :
                  gcForwardPtr (n - elLength head) tail x a true = (ys, true) := by
                rw [step, okEq]
              simp only [heapLookup] at found ⊢
              by_cases h1 : n1 = 0
              · simp only [ite_eq_left h1] at found ⊢
                exact found
              · by_cases h3 : n1 < elLength head
                · simp_all
                · simp only [h1, h3, ↓reduceIte] at found ⊢
                  exact ih (n - elLength head) ys (n1 - elLength head) stepTrue found

/-- HOL `gc_forward_ptr_APPEND` (`[local]`): splitting the heap at a prefix,
    the forwarding-pointer update either stays inside the prefix or acts on the
    tail, and the untouched part is carried through unchanged. -/
theorem gcForwardPtr_append {α β : Type} (x0 : List (HeapElement α β)) (n : Nat)
    (a1 : Nat) (a : α) (x1 : List (HeapElement α β))
    (heap1 : List (HeapElement α β))
    (run : gcForwardPtr n (x0 ++ x1) a1 a true = (heap1, true)) :
    if n < heapLength x0 then
      ∃ y0, gcForwardPtr n x0 a1 a true = (y0, true) ∧ heap1 = y0 ++ x1
    else
      ∃ y1, gcForwardPtr (n - heapLength x0) x1 a1 a true = (y1, true) ∧
        heap1 = x0 ++ y1 := by
  induction x0 generalizing n heap1 with
  | nil =>
      simp only [List.nil_append, heapLength] at run ⊢
      exact ⟨heap1, run, rfl⟩
  | cons head tail ih =>
      simp only [List.cons_append, gcForwardPtr] at run
      by_cases h0 : n = 0
      · rw [ite_eq_left h0] at run
        cases head with
        | unused len => simp at run
        | forwardPointer p v len => simp at run
        | dataElement ys len dd =>
            simp only [elLength, Prod.mk.injEq, Nat.add_sub_cancel] at run
            obtain ⟨heapEq, _⟩ := run
            subst heapEq
            have hpos : n < heapLength (.dataElement ys len dd :: tail) := by
              have hexp : heapLength (.dataElement ys len dd :: tail) =
                  elLength (.dataElement ys len dd) + heapLength tail := by
                simp [heapLength]
              rw [hexp]
              simp only [elLength]
              omega
            rw [ite_eq_left hpos]
            exact ⟨.forwardPointer a1 a len :: tail, by simp [gcForwardPtr, elLength, h0], rfl⟩
      · by_cases h2 : n < elLength head
        · rw [ite_eq_right h0, ite_eq_left h2] at run
          simp at run
        · rw [ite_eq_right h0, ite_eq_right h2] at run
          cases step : gcForwardPtr (n - elLength head) (tail ++ x1) a1 a true with
          | mk ys ok' =>
              simp only [step, Prod.mk.injEq] at run
              obtain ⟨heapEq, okEq⟩ := run
              subst heapEq
              have stepTrue :
                  gcForwardPtr (n - elLength head) (tail ++ x1) a1 a true =
                    (ys, true) := by
                rw [step, okEq]
              have ihApp := ih (n - elLength head) ys stepTrue
              by_cases h3 : n - elLength head < heapLength tail
              · rw [ite_eq_left h3] at ihApp
                obtain ⟨y0, runY0, eqY0⟩ := ihApp
                have hlt : n < heapLength (head :: tail) := by
                  have hexp : heapLength (head :: tail) =
                      elLength head + heapLength tail := by
                    simp [heapLength]
                  rw [hexp]
                  omega
                rw [ite_eq_left hlt]
                refine ⟨head :: y0, ?_, ?_⟩
                · simp [gcForwardPtr, h0, h2, runY0]
                · simp [eqY0]
              · rw [ite_eq_right h3] at ihApp
                obtain ⟨y1, runY1, eqY1⟩ := ihApp
                have hnlt : ¬ n < heapLength (head :: tail) := by
                  have hexp : heapLength (head :: tail) =
                      elLength head + heapLength tail := by
                    simp [heapLength]
                  rw [hexp]
                  omega
                have hsub : n - heapLength (head :: tail) =
                    n - elLength head - heapLength tail := by
                  have hexp : heapLength (head :: tail) =
                      elLength head + heapLength tail := by
                    simp [heapLength]
                  rw [hexp]
                  omega
                rw [ite_eq_right hnlt]
                refine ⟨y1, ?_, ?_⟩
                · rw [hsub]
                  exact runY1
                · simp [eqY1]

end Flapjack.Compiler.Backend
