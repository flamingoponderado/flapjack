module

public import Flapjack.Compiler.Backend.BviTailrec.Proofs.ScanSound

@[expose] public section

/-! Source-shaped code and state relations for the tail-recursion simulation.
The compilation and evaluator carriers still require HOL source review. -/
namespace Flapjack.Compiler.Backend.BviTailrec
open Bvi BvlSem

/-- Relation between an original code tree and its transformed code tree. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_def"]
def codeRel (source target : Spt (Nat × Bvi.Exp)) : Prop :=
  ∀ loc arity body op, sptLookup loc source = some (arity, body) →
    (checkExpOriginal loc arity body = none → sptLookup loc target = some (arity, body)) ∧
    (checkExpOriginal loc arity body = some op → ∃ workerLoc,
      ∀ wrapper worker, compileExpSource loc workerLoc arity body = some (wrapper, worker) →
        sptLookup loc target = some (arity, wrapper) ∧
        sptLookup workerLoc target = some (arity + 1, worker))

/-- An optimized function and its worker are present at their designated
locations in a transformed code tree. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "optimized_code_def"]
def optimizedCode (loc arity : Nat) (body : Bvi.Exp) (workerLoc : Nat)
    (code : Spt (Nat × Bvi.Exp)) (op : AssocOp) : Prop :=
  ∃ wrapper worker, compileExpSource loc workerLoc arity body = some (wrapper, worker) ∧
    checkExpOriginal loc arity body = some op ∧
    sptLookup loc code = some (arity, wrapper) ∧
    sptLookup workerLoc code = some (arity + 1, worker)

/-- An optimized entry installs the exact source-shaped rewritten worker at
the worker label and arity. -/
theorem optimizedCode_worker_lookup (loc arity : Nat) (body : Bvi.Exp) (workerLoc : Nat)
    (code : Spt (Nat × Bvi.Exp)) (op : AssocOp)
    (optimized : optimizedCode loc arity body workerLoc code op) :
    sptLookup workerLoc code = some (arity + 1,
      (rewriteSource loc workerLoc op arity (List.replicate arity .any) body).2) := by
  obtain ⟨wrapper, worker, compiled, check, _, workerFound⟩ := optimized
  simp [compileExpSource, check] at compiled
  obtain ⟨_, rfl⟩ := compiled
  exact workerFound

/-- The worker lookup resolves the original arguments with their new
accumulator appended. -/
theorem optimizedCode_find_worker (loc arity : Nat) (body : Bvi.Exp) (workerLoc : Nat)
    (code : Spt (Nat × Bvi.Exp)) (op : AssocOp) (args : List Value) (accumulator : Value)
    (optimized : optimizedCode loc arity body workerLoc code op) (length : args.length = arity) :
    findCode (some workerLoc) (args ++ [accumulator]) code =
      some (args ++ [accumulator],
        (rewriteSource loc workerLoc op arity (List.replicate arity .any) body).2) := by
  have found := optimizedCode_worker_lookup loc arity body workerLoc code op optimized
  simp [findCode, found, length]

/-- A failed source compilation remains failed at the next worker location. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "compile_exp_next_addr"]
theorem compileExpSource_none_next (loc next arity : Nat) (body : Bvi.Exp)
    (failed : compileExpSource loc next arity body = none) :
    compileExpSource loc (next + Flapjack.bvlToBviNamespaces) arity body = none := by
  cases check : checkExpOriginal loc arity body <;> simp_all [compileExpSource]

/-- A failed source check produces no compiled expression pair. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "check_exp_NONE_compile_exp"]
theorem compileExpSource_of_check_none (loc arity : Nat) (body : Bvi.Exp) (next : Nat)
    (check : checkExpOriginal loc arity body = none) :
    compileExpSource loc next arity body = none := by
  simp [compileExpSource, check]

/-- A successful source check produces a compiled expression pair. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "check_exp_SOME_compile_exp"]
theorem compileExpSource_of_check_some (loc arity : Nat) (body : Bvi.Exp) (op : AssocOp) (next : Nat)
    (check : checkExpOriginal loc arity body = some op) :
    ∃ pair, compileExpSource loc next arity body = some pair := by
  simp [compileExpSource, check]

/-- Related code retains the original arity at every original location. -/
theorem codeRel_lookup_arity (source target : Spt (Nat × Bvi.Exp)) (h : codeRel source target)
    (loc arity : Nat) (body : Bvi.Exp) (lookup : sptLookup loc source = some (arity, body)) :
    ∃ compiled, sptLookup loc target = some (arity, compiled) := by
  cases check : checkExpOriginal loc arity body with
  | none => exact ⟨body, (h loc arity body .noop lookup).1 check⟩
  | some op =>
    obtain ⟨workerLoc, workerLookup⟩ := (h loc arity body op lookup).2 check
    obtain ⟨⟨wrapper, worker⟩, compiled⟩ := compileExpSource_of_check_some loc arity body op workerLoc check
    exact ⟨wrapper, (workerLookup wrapper worker compiled).1⟩

/-- A direct call that resolves in the original code also resolves in the
related target code. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_find_code_SOME"]
theorem codeRel_findCode_some {loc : Nat} (source target : Spt (Nat × Bvi.Exp))
    (args actualArgs : List Value) (body : Bvi.Exp)
    (premises : codeRel source target ∧
      findCode (some loc) args source = some (actualArgs, body)) :
    findCode (some loc) args target ≠ none := by
  obtain ⟨h, run⟩ := premises
  cases lookup : sptLookup loc source with
  | none => simp [findCode, lookup] at run
  | some pair =>
    obtain ⟨arity, oldBody⟩ := pair
    have length : args.length = arity := by
      by_contra wrong
      simp [findCode, lookup, wrong] at run
    obtain ⟨compiled, found⟩ := codeRel_lookup_arity source target h loc arity oldBody lookup
    simp [findCode, found, length]

/-- An indirect call that resolves through a code pointer in the original
code also resolves in the related target code. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_find_code_NONE"]
theorem codeRel_findCode_none (source target : Spt (Nat × Bvi.Exp))
    (args actualArgs : List Value) (body : Bvi.Exp)
    (premises : codeRel source target ∧ findCode none args source = some (actualArgs, body)) :
    findCode none args target ≠ none := by
  obtain ⟨h, run⟩ := premises
  cases empty : args.isEmpty with
  | true => simp [findCode, empty] at run
  | false =>
    cases last : Flapjack.holLast args with
    | codePtr loc =>
      cases lookup : sptLookup loc source with
      | none => simp [findCode, empty, last, lookup] at run
      | some pair =>
        obtain ⟨arity, oldBody⟩ := pair
        have length : args.length = arity + 1 := by
          by_contra wrong
          simp [findCode, empty, last, lookup, wrong] at run
        obtain ⟨compiled, found⟩ := codeRel_lookup_arity source target h loc arity oldBody lookup
        simp [findCode, empty, last, found, length]
    | _ => simp [findCode, empty, last] at run

/-- The source code domain is included in the related target code domain. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_domain"]
theorem codeRel_domain (source target : Spt (Nat × Bvi.Exp)) (h : codeRel source target) :
    ∀ loc, sptMem loc source → sptMem loc target := by
  intro loc mem
  obtain ⟨⟨arity, body⟩, lookup⟩ := (sptMem_iff_lookup loc source).mp mem
  obtain ⟨compiled, found⟩ := codeRel_lookup_arity source target h loc arity body lookup
  exact (sptMem_iff_lookup loc target).mpr ⟨(arity, compiled), found⟩

/-- Extending a related target tree preserves the code relation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_subspt"]
theorem codeRel_subspt (source target extended : Spt (Nat × Bvi.Exp))
    (h : codeRel source target ∧ sptSubspt target extended) : codeRel source extended := by
  obtain ⟨related, subset⟩ := h
  intro loc arity body op lookup
  obtain ⟨unchanged, optimized⟩ := related loc arity body op lookup
  constructor
  · intro check
    have found := unchanged check
    have mem := (sptMem_iff_lookup loc target).mpr ⟨_, found⟩
    exact (subset loc mem).2.trans found
  · intro check
    obtain ⟨workerLoc, worker⟩ := optimized check
    refine ⟨workerLoc, ?_⟩
    intro wrapper body' compiled
    obtain ⟨originalFound, workerFound⟩ := worker wrapper body' compiled
    have originalMem := (sptMem_iff_lookup loc target).mpr ⟨_, originalFound⟩
    have workerMem := (sptMem_iff_lookup workerLoc target).mpr ⟨_, workerFound⟩
    exact ⟨(subset loc originalMem).2.trans originalFound,
      (subset workerLoc workerMem).2.trans workerFound⟩

/-- A right-hand union lookup survives when the two tree domains are
disjoint. -/
theorem lookup_union_right_of_disjoint {α : Type} (left right : Spt α)
    (disjoint : ∀ n, sptMem n right → ¬sptMem n left) (key : Nat) (value : α)
    (found : sptLookup key right = some value) :
    sptLookup key (sptUnion left right) = some value := by
  have noLeft : ¬sptMem key left := disjoint key ((sptMem_iff_lookup key right).mpr ⟨value, found⟩)
  cases lookup : sptLookup key left with
  | none => simp [sptLookup_sptUnion, lookup, found]
  | some old => exact (noLeft ((sptMem_iff_lookup key left).mpr ⟨old, lookup⟩)).elim

/-- Disjoint target installations preserve the code relation under
left-biased code-tree union. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "code_rel_union"]
theorem codeRel_union (x y t s : Spt (Nat × Bvi.Exp))
    (h : codeRel x y ∧ codeRel t s ∧ (∀ n, sptMem n s → ¬sptMem n y)) :
    codeRel (sptUnion x t) (sptUnion y s) := by
  obtain ⟨leftRel, rightRel, disjoint⟩ := h
  intro loc arity body op lookup
  cases leftLookup : sptLookup loc x with
  | some old =>
    have found : sptLookup loc x = some (arity, body) := by
      simpa [sptLookup_sptUnion, leftLookup] using lookup
    obtain ⟨unchanged, optimized⟩ := leftRel loc arity body op found
    constructor
    · intro check
      simp [sptLookup_sptUnion, unchanged check]
    · intro check
      obtain ⟨workerLoc, workers⟩ := optimized check
      refine ⟨workerLoc, ?_⟩
      intro wrapper worker compiled
      obtain ⟨originalFound, workerFound⟩ := workers wrapper worker compiled
      exact ⟨by simp [sptLookup_sptUnion, originalFound], by simp [sptLookup_sptUnion, workerFound]⟩
  | none =>
    have found : sptLookup loc t = some (arity, body) := by
      simpa [sptLookup_sptUnion, leftLookup] using lookup
    obtain ⟨unchanged, optimized⟩ := rightRel loc arity body op found
    constructor
    · intro check
      exact lookup_union_right_of_disjoint y s disjoint loc _ (unchanged check)
    · intro check
      obtain ⟨workerLoc, workers⟩ := optimized check
      refine ⟨workerLoc, ?_⟩
      intro wrapper worker compiled
      obtain ⟨originalFound, workerFound⟩ := workers wrapper worker compiled
      exact ⟨lookup_union_right_of_disjoint y s disjoint loc _ originalFound,
        lookup_union_right_of_disjoint y s disjoint workerLoc _ workerFound⟩

/-- Function-list compilation never reduces the number of entries. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "compile_each_LENGTH"]
theorem compileEachSource_length (next : Nat) (code : List (Nat × Nat × Bvi.Exp)) :
    code.length ≤ (compileEachSource next code).2.length := by
  induction code generalizing next with
  | nil => simp [compileEachSource]
  | cons entry rest ih =>
    obtain ⟨loc, arity, body⟩ := entry
    cases compiled : compileExpSource loc next arity body with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last code =>
        have h := ih next
        simp only [tail] at h
        simpa [compileEachSource, compiled, tail] using h
    | some pair =>
      obtain ⟨wrapper, worker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last code =>
        have h := ih (next + Flapjack.bvlToBviNamespaces)
        simp only [tail] at h
        simp [compileEachSource, compiled, tail]
        omega
/-- The next worker label advances by a whole number of namespace steps. -/
theorem compileEachSource_next_mono (next : Nat) (code : List (Nat × Nat × Bvi.Exp)) :
    ∃ k, (compileEachSource next code).1 = next + Flapjack.bvlToBviNamespaces * k := by
  induction code generalizing next with
  | nil => exact ⟨0, by simp [compileEachSource]⟩
  | cons entry rest ih =>
    obtain ⟨loc, arity, body⟩ := entry
    cases compiled : compileExpSource loc next arity body with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last code =>
        obtain ⟨k, h⟩ := ih next
        simp only [tail] at h
        exact ⟨k, by simpa [compileEachSource, compiled, tail] using h⟩
    | some pair =>
      obtain ⟨wrapper, worker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last code =>
        obtain ⟨k, h⟩ := ih (next + Flapjack.bvlToBviNamespaces)
        simp only [tail] at h
        refine ⟨k + 1, ?_⟩
        simpa [compileEachSource, compiled, tail, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
/-- Each compiled label is an original label or a fresh worker allocated
in the namespace interval traversed by compilation. -/
theorem compileEachSource_mem (code : List (Nat × Nat × Bvi.Exp)) (next label : Nat)
    (member : label ∈ ((compileEachSource next code).2.map Prod.fst)) :
    label ∈ code.map Prod.fst ∨
      (next ≤ label ∧ label < (compileEachSource next code).1 ∧
        ∃ k, label = next + k * Flapjack.bvlToBviNamespaces) := by
  induction code generalizing next with
  | nil => simp [compileEachSource] at member
  | cons entry rest ih =>
    obtain ⟨loc, arity, body⟩ := entry
    cases compiled : compileExpSource loc next arity body with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last output =>
        have tailIH := ih next
        simp only [tail] at tailIH
        simp only [compileEachSource, compiled, tail, List.map_cons, List.mem_cons] at member ⊢
        rcases member with same | other
        · exact Or.inl (Or.inl same)
        · rcases tailIH other with found | new
          · exact Or.inl (Or.inr found)
          · exact Or.inr new
    | some pair =>
      obtain ⟨wrapper, worker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last output =>
        have tailIH := ih (next + Flapjack.bvlToBviNamespaces)
        simp only [tail] at tailIH
        have ⟨k, bound⟩ := compileEachSource_next_mono (next + Flapjack.bvlToBviNamespaces) rest
        simp only [tail] at bound
        simp only [compileEachSource, compiled, tail, List.map_cons, List.mem_cons] at member ⊢
        rcases member with same | same | other
        · exact Or.inl (Or.inl same)
        · subst label
          right
          refine ⟨by omega, ?_, 0, by simp⟩
          have positive : 0 < Flapjack.bvlToBviNamespaces := by decide
          omega
        · rcases tailIH other with found | ⟨lo, hi, j, eq⟩
          · exact Or.inl (Or.inr found)
          · right
            refine ⟨by omega, hi, j + 1, ?_⟩
            simp only [Nat.add_mul, Nat.one_mul]
            omega

/-- Compiling a function list retains every original label. -/
theorem compileEachSource_preserves_labels (code : List (Nat × Nat × Bvi.Exp)) (next label : Nat)
    (member : label ∈ code.map Prod.fst) :
    label ∈ (compileEachSource next code).2.map Prod.fst := by
  induction code generalizing next with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨loc, arity, body⟩ := entry
    simp only [List.map_cons, List.mem_cons] at member
    cases compiled : compileExpSource loc next arity body with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last output =>
        simp only [compileEachSource, compiled, tail, List.map_cons, List.mem_cons]
        rcases member with same | other
        · exact Or.inl same
        · exact Or.inr (by simpa [tail] using ih next other)
    | some pair =>
      obtain ⟨wrapper, worker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last output =>
        simp only [compileEachSource, compiled, tail, List.map_cons, List.mem_cons]
        rcases member with same | other
        · exact Or.inl same
        · exact Or.inr (Or.inr (by simpa [tail] using ih (next + Flapjack.bvlToBviNamespaces) other))

/-- Compilation keeps the first function label and arity, so installation
returns the same entry-point pointer on both sides. -/
theorem compileEachSource_head (next loc arity : Nat) (body : Bvi.Exp)
    (rest : List (Nat × Nat × Bvi.Exp)) :
    ∃ compiledBody outputRest,
      (compileEachSource next ((loc, arity, body) :: rest)).2 =
        (loc, arity, compiledBody) :: outputRest := by
  cases compiled : compileExpSource loc next arity body with
  | none =>
    cases tail : compileEachSource next rest with
    | mk last output => exact ⟨body, output, by simp [compileEachSource, compiled, tail]⟩
  | some pair =>
    obtain ⟨wrapper, worker⟩ := pair
    cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
    | mk last output =>
      exact ⟨wrapper, (next, arity + 1, worker) :: output, by simp [compileEachSource, compiled, tail]⟩

/-- A name is free if it cannot be reached by advancing the worker namespace. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "free_names_def"]
def freeNames (next name : Nat) : Prop :=
  ∀ k, next + Flapjack.bvlToBviNamespaces * k ≠ name

/-- A label free from the current worker namespace remains free after any
number of worker allocations. -/
theorem freeNames_advance (next name steps : Nat) (free : freeNames next name) :
    freeNames (next + Flapjack.bvlToBviNamespaces * steps) name := by
  intro k eq
  apply free (steps + k)
  simpa [Nat.mul_add, Nat.add_assoc] using eq

/-- A free name remains free after advancing by one worker namespace. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "more_free_names"]
theorem freeNames_advance_one (next name : Nat) (free : freeNames next name) :
    freeNames (next + Flapjack.bvlToBviNamespaces) name := by
  simpa using freeNames_advance next name 1 free

/-- A free name differs from the current worker label. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "is_free_name"]
theorem freeNames_ne_current (next name : Nat) (free : freeNames next name) : next ≠ name := by
  simpa using free 0

/-- Function-list compilation preserves a label's freedom at the resulting
next worker location. -/
theorem compileEachSource_preserves_free (next name : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (free : freeNames next name) : freeNames (compileEachSource next code).1 name := by
  obtain ⟨steps, advance⟩ := compileEachSource_next_mono next code
  rw [advance]
  exact freeNames_advance next name steps free

/-- A free label absent from the input cannot be introduced by compilation. -/
theorem compileEachSource_avoids_free (next name : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (free : freeNames next name) (absent : name ∉ code.map Prod.fst) :
    name ∉ (compileEachSource next code).2.map Prod.fst := by
  intro member
  rcases compileEachSource_mem code next name member with old | ⟨_, _, k, eq⟩
  · exact absent old
  · apply free k
    simpa [Nat.mul_comm] using eq.symm

/-- Advancing the worker namespace preserves freedom for every list entry. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "EVERY_free_names_SUCSUC"]
theorem everyFreeNames_advance {α : Type} (n : Nat) (xs : List (Nat × α))
    (free : xs.Forall (fun entry => freeNames n entry.1)) :
    xs.Forall (fun entry => freeNames (n + Flapjack.bvlToBviNamespaces) entry.1) := by
  exact free.imp (fun _ h => freeNames_advance_one n _ h)

/-- A successful first-match lookup inherits freedom from its input list. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "EVERY_free_names_thm"]
theorem everyFreeNames_lookup {α : Type} (next : Nat) (prog : List (Nat × α))
    (loc : Nat) (x : α)
    (premises : prog.Forall (fun entry => freeNames next entry.1) ∧
      sptLookup loc (sptFromAList prog) = some x) : freeNames next loc := by
  have member : (loc, x) ∈ prog :=
    sptAListLookup_mem loc prog x (by simpa [sptLookup_sptFromAList] using premises.2)
  exact (List.forall_iff_forall_mem.mp premises.1) (loc, x) member

/-- Compilation neither introduces a free absent name nor consumes its
freedom at the next worker location. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "compile_each_intro"]
theorem compileEachSource_intro (xs : List (Nat × Nat × Bvi.Exp)) (n : Nat)
    (ys : List (Nat × Nat × Bvi.Exp)) (n1 name : Nat)
    (premises : name ∉ xs.map Prod.fst ∧ freeNames n name ∧
      compileEachSource n xs = (n1, ys)) :
    name ∉ ys.map Prod.fst ∧ freeNames n1 name := by
  obtain ⟨absent, free, compiled⟩ := premises
  have avoid := compileEachSource_avoids_free n name xs free absent
  have preserved := compileEachSource_preserves_free n name xs free
  rw [compiled] at avoid preserved
  exact ⟨avoid, preserved⟩

/-- Any label below the next worker is free. -/
theorem freeNames_of_lt (next name : Nat) (bound : name < next) : freeNames next name := by
  intro k eq
  omega

/-- Every compiled label is free from the resulting worker namespace. -/
theorem compileEachSource_output_free (next : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (free : ∀ name ∈ code.map Prod.fst, freeNames next name) :
    ∀ name ∈ (compileEachSource next code).2.map Prod.fst,
      freeNames (compileEachSource next code).1 name := by
  intro name member
  rcases compileEachSource_mem code next name member with old | ⟨_, bound, _⟩
  · exact compileEachSource_preserves_free next name code (free name old)
  · exact freeNames_of_lt _ _ bound

/-- Distinct input labels and free worker names yield distinct compiled labels. -/
theorem compileEachSource_labels_nodup (code : List (Nat × Nat × Bvi.Exp)) (next : Nat)
    (unique : (code.map Prod.fst).Nodup)
    (free : ∀ name ∈ code.map Prod.fst, freeNames next name) :
    ((compileEachSource next code).2.map Prod.fst).Nodup := by
  induction code generalizing next with
  | nil => simp [compileEachSource]
  | cons entry rest ih =>
    obtain ⟨loc, arity, body⟩ := entry
    have unique' : loc ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa using unique
    have freeLoc : freeNames next loc := free loc (by simp)
    have freeRest : ∀ name ∈ rest.map Prod.fst, freeNames next name := by
      intro name member
      exact free name (by simp [member])
    cases compiled : compileExpSource loc next arity body with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last output =>
        have avoidLoc := compileEachSource_avoids_free next loc rest freeLoc unique'.1
        have distinct := ih next unique'.2 freeRest
        simpa [compileEachSource, compiled, tail] using (List.nodup_cons.mpr ⟨by simpa [tail] using avoidLoc, by simpa [tail] using distinct⟩ :
          (loc :: output.map Prod.fst).Nodup)
    | some pair =>
      obtain ⟨wrapper, worker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last output =>
        have freeRest' : ∀ name ∈ rest.map Prod.fst, freeNames (next + Flapjack.bvlToBviNamespaces) name := by
          intro name member
          simpa using freeNames_advance next name 1 (freeRest name member)
        have locFree : freeNames (next + Flapjack.bvlToBviNamespaces) loc := by
          simpa using freeNames_advance next loc 1 freeLoc
        have workerFree : freeNames (next + Flapjack.bvlToBviNamespaces) next := by
          apply freeNames_of_lt
          have positive : 0 < Flapjack.bvlToBviNamespaces := by decide
          omega
        have workerAbsent : next ∉ rest.map Prod.fst := by
          intro h
          exact freeNames_ne_current next next (freeRest next h) rfl
        have avoidLoc := compileEachSource_avoids_free (next + Flapjack.bvlToBviNamespaces) loc rest locFree unique'.1
        have avoidWorker := compileEachSource_avoids_free (next + Flapjack.bvlToBviNamespaces) next rest workerFree workerAbsent
        have distinct := ih (next + Flapjack.bvlToBviNamespaces) unique'.2 freeRest'
        have neq : loc ≠ next := (freeNames_ne_current next loc freeLoc).symm
        have all : (loc :: next :: output.map Prod.fst).Nodup := by
          apply List.nodup_cons.mpr
          refine ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
          · simp [neq, tail] at avoidLoc ⊢
            exact avoidLoc
          · simpa [tail] using avoidWorker
          · simpa [tail] using distinct
        simpa [compileEachSource, compiled, tail] using all

/-- Each original function remains unchanged or is replaced by its wrapper
and worker in the compiled function list. -/
theorem compileEachSource_entry (code : List (Nat × Nat × Bvi.Exp)) (next loc arity : Nat) (body : Bvi.Exp) (op : AssocOp)
    (member : (loc, arity, body) ∈ code) :
    (checkExpOriginal loc arity body = none → (loc, arity, body) ∈ (compileEachSource next code).2) ∧
    (checkExpOriginal loc arity body = some op → ∃ k,
      ∀ wrapper worker, compileExpSource loc (next + Flapjack.bvlToBviNamespaces * k) arity body =
          some (wrapper, worker) →
        (loc, arity, wrapper) ∈ (compileEachSource next code).2 ∧
        (next + Flapjack.bvlToBviNamespaces * k, arity + 1, worker) ∈
          (compileEachSource next code).2) := by
  induction code generalizing next with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨headLoc, headArity, headBody⟩ := entry
    simp only [List.mem_cons] at member
    cases compiled : compileExpSource headLoc next headArity headBody with
    | none =>
      cases tail : compileEachSource next rest with
      | mk last output =>
        simp only [compileEachSource, compiled, tail]
        rcases member with same | other
        · cases same
          constructor
          · intro _; simp
          · intro check
            obtain ⟨⟨wrapper, worker⟩, existsRun⟩ := compileExpSource_of_check_some loc arity body op next check
            rw [compiled] at existsRun
            contradiction
        · have both := ih next other
          simp only [tail] at both
          constructor
          · intro check; exact List.mem_cons_of_mem _ (both.1 check)
          · intro check
            obtain ⟨k, found⟩ := both.2 check
            exact ⟨k, fun wrapper worker run =>
              ⟨List.mem_cons_of_mem _ (found wrapper worker run).1,
                List.mem_cons_of_mem _ (found wrapper worker run).2⟩⟩
    | some pair =>
      obtain ⟨headWrapper, headWorker⟩ := pair
      cases tail : compileEachSource (next + Flapjack.bvlToBviNamespaces) rest with
      | mk last output =>
        simp only [compileEachSource, compiled, tail]
        rcases member with same | other
        · cases same
          constructor
          · intro check
            simp [compileExpSource, check] at compiled
          · intro _
            refine ⟨0, ?_⟩
            intro wrapper worker run
            simp only [Nat.mul_zero, Nat.add_zero] at run ⊢
            rw [compiled] at run
            cases run
            exact ⟨by simp, by simp⟩
        · have both := ih (next + Flapjack.bvlToBviNamespaces) other
          simp only [tail] at both
          constructor
          · intro check; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (both.1 check))
          · intro check
            obtain ⟨k, found⟩ := both.2 check
            refine ⟨k + 1, ?_⟩
            intro wrapper worker run
            have labelEq : next + Flapjack.bvlToBviNamespaces * (k + 1) =
                (next + Flapjack.bvlToBviNamespaces) + Flapjack.bvlToBviNamespaces * k := by
              simp [Nat.mul_add]
              omega
            rw [labelEq] at run ⊢
            exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (found wrapper worker run).1),
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (found wrapper worker run).2)⟩

/-- A distinct association list maps each present key to its listed value. -/
theorem sptFromAList_lookup_of_mem {α : Type} (entries : List (Nat × α)) (key : Nat) (value : α)
    (unique : (entries.map Prod.fst).Nodup) (member : (key, value) ∈ entries) :
    sptLookup key (sptFromAList entries) = some value := by
  induction entries with
  | nil => simp at member
  | cons entry rest ih =>
    obtain ⟨head, val⟩ := entry
    simp only [List.map_cons, List.nodup_cons] at unique
    simp only [List.mem_cons, Prod.mk.injEq] at member
    rw [sptFromAList]
    rcases member with ⟨sameKey, sameValue⟩ | other
    · subst head
      subst val
      exact sptLookup_sptInsert_same key value _
    · have ne : key ≠ head := by
        intro eq
        subst head
        apply unique.1
        exact List.mem_map_of_mem other
      rw [sptLookup_sptInsert_ne head key val _ ne]
      exact ih unique.2 other

/-- Compiling distinct functions with free worker labels establishes the
code relation between the original and compiled trees. -/
theorem compileEachSource_codeRel (next : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (unique : (code.map Prod.fst).Nodup)
    (free : ∀ name ∈ code.map Prod.fst, freeNames next name) :
    codeRel (sptFromAList code) (sptFromAList (compileEachSource next code).2) := by
  have compiledUnique := compileEachSource_labels_nodup code next unique free
  intro loc arity body op lookup
  have member : (loc, arity, body) ∈ code :=
    sptAListLookup_mem loc code (arity, body) (by simpa [sptLookup_sptFromAList] using lookup)
  have facts := compileEachSource_entry code next loc arity body op member
  constructor
  · intro check
    exact sptFromAList_lookup_of_mem _ loc (arity, body) compiledUnique (facts.1 check)
  · intro check
    obtain ⟨k, entries⟩ := facts.2 check
    refine ⟨next + Flapjack.bvlToBviNamespaces * k, ?_⟩
    intro wrapper worker run
    obtain ⟨wrapperMem, workerMem⟩ := entries wrapper worker run
    exact ⟨sptFromAList_lookup_of_mem _ loc (arity, wrapper) compiledUnique wrapperMem,
      sptFromAList_lookup_of_mem _ (next + Flapjack.bvlToBviNamespaces * k)
        (arity + 1, worker) compiledUnique workerMem⟩

/-- Worker labels use namespace residue two. -/
def inWorkerNamespace (name : Nat) : Prop := name % Flapjack.bvlToBviNamespaces = 2

/-- Source namespace relation between the original and transformed code. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "namespace_rel_def"]
def namespaceRel {α : Type} (source target : Spt α) : Prop :=
  (∀ n, sptMem n target ∧ Flapjack.bvlNumStubs ≤ n →
    if n % Flapjack.bvlToBviNamespaces = 2 then ¬sptMem n source else sptMem n source) ∧
  (∀ n, sptMem n source ∧ Flapjack.bvlNumStubs ≤ n → ¬inWorkerNamespace n) ∧
  (∀ n, sptMem n target ∧ n < Flapjack.bvlNumStubs → sptMem n source)

/-- A tree built from an association list contains exactly its listed keys. -/
theorem sptFromAList_mem_iff {α : Type} (code : List (Nat × α)) (name : Nat) :
    sptMem name (sptFromAList code) ↔ name ∈ code.map Prod.fst := by
  induction code with
  | nil => simp [sptFromAList, sptMem, sptDomain]
  | cons entry rest ih =>
    obtain ⟨key, value⟩ := entry
    simp [sptFromAList, sptMem_sptInsert, ih]

/-- Compilation places original and worker labels in their source namespaces. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "compile_each_namespace_rel"]
theorem compileEach_namespaceRel (next : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (next1 : Nat) (prog2 : List (Nat × Nat × Bvi.Exp))
    (premises : compileEachSource next code = (next1, prog2) ∧
      inWorkerNamespace next ∧ Flapjack.bvlNumStubs ≤ next ∧
      ∀ entry ∈ code.filter (fun entry => decide (Flapjack.bvlNumStubs ≤ entry.1)),
        ¬inWorkerNamespace entry.1) :
    namespaceRel (sptFromAList code) (sptFromAList prog2) := by
  obtain ⟨compiled, worker, _, outside⟩ := premises
  have original : ∀ name ∈ code.map Prod.fst,
      Flapjack.bvlNumStubs ≤ name → ¬inWorkerNamespace name := by
    intro name member above
    obtain ⟨entry, present, eq⟩ := List.mem_map.mp member
    have selected : entry ∈ code.filter (fun entry => decide (Flapjack.bvlNumStubs ≤ entry.1)) :=
      List.mem_filter.mpr ⟨present, by simpa [eq] using above⟩
    simpa [eq] using outside entry selected
  have output : (compileEachSource next code).2 = prog2 := by rw [compiled]
  rw [← output]
  have generated (name : Nat) (k : Nat) (eq : name = next + k * Flapjack.bvlToBviNamespaces) :
      inWorkerNamespace name := by
    subst name
    unfold inWorkerNamespace at worker ⊢
    simpa [Nat.add_mod, Flapjack.bvlToBviNamespaces] using worker
  refine ⟨?_, ?_, ?_⟩
  · intro name ⟨member, above⟩
    have targetMem := (sptFromAList_mem_iff _ name).mp member
    by_cases inWorker : inWorkerNamespace name
    · simp only [show name % Flapjack.bvlToBviNamespaces = 2 from inWorker, ite_true]
      intro sourceMem
      exact original name ((sptFromAList_mem_iff _ name).mp sourceMem) above inWorker
    · simp only [show ¬name % Flapjack.bvlToBviNamespaces = 2 from inWorker, ite_false]
      apply (sptFromAList_mem_iff _ name).mpr
      rcases compileEachSource_mem code next name targetMem with old | ⟨_, _, k, eq⟩
      · exact old
      · exact (inWorker (generated name k eq)).elim
  · intro name ⟨member, above⟩
    exact original name ((sptFromAList_mem_iff _ name).mp member) above
  · intro name ⟨member, below⟩
    apply (sptFromAList_mem_iff _ name).mpr
    rcases compileEachSource_mem code next name ((sptFromAList_mem_iff _ name).mp member) with old | ⟨lo, _, _⟩
    · exact old
    · omega

/-- Disjoint target installations preserve the namespace relation under union. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "namespace_rel_union"]
theorem namespaceRel_union {α : Type} (x y t s : Spt α)
    (premises : namespaceRel x y ∧ namespaceRel t s ∧ (∀ n, sptMem n s → ¬sptMem n y)) :
    namespaceRel (sptUnion x t) (sptUnion y s) := by
  obtain ⟨left, right, _⟩ := premises
  obtain ⟨leftAbove, leftNoWorker, leftBelow⟩ := left
  obtain ⟨rightAbove, rightNoWorker, rightBelow⟩ := right
  refine ⟨?_, ?_, ?_⟩
  · intro n ⟨targetMem, bound⟩
    rw [sptMem_sptUnion] at targetMem
    by_cases worker : inWorkerNamespace n
    · simp only [show n % Flapjack.bvlToBviNamespaces = 2 from worker, ite_true, sptMem_sptUnion, not_or]
      exact ⟨fun h => leftNoWorker n ⟨h, bound⟩ worker,
        fun h => rightNoWorker n ⟨h, bound⟩ worker⟩
    · simp only [show ¬n % Flapjack.bvlToBviNamespaces = 2 from worker, ite_false, sptMem_sptUnion]
      rcases targetMem with mem | mem
      · left
        have found := leftAbove n ⟨mem, bound⟩
        simpa only [show ¬n % Flapjack.bvlToBviNamespaces = 2 from worker, ite_false] using found
      · right
        have found := rightAbove n ⟨mem, bound⟩
        simpa only [show ¬n % Flapjack.bvlToBviNamespaces = 2 from worker, ite_false] using found
  · intro n ⟨sourceMem, bound⟩
    rw [sptMem_sptUnion] at sourceMem
    rcases sourceMem with mem | mem
    · exact leftNoWorker n ⟨mem, bound⟩
    · exact rightNoWorker n ⟨mem, bound⟩
  · intro n ⟨targetMem, bound⟩
    rw [sptMem_sptUnion] at targetMem ⊢
    rcases targetMem with mem | mem
    · exact Or.inl (leftBelow n ⟨mem, bound⟩)
    · exact Or.inr (rightBelow n ⟨mem, bound⟩)

/-- Source side conditions for a function list and the next worker label. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "input_condition_def"]
def inputCondition {α : Type} (next : Nat) (program : List (Nat × α)) : Prop :=
  (∀ p ∈ program, freeNames next p.1) ∧
  (program.map fun p => p.1).Nodup ∧
  (∀ p ∈ program.filter (fun p => decide (Flapjack.bvlNumStubs ≤ p.1)), ¬inWorkerNamespace p.1) ∧
  Flapjack.bvlNumStubs ≤ next ∧ inWorkerNamespace next

/-- The source installation side condition supplies the code relation,
namespace relation, and distinct labels for a compiled function list. -/
theorem compileEachSource_install_relations (next : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (condition : inputCondition next code) :
    codeRel (sptFromAList code) (sptFromAList (compileEachSource next code).2) ∧
    namespaceRel (sptFromAList code) (sptFromAList (compileEachSource next code).2) ∧
    ((compileEachSource next code).2.map Prod.fst).Nodup := by
  obtain ⟨free, unique, outside, bounds, worker⟩ := condition
  have freeLabels : ∀ name ∈ code.map Prod.fst, freeNames next name := by
    intro name member
    obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
    subst name
    exact free entry present
  exact ⟨compileEachSource_codeRel next code unique freeLabels,
    compileEach_namespaceRel next code (compileEachSource next code).1 (compileEachSource next code).2
      ⟨(Prod.eta _).symm, worker, bounds, outside⟩,
    compileEachSource_labels_nodup code next unique freeLabels⟩

/-- Compiled installation entries are disjoint from existing target code
when the original entries are disjoint and existing workers lie below next. -/
theorem compileEachSource_install_disjoint (next : Nat) (code : List (Nat × Nat × Bvi.Exp)) (source target : Spt (Nat × Bvi.Exp))
    (condition : inputCondition next code) (namespaces : namespaceRel source target)
    (workerBound : ∀ n, sptMem n target ∧ inWorkerNamespace n → n < next)
    (sourceAbsent : ∀ n ∈ code.map Prod.fst, ¬sptMem n source) :
    ∀ n, sptMem n (sptFromAList (compileEachSource next code).2) → ¬sptMem n target := by
  obtain ⟨free, unique, outside, bounds, currentWorker⟩ := condition
  have outsideLabels : ∀ n ∈ code.map Prod.fst, Flapjack.bvlNumStubs ≤ n → ¬inWorkerNamespace n := by
    intro n member above
    obtain ⟨entry, present, equal⟩ := List.mem_map.mp member
    subst n
    apply outside entry
    exact List.mem_filter.mpr ⟨present, by simpa using above⟩
  have generated (name k : Nat) (eq : name = next + k * Flapjack.bvlToBviNamespaces) :
      inWorkerNamespace name := by
    subst name
    unfold inWorkerNamespace at currentWorker ⊢
    simpa [Nat.add_mod, Flapjack.bvlToBviNamespaces] using currentWorker
  intro n installed existing
  have names := (sptFromAList_mem_iff _ n).mp installed
  rcases compileEachSource_mem code next n names with old | ⟨lo, _, k, eq⟩
  · by_cases below : n < Flapjack.bvlNumStubs
    · exact sourceAbsent n old (namespaces.2.2 n ⟨existing, below⟩)
    · have above : Flapjack.bvlNumStubs ≤ n := by omega
      by_cases inWorker : inWorkerNamespace n
      · exact outsideLabels n old above inWorker
      · have present := namespaces.1 n ⟨existing, above⟩
        have sourcePresent : sptMem n source := by
          have notResidue : ¬n % Flapjack.bvlToBviNamespaces = 2 := inWorker
          simpa only [notResidue, ite_false] using present
        exact sourceAbsent n old sourcePresent
  · have inWorker := generated n k eq
    have oldBound := workerBound n ⟨existing, inWorker⟩
    omega

/-- Every worker-namespace label in the compiled installation lies below its
resulting next worker label. -/
theorem compileEachSource_install_worker_bound (next : Nat) (code : List (Nat × Nat × Bvi.Exp))
    (condition : inputCondition next code) :
    ∀ name, sptMem name (sptFromAList (compileEachSource next code).2) ∧ inWorkerNamespace name →
      name < (compileEachSource next code).1 := by
  obtain ⟨_, _, outside, bounds, _⟩ := condition
  obtain ⟨steps, advance⟩ := compileEachSource_next_mono next code
  have monotone : next ≤ (compileEachSource next code).1 := by rw [advance]; omega
  intro name ⟨member, inWorker⟩
  rcases compileEachSource_mem code next name ((sptFromAList_mem_iff _ name).mp member) with
    old | ⟨_, upper, _⟩
  · by_cases below : name < Flapjack.bvlNumStubs
    · omega
    · have above : Flapjack.bvlNumStubs ≤ name := by omega
      obtain ⟨entry, present, equal⟩ := List.mem_map.mp old
      subst name
      have filtered : entry ∈ code.filter (fun p => decide (Flapjack.bvlNumStubs ≤ p.1)) :=
        List.mem_filter.mpr ⟨present, by simpa using above⟩
      exact (outside entry filtered inWorker).elim
  · exact upper

/-- Apply the source-shaped pass to each future compiler-oracle program. -/
def transformOracle {C : Type} (oracle : BviSem.CompileOracle (Nat × C)) : BviSem.CompileOracle C :=
  fun index =>
    let ((next, config), program) := oracle index
    (config, (compileEachSource next program).2)

/-- Adapt the target compiler callback to the source's additional worker
label state. -/
def transformCompiler {C : Type} (compiler : BviSem.Compiler C) : BviSem.Compiler (Nat × C) :=
  fun (next, config) program =>
    let (next', compiled) := compileEachSource next program
    (compiler config compiled).map fun (bytes, data, config') => (bytes, data, (next', config'))

namespace StateRelCarrier
/-- The BVI reference-map carrier roundtrips through its finite-support view. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : BviSem.BviStateBroad C F, (BviSem.BviState.ofBroad s).toBroad = s) ∧
      (∀ s : BviSem.BviState C F, BviSem.BviState.ofBroad s.toBroad = s) :=
  BviSem.holFmapAsFiniteSupportWitness
end StateRelCarrier

/-- State relation used by the tail-recursion simulation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "state_rel_def"
  (fmap_as_finite_support := [refs])]
def stateRel {C F : Type} (source : BviSem.BviState (Nat × C) F) (target : BviSem.BviState C F) : Prop :=
  target.refs = source.refs ∧
  target.clock = source.clock ∧
  target.global = source.global ∧
  target.ffi = source.ffi ∧
  target.compileOracle = transformOracle source.compileOracle ∧
  source.compile = transformCompiler target.compile ∧
  codeRel source.code target.code ∧
  namespaceRel source.code target.code ∧
  (∀ n, inputCondition (source.compileOracle n).1.1 (source.compileOracle n).2) ∧
  (∀ n, sptMem n target.code ∧ inWorkerNamespace n → n < (source.compileOracle 0).1.1)

/-- Related states agree on the data fields used by primitive evaluation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "state_rel_const"
  (fmap_as_finite_support := [refs])]
theorem stateRel_const {C F : Type} (source : BviSem.BviState (Nat × C) F)
    (target : BviSem.BviState C F) (h : stateRel source target) :
    target.refs = source.refs ∧ target.clock = source.clock ∧
      target.global = source.global ∧ target.ffi = source.ffi := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Resetting both clocks to the same value preserves the state relation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "state_rel_with_clock"
  (fmap_as_finite_support := [refs])]
theorem stateRel_withClock {C F : Type} (source : BviSem.BviState (Nat × C) F)
    (target : BviSem.BviState C F) (clock : Nat) (h : stateRel source target) :
    stateRel { source with clock := clock } { target with clock := clock } := by
  rcases h with ⟨refs, _, global, ffi, oracle, compiler, code, ns, input, bound⟩
  exact ⟨refs, rfl, global, ffi, oracle, compiler, code, ns, input, bound⟩

/-- The state relation includes the code relation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "state_rel_code_rel"
  (fmap_as_finite_support := [refs])]
theorem stateRel_codeRel {C F : Type} (source : BviSem.BviState (Nat × C) F)
    (target : BviSem.BviState C F) (h : stateRel source target) : codeRel source.code target.code :=
  h.2.2.2.2.2.2.1

/-- Installing disjoint source and compiled code and advancing both oracles
preserves the state relation when the next worker label agrees. -/
theorem stateRel_install_code_and_oracle {C F : Type} (source : BviSem.BviState (Nat × C) F) (target : BviSem.BviState C F)
    (related : stateRel source target)
    (sourceAbsent : ∀ n ∈ ((source.compileOracle 0).2.map Prod.fst), ¬sptMem n source.code)
    (nextEq : (source.compileOracle 1).1.1 =
      (compileEachSource (source.compileOracle 0).1.1 (source.compileOracle 0).2).1) :
    stateRel
      { source with code := sptUnion source.code (sptFromAList (source.compileOracle 0).2), compileOracle := fun n => source.compileOracle (n + 1) }
      { target with code := sptUnion target.code (sptFromAList
          (compileEachSource (source.compileOracle 0).1.1 (source.compileOracle 0).2).2), compileOracle := fun n => target.compileOracle (n + 1) } := by
  rcases related with ⟨refs, clock, global, ffi, oracle, compiler, codeRelOld, namespaceOld, conditions, workerBound⟩
  let next := (source.compileOracle 0).1.1
  let code := (source.compileOracle 0).2
  have condition : inputCondition next code := conditions 0
  obtain ⟨codeRelNew, namespaceNew, _⟩ := compileEachSource_install_relations next code condition
  have disjoint := compileEachSource_install_disjoint next code source.code target.code condition namespaceOld workerBound sourceAbsent
  have bounds := compileEachSource_install_worker_bound next code condition
  obtain ⟨steps, advance⟩ := compileEachSource_next_mono next code
  have nextMono : next ≤ (compileEachSource next code).1 := by rw [advance]; omega
  refine ⟨refs, clock, global, ffi, ?_, compiler, ?_, ?_, ?_, ?_⟩
  · funext n
    change target.compileOracle (n + 1) = transformOracle (fun n => source.compileOracle (n + 1)) n
    rw [oracle]
    rfl
  · exact codeRel_union _ _ _ _ ⟨codeRelOld, codeRelNew, disjoint⟩
  · exact namespaceRel_union _ _ _ _ ⟨namespaceOld, namespaceNew, disjoint⟩
  · intro n
    exact conditions (n + 1)
  · intro n ⟨mem, worker⟩
    change n < (source.compileOracle 1).1.1
    rw [nextEq]
    change n < (compileEachSource next code).1
    change sptMem n (sptUnion target.code (sptFromAList (compileEachSource next code).2)) at mem
    rw [sptMem_sptUnion] at mem
    rcases mem with old | new
    · have oldBound := workerBound n ⟨old, worker⟩
      omega
    · exact bounds n ⟨new, worker⟩

end Flapjack.Compiler.Backend.BviTailrec
