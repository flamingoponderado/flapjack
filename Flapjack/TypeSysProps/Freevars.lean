module

public import Flapjack.TypeSystemHOL.Environments
public import Flapjack.TypeSystemHOL.TypeNames
public import Flapjack.FiniteMap.AlistExact
public import Flapjack.Misc.ListLookup

@[expose] public section

/-! Free-variable bounds for declarative types. -/
namespace Flapjack.TypeSysProps
open Flapjack.TypeSystemHOL Flapjack.Basis.Pure.MlString

mutual
/-- Increasing the de Bruijn bound preserves a free-variable check. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_add"]
theorem checkFreevarsAdd (tvs : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars tvs names t = true → ∀ tvs', tvs ≤ tvs' → checkFreevars tvs' names t = true := by
  intro checked tvs' bound
  cases t with
  | var name => simpa [checkFreevars] using checked
  | varDb index =>
    simp only [checkFreevars, decide_eq_true_eq] at checked ⊢
    omega
  | app args id =>
    simp only [checkFreevars] at checked ⊢
    exact checkFreevarsListAdd tvs names args checked tvs' bound
termination_by sizeOf t

/-- List traversal for the source free-variable induction, which HOL proves
within the same theorem rather than as a separate declaration. -/
private theorem checkFreevarsListAdd (tvs : Nat) (names : List MlString) (ts : List SemanticT) :
    checkFreevarsList tvs names ts = true → ∀ tvs', tvs ≤ tvs' →
      checkFreevarsList tvs' names ts = true := by
  intro checked tvs' bound
  cases ts with
  | nil => simp [checkFreevarsList]
  | cons t rest =>
    simp only [checkFreevarsList, Bool.and_eq_true] at checked ⊢
    exact ⟨checkFreevarsAdd tvs names t checked.1 tvs' bound,
      checkFreevarsListAdd tvs names rest checked.2 tvs' bound⟩
termination_by sizeOf ts
end

mutual
/-- Original `check_freevars_subst`: substituting well-formed type arguments
preserves the free-variable bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_subst"]
theorem checkFreevarsSubst (tvs : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars tvs names t = true →
      ∀ (tvs' : Nat) (targs : List SemanticT) (tvs1 : Nat),
        tvs = targs.length + tvs' ∧
          targs.all (checkFreevars (tvs1 + tvs') names) = true →
        checkFreevars (tvs1 + tvs') names (deBruijnSubst 0 targs t) = true := by
  intro checked tvs' targs tvs1 ⟨lengths, all⟩
  cases t with
  | var tv => simpa [checkFreevars, deBruijnSubst] using checked
  | varDb n =>
    simp only [checkFreevars, decide_eq_true_eq] at checked
    by_cases small : n < targs.length
    · have inside : 0 ≤ n ∧ n < targs.length + 0 := by omega
      simp only [deBruijnSubst, dite_eq_left inside]
      exact List.all_eq_true.mp all _ (List.getElem_mem small)
    · have outside : ¬ (0 ≤ n ∧ n < targs.length + 0) := by omega
      simp only [deBruijnSubst, dite_eq_right outside, ite_eq_left (Nat.zero_le n)]
      simp only [checkFreevars, decide_eq_true_eq]
      omega
  | app ts id =>
    simp only [checkFreevars] at checked
    simp only [deBruijnSubst, checkFreevars]
    exact checkFreevarsSubstListHOL tvs names ts checked tvs' targs tvs1 ⟨lengths, all⟩
termination_by sizeOf t

/-- List traversal for the free-variable substitution induction, with no
separate source declaration. -/
private theorem checkFreevarsSubstListHOL (tvs : Nat) (names : List MlString)
    (ts : List SemanticT) (checked : checkFreevarsList tvs names ts = true) :
    ∀ (tvs' : Nat) (targs : List SemanticT) (tvs1 : Nat),
      tvs = targs.length + tvs' ∧
        targs.all (checkFreevars (tvs1 + tvs') names) = true →
      checkFreevarsList (tvs1 + tvs') names (deBruijnSubstList 0 targs ts) = true := by
  intro tvs' targs tvs1 ⟨lengths, all⟩
  cases ts with
  | nil => simp [checkFreevarsList, deBruijnSubstList]
  | cons t rest =>
    simp only [checkFreevarsList, deBruijnSubstList, Bool.and_eq_true] at checked ⊢
    exact ⟨checkFreevarsSubst tvs names t checked.1 tvs' targs tvs1 ⟨lengths, all⟩,
      checkFreevarsSubstListHOL tvs names rest checked.2 tvs' targs tvs1 ⟨lengths, all⟩⟩
termination_by sizeOf ts
end

/-- The specialized type-substitution map agrees with the reviewed generic
HOL association-list map. This Flapjack representation lemma is shared by
the substitution and type-name proofs. -/
theorem alistToFmapEqTypeSubstMap (entries : List (MlString × SemanticT)) :
    Flapjack.HolFiniteMapExact.alistToFmap entries = typeSubstMap entries := by
  unfold Flapjack.HolFiniteMapExact.alistToFmap typeSubstMap
  have same : (fun (a b : MlString) => Classical.propDecidable (a = b)) =
      inferInstanceAs (DecidableEq MlString) := Subsingleton.elim _ _
  rw [same]


mutual
/-- A well-formed substitution preserves the declared free-variable bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_subst_single"
  (fmap_as_finite_support_result_observations := [Flapjack.HolFiniteMapExact.alistToFmap])]
theorem checkFreevarsSubstSingle (dbmax : Nat) (tvs : List MlString) (t : SemanticT)
    (tvs' : List MlString) (ts : List SemanticT) :
    tvs.length = ts.length ∧ checkFreevars dbmax tvs t = true ∧
      ts.all (checkFreevars dbmax tvs') = true →
    checkFreevars dbmax tvs' (typeSubst (Flapjack.HolFiniteMapExact.alistToFmap (tvs.zip ts)) t) = true := by
  rintro ⟨lengths, check, valuesCheck⟩
  cases t with
  | var name =>
    have member : name ∈ tvs := by simpa [checkFreevars] using check
    obtain ⟨value, found⟩ := Flapjack.Misc.lookupZipExists tvs ts lengths name member
    obtain ⟨before, after, zipped, _⟩ := List.lookup_eq_some_iff.mp found
    have pairMember : (name, value) ∈ tvs.zip ts := by rw [zipped]; simp
    have valueMember : value ∈ ts := (List.of_mem_zip pairMember).2
    have result := (List.all_eq_true.mp valuesCheck) value valueMember
    simpa [typeSubst, alistToFmapEqTypeSubstMap, lookupTypeSubstMap, found] using result
  | varDb index => simpa [typeSubst, checkFreevars] using check
  | app args id =>
    simp only [typeSubst, checkFreevars] at check ⊢
    exact substFreevarsList dbmax tvs args tvs' ts ⟨lengths, check, valuesCheck⟩
termination_by sizeOf t

/-- List traversal for the HOL substitution induction, with no separate
source declaration. -/
private theorem substFreevarsList (dbmax : Nat) (tvs : List MlString) (xs : List SemanticT)
    (tvs' : List MlString) (ts : List SemanticT) :
    tvs.length = ts.length ∧ checkFreevarsList dbmax tvs xs = true ∧
      ts.all (checkFreevars dbmax tvs') = true →
    checkFreevarsList dbmax tvs' (typeSubstList (Flapjack.HolFiniteMapExact.alistToFmap (tvs.zip ts)) xs) = true := by
  rintro ⟨lengths, checked, valuesCheck⟩
  cases xs with
  | nil => simp [typeSubstList, checkFreevarsList]
  | cons x xs =>
    simp only [typeSubstList, checkFreevarsList, Bool.and_eq_true] at checked ⊢
    exact ⟨checkFreevarsSubstSingle dbmax tvs x tvs' ts ⟨lengths, checked.1, valuesCheck⟩,
      substFreevarsList dbmax tvs xs tvs' ts ⟨lengths, checked.2, valuesCheck⟩⟩
termination_by sizeOf xs
end


mutual
/-- Shared induction for the two HOL de Bruijn substitution bounds. The
arithmetic premise is proved at each call; it is not an assumption of either
ported theorem. -/
private theorem substBound (source target : Nat) (names : List MlString) (t : SemanticT)
    (ts : List SemanticT) (bound : source ≤ target + ts.length)
    (checked : checkFreevars source names t = true)
    (args : ts.all (checkFreevars target names) = true) :
    checkFreevars target names (deBruijnSubst 0 ts t) = true := by
  cases t with
  | var name => simpa [deBruijnSubst, checkFreevars] using checked
  | varDb index =>
    have indexBound : index < source := by simpa [checkFreevars] using checked
    by_cases inside : index < ts.length
    · have replacement := (List.all_eq_true.mp args) ts[index] (List.getElem_mem inside)
      simpa [deBruijnSubst, inside] using replacement
    · simp only [deBruijnSubst, Nat.zero_le, true_and, Nat.add_zero, inside, ↓reduceDIte, ↓reduceIte,
        checkFreevars, decide_eq_true_eq]
      omega
  | app children id =>
    simp only [checkFreevars] at checked ⊢
    simp only [deBruijnSubst, checkFreevars]
    exact substListBound source target names children ts bound checked args
termination_by sizeOf t

/-- List traversal for the shared substitution induction; HOL performs this
recursion within its proofs. -/
private theorem substListBound (source target : Nat) (names : List MlString) (xs ts : List SemanticT)
    (bound : source ≤ target + ts.length) (checked : checkFreevarsList source names xs = true)
    (args : ts.all (checkFreevars target names) = true) :
    checkFreevarsList target names (deBruijnSubstList 0 ts xs) = true := by
  cases xs with
  | nil => simp [deBruijnSubstList, checkFreevarsList]
  | cons x xs =>
    simp only [checkFreevarsList, Bool.and_eq_true] at checked
    simp only [deBruijnSubstList, checkFreevarsList, Bool.and_eq_true]
    exact ⟨substBound source target names x ts bound checked.1 args,
      substListBound source target names xs ts bound checked.2 args⟩
termination_by sizeOf xs
end

/-- Substitution preserves a free-variable bound when both the source type and
replacement types satisfy it. The unused polymorphic binder is retained from HOL. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_subst_check_freevars"]
theorem deBruijnSubstCheckFreevars {α : Type} (tvs : Nat) (names : List MlString) (t : SemanticT)
    (ts : List SemanticT) (_unused : α) :
    checkFreevars tvs names t = true ∧ ts.all (checkFreevars tvs names) = true →
      checkFreevars tvs names (deBruijnSubst 0 ts t) = true := by
  rintro ⟨checked, args⟩
  exact substBound tvs tvs names t ts (by omega) checked args

/-- Substituting a complete de Bruijn context preserves the replacements'
free-variable bound. Both unused polymorphic HOL binders are retained. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_subst_check_freevars2"]
theorem deBruijnSubstCheckFreevars2 {α β : Type} (tvs : Nat) (names : List MlString) (t : SemanticT)
    (ts : List SemanticT) (_unused : α) (_unused2 : β) :
    checkFreevars ts.length names t = true ∧ ts.all (checkFreevars tvs names) = true →
      checkFreevars tvs names (deBruijnSubst 0 ts t) = true := by
  rintro ⟨checked, args⟩
  exact substBound ts.length tvs names t ts (by omega) checked args

mutual
/-- Increasing de Bruijn indices preserves a correspondingly increased
free-variable bound. This is the source-local HOL lemma. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_deBruijn_inc"]
theorem checkFreevarsDeBruijnInc (tvs : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars tvs names t = true → ∀ amount skip,
      checkFreevars (amount + tvs) names (deBruijnInc skip amount t) = true := by
  intro checked amount skip
  cases t with
  | var name => simpa [deBruijnInc, checkFreevars] using checked
  | varDb index =>
    simp only [checkFreevars, decide_eq_true_eq] at checked
    simp only [deBruijnInc, checkFreevars, decide_eq_true_eq]
    split <;> omega
  | app ts id =>
    simp only [checkFreevars] at checked
    simp only [deBruijnInc, checkFreevars]
    exact checkFreevarsListDeBruijnInc tvs names ts checked amount skip
termination_by sizeOf t

/-- List recursion for the source-local increment lemma, not a separate HOL
declaration. -/
private theorem checkFreevarsListDeBruijnInc (tvs : Nat) (names : List MlString) (ts : List SemanticT) :
    checkFreevarsList tvs names ts = true → ∀ amount skip,
      checkFreevarsList (amount + tvs) names (deBruijnIncList skip amount ts) = true := by
  intro checked amount skip
  cases ts with
  | nil => simp [deBruijnIncList, checkFreevarsList]
  | cons t rest =>
    simp only [checkFreevarsList, Bool.and_eq_true] at checked
    simp only [deBruijnIncList, checkFreevarsList, Bool.and_eq_true]
    exact ⟨checkFreevarsDeBruijnInc tvs names t checked.1 amount skip,
      checkFreevarsListDeBruijnInc tvs names rest checked.2 amount skip⟩
termination_by sizeOf ts
end

mutual
/-- Original `check_freevars_lem`: a type argument list whose elements satisfy
    the bound `tvs` may be substituted at depth `n1` into a type checked at
    `n1 + LENGTH targs`, giving the bound `n1 + tvs`.  This is the source-local
    HOL lemma. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_lem"]
theorem checkFreevarsLem (l : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars l names t = true →
      ∀ (targs : List SemanticT) (n1 : Nat) (tvs : Nat),
        l = n1 + targs.length ∧
          targs.all (checkFreevars tvs names) = true →
        checkFreevars (n1 + tvs) names
          (deBruijnSubst n1 (targs.map (deBruijnInc 0 n1)) t) = true := by
  intro checked targs n1 tvs ⟨lengths, all⟩
  cases t with
  | var tv => simpa [checkFreevars, deBruijnSubst] using checked
  | varDb n =>
    simp only [checkFreevars, decide_eq_true_eq] at checked
    by_cases inside : n1 ≤ n
    · have within : n - n1 < targs.length := by omega
      have branch : n1 ≤ n ∧ n < (targs.map (deBruijnInc 0 n1)).length + n1 := by
        rw [List.length_map]
        omega
      have targChecked : checkFreevars tvs names targs[n - n1] = true :=
        (List.all_eq_true.mp all) _ (List.getElem_mem within)
      simp only [deBruijnSubst, dite_eq_left branch, List.getElem_map]
      exact checkFreevarsDeBruijnInc tvs names targs[n - n1] targChecked n1 0
    · have outside : ¬ (n1 ≤ n ∧ n < (targs.map (deBruijnInc 0 n1)).length + n1) := by
        rw [List.length_map]
        omega
      simp only [deBruijnSubst, dite_eq_right outside, ite_eq_right inside, checkFreevars,
        decide_eq_true_eq]
      omega
  | app ts id =>
    simp only [checkFreevars] at checked
    simp only [deBruijnSubst, checkFreevars]
    exact checkFreevarsLemList l names ts checked targs n1 tvs ⟨lengths, all⟩
termination_by sizeOf t

/-- List recursion for the source-local substitution lemma, not a separate HOL
    declaration. -/
private theorem checkFreevarsLemList (l : Nat) (names : List MlString)
    (ts : List SemanticT) (checked : checkFreevarsList l names ts = true) :
    ∀ (targs : List SemanticT) (n1 : Nat) (tvs : Nat),
      l = n1 + targs.length ∧
        targs.all (checkFreevars tvs names) = true →
      checkFreevarsList (n1 + tvs) names
        (deBruijnSubstList n1 (targs.map (deBruijnInc 0 n1)) ts) = true := by
  intro targs n1 tvs ⟨lengths, all⟩
  cases ts with
  | nil => simp [checkFreevarsList, deBruijnSubstList]
  | cons t rest =>
    simp only [checkFreevarsList, deBruijnSubstList, Bool.and_eq_true] at checked ⊢
    exact ⟨checkFreevarsLem l names t checked.1 targs n1 tvs ⟨lengths, all⟩,
      checkFreevarsLemList l names rest checked.2 targs n1 tvs ⟨lengths, all⟩⟩
termination_by sizeOf ts
end

/-- List recursion for the zero-increment theorem, not a separate HOL
  declaration. -/
private theorem deBruijnIncList_eq_map (skip amount : Nat) (ts : List SemanticT) :
    deBruijnIncList skip amount ts = ts.map (deBruijnInc skip amount) := by
  induction ts with
  | nil => simp [deBruijnIncList]
  | cons t ts ih => simp only [deBruijnIncList, List.map_cons, ih]

/-- A zero increment leaves every type unchanged, pointwise and over lists. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_inc0"]
theorem deBruijnInc_zero :
    (∀ (t : SemanticT) (sk : Nat), deBruijnInc sk 0 t = t) ∧
      ∀ (ts : List SemanticT) (sk : Nat), ts.map (deBruijnInc sk 0) = ts := by
  have pointwise : ∀ (t : SemanticT) (sk : Nat), deBruijnInc sk 0 t = t := by
    refine deBruijnInc.induct (fun t => ∀ sk, deBruijnInc sk 0 t = t)
      (fun ts => ∀ sk, ts.map (deBruijnInc sk 0) = ts) ?_ ?_ ?_ ?_ ?_
    · intro tv sk
      simp [deBruijnInc]
    · intro n sk
      simp only [deBruijnInc]
      simp
    · intro ts id ih sk
      simp only [deBruijnInc, deBruijnIncList_eq_map, ih sk]
    · intro sk
      simp
    · intro t ts ih1 ih2 sk
      simp only [List.map_cons, ih1 sk, ih2 sk]
  refine ⟨pointwise, ?_⟩
  intro ts sk
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, pointwise t sk, ih]

/-- Two successive increments compose into a single increment by the sum. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_inc_deBruijn_inc"]
theorem deBruijnInc_deBruijnInc (sk i2 : Nat) :
    ∀ (t : SemanticT) (i1 : Nat),
      deBruijnInc sk i1 (deBruijnInc sk i2 t) = deBruijnInc sk (i1 + i2) t := by
  have pointwise : ∀ (t : SemanticT) (i1 : Nat),
      deBruijnInc sk i1 (deBruijnInc sk i2 t) = deBruijnInc sk (i1 + i2) t := by
    refine deBruijnInc.induct
      (fun t => ∀ i1, deBruijnInc sk i1 (deBruijnInc sk i2 t) = deBruijnInc sk (i1 + i2) t)
      (fun ts => ∀ i1, deBruijnIncList sk i1 (deBruijnIncList sk i2 ts) =
        deBruijnIncList sk (i1 + i2) ts) ?_ ?_ ?_ ?_ ?_
    · intro tv i1
      simp [deBruijnInc]
    · intro n i1
      simp only [deBruijnInc]
      by_cases inside : n < sk
      · simp [inside]
      · have outside : ¬ n + i2 < sk := by omega
        simp [inside, outside]
        omega
    · intro ts id ih i1
      simp only [deBruijnInc, ih i1]
    · intro i1
      simp [deBruijnIncList]
    · intro t ts ih1 ih2 i1
      simp only [deBruijnIncList, ih1 i1, ih2 i1]
  intro t i1
  exact pointwise t i1

/-- A type whose free variables are in range is left alone by any increment. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nil_deBruijn_inc"]
theorem nil_deBruijnInc (skip tvs : Nat) :
    ∀ (t : SemanticT),
      (checkFreevars skip [] t = true ∨ checkFreevars skip [] (deBruijnInc skip tvs t) = true) →
        deBruijnInc skip tvs t = t := by
  refine deBruijnInc.induct
    (fun t =>
      (checkFreevars skip [] t = true ∨
          checkFreevars skip [] (deBruijnInc skip tvs t) = true) →
        deBruijnInc skip tvs t = t)
    (fun ts => (checkFreevarsList skip [] ts = true ∨
        checkFreevarsList skip [] (deBruijnIncList skip tvs ts) = true) →
      deBruijnIncList skip tvs ts = ts) ?_ ?_ ?_ ?_ ?_
  · intro tv h
    simp [deBruijnInc]
  · intro n h
    simp only [deBruijnInc, checkFreevars] at h ⊢
    by_cases inside : n < skip
    · simp [inside]
    · simp [inside] at h ⊢
      omega
  · intro ts id ih h
    simp only [deBruijnInc, checkFreevars] at h ⊢
    rw [ih h]
  · intro h
    simp [deBruijnIncList]
  · intro t ts ih1 ih2 h
    simp only [deBruijnIncList, checkFreevarsList, Bool.and_eq_true] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih1 (Or.inl h1), ih2 (Or.inl h2)]
    · rw [ih1 (Or.inr h1), ih2 (Or.inr h2)]

/-- A type whose free variables are in range is left alone by any substitution. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "nil_deBruijn_subst"]
theorem nil_deBruijnSubst (skip : Nat) (tvs : List SemanticT) :
    ∀ (t : SemanticT), checkFreevars skip [] t = true → deBruijnSubst skip tvs t = t := by
  refine deBruijnSubst.induct skip tvs
    (fun t => checkFreevars skip [] t = true → deBruijnSubst skip tvs t = t)
    (fun ts => checkFreevarsList skip [] ts = true → deBruijnSubstList skip tvs ts = ts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro tv h
    simp [deBruijnSubst]
  · intro n range h
    have lt : n < skip := by simpa [checkFreevars] using h
    omega
  · intro n range lower h
    have lt : n < skip := by simpa [checkFreevars] using h
    omega
  · intro n range lower h
    simp [deBruijnSubst, lower]
  · intro ts id ih h
    simp only [deBruijnSubst, checkFreevars] at h ⊢
    rw [ih h]
  · intro h
    simp [deBruijnSubstList]
  · intro t ts ih1 ih2 h
    simp only [deBruijnSubstList, checkFreevarsList, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [ih1 h1, ih2 h2]

/-- A list of types under a well-formed substitution preserves the declared
free-variable bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_subst_list"]
theorem checkFreevarsSubstList (dbmax : Nat) (tvs tvs' : List MlString) (ts ts' : List SemanticT) :
    tvs.length = ts.length ∧ ts'.all (checkFreevars dbmax tvs) = true ∧
      ts.all (checkFreevars dbmax tvs') = true →
      (ts'.map (typeSubst (Flapjack.HolFiniteMapExact.alistToFmap (tvs.zip ts)))).all
        (checkFreevars dbmax tvs') = true := by
  intro h
  induction ts' with
  | nil => simp
  | cons t rest ih =>
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true] at h ⊢
    obtain ⟨hlen, rest1, hvals⟩ := h
    obtain ⟨hhead, hrest⟩ := rest1
    exact ⟨checkFreevarsSubstSingle dbmax tvs t tvs' ts ⟨hlen, hhead, hvals⟩,
      ih ⟨hlen, hrest, hvals⟩⟩

/-- A well-formed de Bruijn substitution preserves the declared free-variable
bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_subst_freevars"]
theorem deBruijn_subst_freevars (skip : Nat) (targs : List SemanticT) (t : SemanticT)
    (tvs : Nat) :
    skip = 0 ∧ targs.all (checkFreevars tvs []) = true ∧
      checkFreevars targs.length [] t = true →
      checkFreevars tvs [] (deBruijnSubst skip targs t) = true := by
  rintro ⟨rfl, hall, hbound⟩
  have substList_eq_map : ∀ ts : List SemanticT,
      deBruijnSubstList 0 targs ts = ts.map (deBruijnSubst 0 targs) := by
    intro ts
    induction ts with
    | nil => simp [deBruijnSubstList]
    | cons u us ih => simp only [deBruijnSubstList, List.map_cons, ih]
  have listEqAll : ∀ (dbmax : Nat) (ts : List SemanticT),
      checkFreevarsList dbmax [] ts = ts.all (checkFreevars dbmax []) := by
    intro dbmax ts
    induction ts with
    | nil => simp [checkFreevarsList]
    | cons u us ih => simp only [checkFreevarsList, List.all_cons, ih]
  have pointwise : ∀ (u : SemanticT), checkFreevars targs.length [] u = true →
      checkFreevars tvs [] (deBruijnSubst 0 targs u) = true := by
    refine deBruijnSubst.induct 0 targs
      (fun u => checkFreevars targs.length [] u = true →
        checkFreevars tvs [] (deBruijnSubst 0 targs u) = true)
      (fun us => checkFreevarsList targs.length [] us = true →
        (us.map (deBruijnSubst 0 targs)).all (checkFreevars tvs []) = true) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro tv checked
      exact absurd checked (by simp [checkFreevars])
    · intro m range checked
      have bound : m < targs.length := by simpa [checkFreevars] using checked
      have inside : 0 ≤ m ∧ m < targs.length + 0 := by omega
      simp only [deBruijnSubst, dite_eq_left inside]
      exact (List.all_eq_true.mp hall) targs[m] (List.getElem_mem bound)
    · intro m range lower checked
      have bound : m < targs.length := by simpa [checkFreevars] using checked
      exfalso
      omega
    · intro m range lower checked
      exfalso
      omega
    · intro us id ih checked
      have inner : checkFreevarsList targs.length [] us = true := by
        simpa [checkFreevars] using checked
      simp only [deBruijnSubst, checkFreevars]
      rw [substList_eq_map, listEqAll]
      exact ih inner
    · intro checked
      simp
    · intro u us ih1 ih2 checked
      rw [listEqAll] at checked
      simp only [List.all_cons, Bool.and_eq_true] at checked
      have tailChecked : checkFreevarsList targs.length [] us = true := by
        rw [listEqAll]
        exact checked.2
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
      exact ⟨ih1 checked.1, ih2 tailChecked⟩
  exact pointwise t hbound

/-- Substituting the identity increment cancels out: the substituted increment
by the replacement length equals the increment by the offset. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "subst_inc_cancel"]
theorem subst_inc_cancel :
    (∀ (t : SemanticT) (ts : List SemanticT) (inc : Nat),
        deBruijnSubst 0 ts (deBruijnInc 0 (inc + ts.length) t) = deBruijnInc 0 inc t) ∧
      ∀ (ts' ts : List SemanticT) (inc : Nat),
        (ts'.map (deBruijnInc 0 (inc + ts.length))).map (deBruijnSubst 0 ts) =
          ts'.map (deBruijnInc 0 inc) := by
  have substListMap : ∀ (ts ts' : List SemanticT),
      deBruijnSubstList 0 ts ts' = ts'.map (deBruijnSubst 0 ts) := by
    intro ts ts'
    induction ts' with
    | nil => simp [deBruijnSubstList]
    | cons u us ih => simp only [deBruijnSubstList, List.map_cons, ih]
  have incListMap : ∀ (ts' : List SemanticT) (amount : Nat),
      deBruijnIncList 0 amount ts' = ts'.map (deBruijnInc 0 amount) := by
    intro ts' amount
    induction ts' with
    | nil => simp [deBruijnIncList]
    | cons u us ih => simp only [deBruijnIncList, List.map_cons, ih]
  have pointwise : ∀ (t : SemanticT) (ts : List SemanticT) (inc : Nat),
      deBruijnSubst 0 ts (deBruijnInc 0 (inc + ts.length) t) = deBruijnInc 0 inc t := by
    refine deBruijnInc.induct
      (fun u => ∀ (ts : List SemanticT) (inc : Nat),
        deBruijnSubst 0 ts (deBruijnInc 0 (inc + ts.length) u) = deBruijnInc 0 inc u)
      (fun us => ∀ (ts : List SemanticT) (inc : Nat),
        (us.map (deBruijnInc 0 (inc + ts.length))).map (deBruijnSubst 0 ts) =
          us.map (deBruijnInc 0 inc)) ?_ ?_ ?_ ?_ ?_
    · intro tv ts inc
      simp [deBruijnInc, deBruijnSubst]
    · intro n ts inc
      have notRange : ¬ (0 ≤ n + (inc + ts.length) ∧ n + (inc + ts.length) < ts.length + 0) := by
        omega
      have nonneg : 0 ≤ n + (inc + ts.length) := by omega
      simp only [deBruijnInc, deBruijnSubst, Nat.not_lt_zero, ↓reduceIte, dite_eq_right notRange,
        ite_eq_left nonneg]
      congr 1
      omega
    · intro us id ih ts inc
      simp only [deBruijnInc, deBruijnSubst, substListMap, incListMap]
      rw [ih ts inc]
    · intro ts inc
      simp
    · intro u us ih1 ih2 ts inc
      simp only [List.map_cons, ih1 ts inc, ih2 ts inc]
  refine ⟨pointwise, ?_⟩
  intro ts' ts inc
  induction ts' with
  | nil => simp
  | cons u us ih => simp only [List.map_cons, pointwise u ts inc, ih]

/-- Incrementing and then substituting preserves the stated free-variable
bound. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "check_freevars_subst_inc"]
theorem checkFreevarsSubstInc (tvs : Nat) (names : List MlString) (t : SemanticT) :
    checkFreevars tvs names t = true → ∀ rest (args : List SemanticT) amount,
      tvs = args.length + rest ∧ args.all (checkFreevars (amount + rest) names) = true →
      checkFreevars (amount + rest) names (deBruijnSubst 0 args (deBruijnInc args.length amount t)) = true := by
  intro checked rest args amount ⟨size, all⟩
  have increased := checkFreevarsDeBruijnInc tvs names t checked amount args.length
  apply substBound (amount + tvs) (amount + rest) names _ args
  · omega
  · exact increased
  · exact all

/-- Substituting the identity context (the de Bruijn variables below the bound)
leaves any in-range type unchanged, pointwise and over lists. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "deBruijn_subst_id"]
theorem deBruijnSubst_id :
    (∀ (t : SemanticT) (n : Nat),
        checkFreevars n [] t = true →
          deBruijnSubst 0 ((List.range n).map SemanticT.varDb) t = t) ∧
      ∀ (ts : List SemanticT) (n : Nat),
        ts.all (checkFreevars n []) = true →
          ts.map (deBruijnSubst 0 ((List.range n).map SemanticT.varDb)) = ts := by
  have substList_eq_map : ∀ (replacement ts : List SemanticT),
      deBruijnSubstList 0 replacement ts = ts.map (deBruijnSubst 0 replacement) := by
    intro replacement ts
    induction ts with
    | nil => simp [deBruijnSubstList]
    | cons t ts ih => simp only [deBruijnSubstList, List.map_cons, ih]
  have general : ∀ (replacement : List SemanticT),
      (∀ (i : Nat) (h : i < replacement.length), replacement[i]'h = SemanticT.varDb i) →
      ∀ (t : SemanticT), checkFreevars replacement.length [] t = true →
        deBruijnSubst 0 replacement t = t := by
    intro replacement point
    refine deBruijnSubst.induct 0 replacement
      (fun t => checkFreevars replacement.length [] t = true → deBruijnSubst 0 replacement t = t)
      (fun ts => checkFreevarsList replacement.length [] ts = true →
        ts.map (deBruijnSubst 0 replacement) = ts) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro tv checked
      simp [deBruijnSubst]
    · intro m range checked
      have inside : 0 ≤ m ∧ m < replacement.length + 0 := by omega
      simp only [deBruijnSubst, dite_eq_left inside]
      exact point m (by omega)
    · intro m range lower checked
      have lt : m < replacement.length := by simpa [checkFreevars] using checked
      exfalso
      omega
    · intro m range lower checked
      exfalso
      omega
    · intro ts id ih checked
      have inner : checkFreevarsList replacement.length [] ts = true := by
        simpa [checkFreevars] using checked
      simp only [deBruijnSubst]
      rw [substList_eq_map, ih inner]
    · intro checked
      simp
    · intro t ts ih1 ih2 checked
      simp only [checkFreevarsList, Bool.and_eq_true] at checked
      simp only [List.map_cons, ih1 checked.1, ih2 checked.2]
  constructor
  · intro t n checked
    have len : ((List.range n).map SemanticT.varDb).length = n := by simp
    exact general ((List.range n).map SemanticT.varDb) (by
      intro i bound
      rw [List.getElem_map, List.getElem_range]) t (by simpa [len] using checked)
  · intro ts n checked
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at checked
      have len : ((List.range n).map SemanticT.varDb).length = n := by simp
      have head := general ((List.range n).map SemanticT.varDb) (by
        intro i bound
        rw [List.getElem_map, List.getElem_range]) t (by simpa [len] using checked.1)
      simp only [List.map_cons, head, ih checked.2]

/-- Original `type_e_subst_lem3`: de Bruijn substitution at a matching offset
keeps a free-variable check valid when the replacement types satisfy it. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_e_subst_lem3"]
theorem typeESubstLem3 (tvs : Nat) (tvs2 : List MlString) (t : SemanticT) :
    checkFreevars tvs tvs2 t = true →
      ∀ (tvs' : Nat) (targs : List SemanticT) (n : Nat),
        tvs = n + targs.length ∧ targs.all (checkFreevars tvs' tvs2) = true →
          checkFreevars (n + tvs') tvs2
            (deBruijnSubst n (targs.map (deBruijnInc 0 n)) t) = true := by
  refine checkFreevars.induct
    (motive1 := fun t => checkFreevars tvs tvs2 t = true →
      ∀ (tvs' : Nat) (targs : List SemanticT) (n : Nat),
        (tvs = n + targs.length ∧ targs.all (checkFreevars tvs' tvs2) = true) →
          checkFreevars (n + tvs') tvs2
            (deBruijnSubst n (targs.map (deBruijnInc 0 n)) t) = true)
    (motive2 := fun ts => checkFreevarsList tvs tvs2 ts = true →
      ∀ (tvs' : Nat) (targs : List SemanticT) (n : Nat),
        (tvs = n + targs.length ∧ targs.all (checkFreevars tvs' tvs2) = true) →
          checkFreevarsList (n + tvs') tvs2
            (deBruijnSubstList n (targs.map (deBruijnInc 0 n)) ts) = true)
    ?_ ?_ ?_ ?_ ?_ t
  · intro tv hck tvs' targs n _hcond
    simpa [checkFreevars, deBruijnSubst] using hck
  · intro k hck tvs' targs n hcond
    obtain ⟨hlen, hall⟩ := hcond
    simp only [checkFreevars, decide_eq_true_eq] at hck
    simp only [deBruijnSubst, List.length_map]
    by_cases hnk : n ≤ k
    · have hklt : k < targs.length + n := by omega
      rw [dite_eq_left (show n ≤ k ∧ k < targs.length + n from ⟨hnk, hklt⟩)]
      simp only [List.getElem_map]
      have hidx : k - n < targs.length := by omega
      exact checkFreevarsDeBruijnInc tvs' tvs2 (targs[k - n])
        ((List.all_eq_true.mp hall) _ (List.getElem_mem hidx)) n 0
    · have hk : k < n := by omega
      rw [dite_eq_right (by omega : ¬ (n ≤ k ∧ k < targs.length + n))]
      rw [ite_eq_right hnk]
      simp only [checkFreevars, decide_eq_true_eq]
      omega
  · intro ts id ih hck tvs' targs n hcond
    simp only [deBruijnSubst]
    simp only [checkFreevars] at hck ⊢
    exact ih hck tvs' targs n hcond
  · intro _hck tvs' targs n _hcond
    simp only [deBruijnSubstList, checkFreevarsList]
  · intro u us ih1 ih2 hck tvs' targs n hcond
    simp only [checkFreevarsList, deBruijnSubstList, Bool.and_eq_true] at hck ⊢
    exact ⟨ih1 hck.1 tvs' targs n hcond, ih2 hck.2 tvs' targs n hcond⟩

/-- Original `type_subst_lem1` (`typeSysPropsScript.sml:2254`, local): the
specialization of `check_freevars_subst` at an empty variable list and a closed
source bound. The HOL derived binder order `tvs targs t` and its curried
implication premises are preserved. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_subst_lem1"]
theorem type_subst_lem1 (tvs : Nat) (targs : List SemanticT) (t : SemanticT) :
    checkFreevars targs.length [] t = true →
      targs.all (checkFreevars tvs []) = true →
      checkFreevars tvs [] (deBruijnSubst 0 targs t) = true := by
  intro hbound hall
  have h := checkFreevarsSubst targs.length [] t hbound 0 targs tvs
    ⟨by omega, by simpa using hall⟩
  simpa using h

end Flapjack.TypeSysProps
