module

public import Flapjack.HolRef
public import Flapjack.Pancake.PanLang.Decl

@[expose] public section

namespace Flapjack.Pancake.Proofs.PanStructs.StructInfosOkExact

open Flapjack.Pancake.PanLang

private theorem structInfosOkExact_lookup_mem
    (name : MlS) (entries : StructContextExact) (info : StructInfoHOLExact)
    (hlookup : structContextLookupHOL name entries = some info) :
    name ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [structContextLookupHOL] at hlookup
  | cons entry entries ih =>
      obtain ⟨candidate, candidateInfo⟩ := entry
      by_cases hmatch : name = candidate
      · subst name
        simp
      · simp only [structContextLookupHOL, ite_eq_right hmatch] at hlookup
        have htail := ih hlookup
        simp [hmatch, htail]

private theorem structInfosOkExact_lookup_drop
    (n : Nat) (context : StructContextExact) (name : MlS) (info : StructInfoHOLExact)
    (hlookup : structContextLookupHOL name (context.drop n) = some info)
    (hnodup : (context.map Prod.fst).Nodup) :
    structContextLookupHOL name context = some info := by
  induction n generalizing context with
  | zero => simpa using hlookup
  | succ n ih =>
      cases context with
      | nil => simp at hlookup
      | cons entry rest =>
          obtain ⟨candidate, candidateInfo⟩ := entry
          have hnames : (candidate :: rest.map Prod.fst).Nodup := by
            simpa using hnodup
          obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnames
          have htail : structContextLookupHOL name (rest.drop n) = some info := by
            simpa using hlookup
          have hmemTail := structInfosOkExact_lookup_mem name (rest.drop n) info htail
          have hmemRest : name ∈ rest.map Prod.fst := by
            rw [List.map_drop] at hmemTail
            exact List.mem_of_mem_drop hmemTail
          have hne : name ≠ candidate := by
            intro heq
            apply hnot
            rw [← heq]
            exact hmemRest
          have hctx := ih rest htail hrest
          simpa [structContextLookupHOL, hne] using hctx

/-- Internal support for the exact `struct_infos_ok_cons` proof. This is the
    source `size_of_sh_with_ctxt_drop` argument specialized to exact carriers;
    the independently tagged counterpart lives in `CompileCorrect.lean`. -/
private theorem structInfosOkExact_sizeDrop (context : StructContextExact)
    (shape : ShapeHOL) (n : Nat)
    (hwf : isWfShapeExactHOL (context.drop n) shape = true)
    (hnodup : (context.map Prod.fst).Nodup) :
    sizeOfShapeWithContextHOL (context.drop n) shape =
      sizeOfShapeWithContextHOL context shape := by
  let contextDrop := context.drop n
  have hrec := sizeOfShapeWithContextHOL.induct
    (context := contextDrop)
    (motive_1 := fun sh =>
      isWfShapeExactHOL contextDrop sh = true →
        sizeOfShapeWithContextHOL contextDrop sh = sizeOfShapeWithContextHOL context sh)
    (motive_2 := fun shapes =>
      isWfShapesExactHOL contextDrop shapes = true →
        sizeOfShapesWithContextHOL contextDrop shapes =
          sizeOfShapesWithContextHOL context shapes)
    (case1 := by intro _; rfl)
    (case2 := by
      intro shapes ih hshapes
      simpa [sizeOfShapeWithContextHOL_comb] using ih hshapes)
    (case3 := by
      intro name info hlookup _
      have hctx := structInfosOkExact_lookup_drop n context name info hlookup hnodup
      simp [sizeOfShapeWithContextHOL, hlookup, hctx])
    (case4 := by
      intro name hlookup hwfname
      simp [isWfShapeExactHOL, hlookup] at hwfname)
    (case5 := by intro _; rfl)
    (case6 := by
      intro child rest ihChild ihRest hshapes
      simp only [isWfShapesExactHOL, Bool.and_eq_true] at hshapes
      obtain ⟨hchild, hrest⟩ := hshapes
      simp only [sizeOfShapesWithContextHOL]
      rw [ihChild hchild, ihRest hrest])
    shape
  exact hrec hwf

private theorem structInfosOkExact_lookup_isSome_drop (name : MlS)
    (context : StructContextExact) (n : Nat) :
    (structContextLookupHOL name (context.drop n)).isSome = true →
      (structContextLookupHOL name context).isSome = true := by
  induction context generalizing n with
  | nil => cases n <;> simp [structContextLookupHOL]
  | cons entry rest ih =>
      obtain ⟨candidate, info⟩ := entry
      cases n with
      | zero => simp
      | succ k =>
          simp only [List.drop_succ_cons]
          intro h
          have hrest := ih k h
          by_cases hmatch : name = candidate
          · simp [structContextLookupHOL, hmatch]
          · simpa [structContextLookupHOL, hmatch] using hrest

/-- `StructContextExact` instance of HOL `is_wf_shape_drop`
    (`pan_structsProofScript.sml:114`): a shape valid in a context suffix
    remains valid in the full context.  This is proof infrastructure for the
    exact-carrier developments; the tagged payload-polymorphic port of HOL's
    statement is `isWfShapeHOL_drop` above. -/
theorem isWfShapeExactHOL_drop (context : StructContextExact) (shape : ShapeHOL)
    (n : Nat) :
    isWfShapeExactHOL (context.drop n) shape = true →
      isWfShapeExactHOL context shape = true := by
  let contextDrop := context.drop n
  have hrec := sizeOfShapeWithContextHOL.induct
    (context := contextDrop)
    (motive_1 := fun sh =>
      isWfShapeExactHOL contextDrop sh = true → isWfShapeExactHOL context sh = true)
    (motive_2 := fun shapes =>
      isWfShapesExactHOL contextDrop shapes = true →
        isWfShapesExactHOL context shapes = true)
    (case1 := by intro _; rfl)
    (case2 := by
      intro shapes ih hwf
      simpa [isWfShapeExactHOL_comb] using ih hwf)
    (case3 := by
      intro name info hlookup _
      have hctx := structInfosOkExact_lookup_isSome_drop name context n (by
        simp [contextDrop, hlookup])
      simp [isWfShapeExactHOL, hctx])
    (case4 := by
      intro name hlookup hwf
      simp [isWfShapeExactHOL, contextDrop, hlookup] at hwf)
    (case5 := by intro _; rfl)
    (case6 := by
      intro shape rest ihShape ihRest hwf
      simp only [isWfShapesExactHOL, Bool.and_eq_true] at hwf ⊢
      exact ⟨ihShape hwf.1, ihRest hwf.2⟩)
    shape
  exact hrec

private theorem isWfShapesExactHOL_drop (context : StructContextExact)
    (shapes : List ShapeHOL) (n : Nat)
    (hwf : isWfShapesExactHOL (context.drop n) shapes = true) :
    isWfShapesExactHOL context shapes = true := by
  induction shapes with
  | nil => rfl
  | cons shape rest ih =>
      simp only [isWfShapesExactHOL, Bool.and_eq_true] at hwf ⊢
      exact ⟨isWfShapeExactHOL_drop context shape n hwf.1, ih hwf.2⟩

/-- Exact logical reading of HOL `struct_infos_ok_def`
    (`pan_structsProofScript.sml:68-76`). The context and entry are the HOL
    `mlstring`/`shape`/fields-and-size carriers `StructContextExact` and
    `StructInfoHOLExact`; in particular, no production `shapedFields` cache is
    present. HOL's Boolean invariant is represented as a Lean proposition.
    The four clauses retain the source field-key distinctness, context-key
    distinctness, suffix well-formedness, and context-based size condition. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "struct_infos_ok_def"]
def structInfosOkHOLExact (context : StructContextExact) : Prop :=
  (∀ entry ∈ context, (entry.2.fields.map Prod.fst).Nodup) ∧
  (context.map Prod.fst).Nodup ∧
  (∀ (i : Nat) (name : MlS) (info : StructInfoHOLExact),
      context[i]? = some (name, info) →
      isWfShapesExactHOL (context.drop (i + 1)) (info.fields.map Prod.snd) = true) ∧
  (∀ entry ∈ context,
      entry.2.size = sizeOfShapeWithContextHOL context
        (.comb (entry.2.fields.map Prod.snd)))

/-- Exact HOL `struct_infos_ok_cons`
    (`pan_structsProofScript.sml:132-139`). Its five premises and conclusion
    use the exact `StructContextExact` and `StructInfoHOLExact` carriers. The
    `List.Nodup` and exact Boolean well-formedness premises are Lean readings
    of HOL `ALL_DISTINCT` and `EVERY`; `structInfosOkHOLExact` expands to the
    four clauses of the tagged HOL definition above. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "struct_infos_ok_cons"]
theorem structInfosOkHOLExact_cons (xs : StructContextExact) (nm : MlS)
    (info : StructInfoHOLExact)
    (hxs : structInfosOkHOLExact xs)
    (hflds : (info.fields.map Prod.fst).Nodup)
    (hfresh : nm ∉ xs.map Prod.fst)
    (hwf : isWfShapesExactHOL xs (info.fields.map Prod.snd) = true)
    (hsize : info.size = sizeOfShapeWithContextHOL xs
      (.comb (info.fields.map Prod.snd))) :
    structInfosOkHOLExact ((nm, info) :: xs) := by
  rcases hxs with ⟨hfields, hkeys, hshapes, hsizes⟩
  have hkeysCons : (((nm, info) :: xs).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    exact ⟨hfresh, hkeys⟩
  have hsizeDrop (shape : ShapeHOL)
      (hshape : isWfShapeExactHOL xs shape = true) :
      sizeOfShapeWithContextHOL xs shape =
        sizeOfShapeWithContextHOL ((nm, info) :: xs) shape := by
    have hdrop := structInfosOkExact_sizeDrop
      ((nm, info) :: xs) shape 1 (by simpa using hshape) hkeysCons
    simpa using hdrop
  refine ⟨?_, hkeysCons, ?_, ?_⟩
  · intro entry hentry
    rcases List.mem_cons.mp hentry with hhead | htail
    · cases hhead
      exact hflds
    · exact hfields entry htail
  · intro i name oldInfo hget
    cases i with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        simpa using hwf
    | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        have hdrop : ((nm, info) :: xs).drop (Nat.succ k + 1) = xs.drop (k + 1) := by
          rw [Nat.succ_eq_add_one, List.drop_succ_cons]
        rw [hdrop]
        exact hshapes k name oldInfo hget
  · intro entry hentry
    rcases List.mem_cons.mp hentry with hhead | htail
    · cases hhead
      have hwfComb : isWfShapeExactHOL xs
          (.comb (info.fields.map Prod.snd)) = true := by
        simpa [isWfShapeExactHOL] using hwf
      calc
        info.size = sizeOfShapeWithContextHOL xs
            (.comb (info.fields.map Prod.snd)) := hsize
        _ = sizeOfShapeWithContextHOL ((nm, info) :: xs)
            (.comb (info.fields.map Prod.snd)) := hsizeDrop _ hwfComb
    · obtain ⟨name, oldInfo⟩ := entry
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem htail
      have hget : xs[i]? = some (name, oldInfo) := by
        rw [List.getElem?_eq_getElem hi]
        exact congrArg some heq
      have hwfTail : isWfShapeExactHOL (xs.drop (i + 1))
          (.comb (oldInfo.fields.map Prod.snd)) = true := by
        have hfieldsWf := hshapes i name oldInfo hget
        simpa [isWfShapeExactHOL] using hfieldsWf
      have hdropOld := structInfosOkExact_sizeDrop xs
        (.comb (oldInfo.fields.map Prod.snd)) (i + 1) hwfTail hkeys
      have hdropCons := structInfosOkExact_sizeDrop ((nm, info) :: xs)
        (.comb (oldInfo.fields.map Prod.snd)) (i + 2) (by
          simpa [List.drop] using hwfTail) hkeysCons
      have hdropEq : ((nm, info) :: xs).drop (i + 2) = xs.drop (i + 1) := by
        simp [List.drop]
      rw [hdropEq] at hdropCons
      calc
        oldInfo.size = sizeOfShapeWithContextHOL xs
            (.comb (oldInfo.fields.map Prod.snd)) := hsizes (name, oldInfo) htail
        _ = sizeOfShapeWithContextHOL (xs.drop (i + 1))
            (.comb (oldInfo.fields.map Prod.snd)) := hdropOld.symm
        _ = sizeOfShapeWithContextHOL ((nm, info) :: xs)
            (.comb (oldInfo.fields.map Prod.snd)) := hdropCons

/-- Exact HOL `struct_infos_ok_drop`
    (`pan_structsProofScript.sml:169-196`). The source implication is retained
    over the exact list, `mlstring`, shape, and fields/size-only record
    carriers. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "struct_infos_ok_drop"]
theorem structInfosOkHOLExact_drop (n : Nat) (context : StructContextExact)
    (hok : structInfosOkHOLExact context) :
    structInfosOkHOLExact (context.drop n) := by
  rcases hok with ⟨hfields, hkeys, hshapes, hsizes⟩
  have hshapesDrop :
      ∀ (i : Nat) (name : MlS) (info : StructInfoHOLExact),
        (context.drop n)[i]? = some (name, info) →
        isWfShapesExactHOL ((context.drop n).drop (i + 1))
          (info.fields.map Prod.snd) = true := by
    intro i name info hget
    have hgetOriginal : context[n + i]? = some (name, info) := by
      simpa only [List.getElem?_drop] using hget
    have horiginal := hshapes (n + i) name info hgetOriginal
    have hdropEq : (context.drop n).drop (i + 1) = context.drop ((n + i) + 1) := by
      rw [List.drop_drop]
      congr 1 <;> omega
    rw [hdropEq]
    exact horiginal
  refine ⟨?_, ?_, hshapesDrop, ?_⟩
  · intro entry hmem
    apply hfields entry (List.mem_of_mem_drop hmem)
  · rw [List.map_drop]
    exact List.Sublist.nodup (List.drop_sublist n (context.map Prod.fst)) hkeys
  · intro entry hmem
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
    have hgetDrop : (context.drop n)[j]? = some entry := by
      rw [List.getElem?_eq_getElem hj]
      exact congrArg some heq
    have hgetOriginal : context[n + j]? = some entry := by
      simpa only [List.getElem?_drop] using hgetDrop
    obtain ⟨name, info⟩ := entry
    have hinfoOriginal : info.size =
        sizeOfShapeWithContextHOL context (.comb (info.fields.map Prod.snd)) :=
      hsizes (name, info) (List.mem_of_mem_drop hmem)
    have hshapeSuffix := hshapes (n + j) name info hgetOriginal
    have hshapeContext : isWfShapesExactHOL (context.drop n)
        (info.fields.map Prod.snd) = true := by
      have hdropEq : (context.drop n).drop (j + 1) = context.drop ((n + j) + 1) := by
        rw [List.drop_drop]
        congr 1 <;> omega
      have hshapeSuffix' : isWfShapesExactHOL
          ((context.drop n).drop (j + 1)) (info.fields.map Prod.snd) = true := by
        rw [hdropEq]
        exact hshapeSuffix
      exact isWfShapesExactHOL_drop (context.drop n)
        (info.fields.map Prod.snd) (j + 1) hshapeSuffix'
    have hsizeEq := structInfosOkExact_sizeDrop context
      (.comb (info.fields.map Prod.snd)) n (by
        simpa [isWfShapeExactHOL] using hshapeContext) hkeys
    simpa [hinfoOriginal] using hsizeEq.symm

/-- Exact HOL `struct_infos_ok_append`
    (`pan_structsProofScript.sml:198-203`): the invariant on an appended
    context implies the invariant on its suffix. This is the source theorem
    derived by dropping the left prefix. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "struct_infos_ok_append"]
theorem structInfosOkHOLExact_append (xs ys : StructContextExact)
    (hok : structInfosOkHOLExact (xs ++ ys)) :
    structInfosOkHOLExact ys := by
  have hdrop := structInfosOkHOLExact_drop xs.length (xs ++ ys) hok
  simpa using hdrop

/-- Exact HOL `alookup_map_structs_ok`
    (`pan_structsProofScript.sml:243`): a structure found by `ALOOKUP` in a
    valid context has distinct field names. The context and the returned entry
    are the exact `StructContextExact`/`StructInfoHOLExact` carriers, lookup is
    the reviewed `ALOOKUP` analogue `structContextLookupHOL`, and
    `ALL_DISTINCT (MAP FST info.fields)` is `(info.fields.map Prod.fst).Nodup`. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "alookup_map_structs_ok"]
theorem structInfosOkHOLExact_lookup_fields_nodup (name : MlS)
    (context : StructContextExact) (info : StructInfoHOLExact)
    (hlookup : structContextLookupHOL name context = some info)
    (hok : structInfosOkHOLExact context) :
    (info.fields.map Prod.fst).Nodup := by
  induction context with
  | nil => simp [structContextLookupHOL] at hlookup
  | cons entry rest ih =>
      obtain ⟨candidate, entryInfo⟩ := entry
      rw [structContextLookupHOL_cons] at hlookup
      by_cases hmatch : name = candidate
      · rw [ite_eq_left hmatch] at hlookup
        have heq : entryInfo = info := Option.some.inj hlookup
        subst heq
        exact hok.1 (candidate, entryInfo) (by simp)
      · rw [ite_eq_right hmatch] at hlookup
        have hrest : structInfosOkHOLExact rest := by
          simpa using structInfosOkHOLExact_drop 1 ((candidate, entryInfo) :: rest) hok
        exact ih hlookup hrest


/-- Exact HOL `is_wf_shape_drop` (`pan_structsProofScript.sml:114-116`):
    `!sh_ctxt sh n. is_wf_shape (DROP n sh_ctxt) sh ==> is_wf_shape sh_ctxt sh`.
    HOL's context payload type is independent, and `is_wf_shape` only tests
    name presence, so the context is the payload-polymorphic
    `List (MlS × α)` carrier of the tagged `isWfShapeExactHOL`. -/
@[hol "cakeml/pancake/proofs/pan_structsProofScript.sml" "is_wf_shape_drop"]
theorem isWfShapeHOL_drop {α : Type} (sh_ctxt : List (MlS × α)) (sh : ShapeHOL)
    (n : Nat) :
    isWfShapeExactHOL (sh_ctxt.drop n) sh = true →
      isWfShapeExactHOL sh_ctxt sh = true := by
  have hlookupDrop : ∀ (ctxt : List (MlS × α)) (name : MlS) (k : Nat),
      (structContextLookupHOL name (ctxt.drop k)).isSome = true →
        (structContextLookupHOL name ctxt).isSome = true := by
    intro ctxt
    induction ctxt with
    | nil =>
      intro name k
      cases k
      all_goals simp [structContextLookupHOL]
    | cons entry rest ih =>
        intro name k
        obtain ⟨candidate, info⟩ := entry
        cases k with
        | zero => simp
        | succ j =>
            simp only [List.drop_succ_cons]
            intro h
            have hrest := ih name j h
            by_cases hmatch : name = candidate
            · simp [structContextLookupHOL, hmatch]
            · simpa [structContextLookupHOL, hmatch] using hrest
  let contextDrop := sh_ctxt.drop n
  refine isWfShapeExactHOL.induct
    (motive_1 := fun sh =>
      isWfShapeExactHOL contextDrop sh = true → isWfShapeExactHOL sh_ctxt sh = true)
    (motive_2 := fun shapes =>
      isWfShapesExactHOL contextDrop shapes = true →
        isWfShapesExactHOL sh_ctxt shapes = true)
    ?_ ?_ ?_ ?_ ?_ sh
  · intro _
    rfl
  · intro shapes ih hwf
    simpa only [isWfShapeExactHOL] using ih hwf
  · intro name hwf
    have hctx := hlookupDrop sh_ctxt name n (by
      simpa [contextDrop, isWfShapeExactHOL] using hwf)
    simpa [isWfShapeExactHOL] using hctx
  · intro _
    rfl
  · intro shape rest ihShape ihRest hwf
    simp only [isWfShapesExactHOL, Bool.and_eq_true] at hwf ⊢
    exact ⟨ihShape hwf.1, ihRest hwf.2⟩

end Flapjack.Pancake.Proofs.PanStructs.StructInfosOkExact
