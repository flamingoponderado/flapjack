module

public import Flapjack.Misc.ListEl
public import Flapjack.Misc.Option
public import Flapjack.FiniteMap
public import Flapjack.Pancake.CrepLang
public import Flapjack.Pancake.CrepLang.Exp
public import Flapjack.Pancake.CrepLang.Prog
public import Flapjack.Pancake.Semantics.CrepSem
public import Flapjack.Pancake.Semantics.CrepSem.HOLState
public import Flapjack.Pancake.Semantics.CrepSem.EvaluateHOL
public import Flapjack.Pancake.Semantics.CrepSem.EvaluateInd
public import Flapjack.Pancake.Semantics.CrepSem.EventsMono
public import Flapjack.Pancake.Semantics.CrepSem.AddClock
public import Flapjack.Pancake.PanCommon
public import Flapjack.Pancake.Semantics.PanCommonProps

@[expose] public section

/-!
Crepe language properties from `cakeml/pancake/semantics/crepPropsScript.sml`.

This module depends on the language definitions and helpers in `CrepLang`;
the language module does not depend on these semantic properties.
-/

namespace Flapjack

universe u

/-- Flapjack-specific head collector for Crep expressions. HOL's
    `cexp_heads_simp_def` is element-polymorphic, so its faithful port remains
    open. The empty-list guard makes the `headD` default unreachable. -/
def cexpHeadsSimp : List (List (CrepExp α)) → Option (List (CrepExp α))
  | expressions =>
      if expressions.any List.isEmpty then none
      else some (expressions.map (fun expression => expression.headD (.var 0)))

/-- Exact port of HOL `crepProps$cexp_heads_simp_def`
    (`cakeml/pancake/semantics/crepPropsScript.sml:11`):
    `cexp_heads_simp es = if MEM [] es then NONE else SOME (MAP HD es)`.
    The element type is free and independent, as in HOL. `MEM [] es` is list
    membership (`DecidableEq α` is Lean's encoding of HOL `=`), and HOL's
    total `HD` is the reviewed `holHd` rendering, whose per-type `[Nonempty α]`
    instance is listed as `total_function_inhabitants`. The `MEM []` guard
    makes HOL's `HD [] = ARB` clause unreachable, but the rendering keeps
    HOL's shape. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "cexp_heads_simp_def"
  (total_function_inhabitants := [α])]
noncomputable def cexpHeadsSimpHOL {α : Type} [DecidableEq α] [Nonempty α] :
    List (List α) → Option (List α)
  | es => if ([] : List α) ∈ es then none else some (es.map holHd)

mutual
/-- Faithful port of Cake `crepProps$every_exp` from
    `cakeml/pancake/semantics/crepPropsScript.sml:1300`: `every_exp P e`
    holds when `P` holds of `e` and of every subexpression of `e`.

    FLAPJACK-SPECIFIC (not an exact HOL port): generic over `CrepExp α`, while
    HOL `crepLang$exp` is indexed by the word length. The exact width-indexed
    tag is on `crepEveryExpW` below. -/
def crepEveryExp (predicate : CrepExp α → Bool) : CrepExp α → Bool
  | .const value => predicate (.const value)
  | .var name => predicate (.var name)
  | .load address => predicate (.load address) && crepEveryExp predicate address
  | .load32 address => predicate (.load32 address) && crepEveryExp predicate address
  | .loadByte address => predicate (.loadByte address) && crepEveryExp predicate address
  | .loadGlob address => predicate (.loadGlob address)
  | .op operator arguments =>
      predicate (.op operator arguments) && crepEveryExpList predicate arguments
  | .crepOp operator arguments =>
      predicate (.crepOp operator arguments) && crepEveryExpList predicate arguments
  | .cmp operator left right =>
      predicate (.cmp operator left right) && crepEveryExp predicate left &&
        crepEveryExp predicate right
  | .shift operator left right =>
      predicate (.shift operator left right) && crepEveryExp predicate left &&
        crepEveryExp predicate right
  | .baseAddr => predicate .baseAddr
  | .topAddr => predicate .topAddr
/-- Cake's `EVERY (every_exp P)` list traversal. -/
def crepEveryExpList (predicate : CrepExp α → Bool) : List (CrepExp α) → Bool
  | [] => true
  | expression :: expressions =>
      crepEveryExp predicate expression && crepEveryExpList predicate expressions
end

/-- Exact width-indexed counterpart of HOL `every_exp_def` over
    `CrepExp (BitVec width)`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "every_exp_def"]
def crepEveryExpW {width : Nat} [NeZero width]
    (predicate : CrepExp (BitVec width) → Bool)
    (expression : CrepExp (BitVec width)) : Bool :=
  crepEveryExp predicate expression

/-- HOL `map_var_cexp_eq_var`: mapping `Var` over a list and flattening each
    expression's variable list recovers the original list. -/
-- FLAPJACK-SPECIFIC (not an exact HOL port): generic over the word element type,
-- while HOL `prog`/`exp` are indexed by the word length.  The exact width-indexed
-- tag is on the corresponding `map_var_crepExpVars_eqW` declaration below.
theorem map_var_crepExpVars_eq {α : Type} (names : List Nat) :
    (names.map (CrepExp.var (α := α))).flatMap crepExpVars = names := by
  induction names with
  | nil => rfl
  | cons name names ih => simp [crepExpVars_var, ih]

/-! Faithful port of Cake `crepProps$length_load_globals_eq_read_size`
    (`cakeml/pancake/semantics/crepPropsScript.sml:467`). -/
-- FLAPJACK-SPECIFIC (not an exact HOL port): generic over the word element type,
-- while HOL `prog`/`exp` are indexed by the word length.  The exact width-indexed
-- tag is on the corresponding `loadGlobals_lengthW` declaration below.
theorem loadGlobals_length {α : Type u}
    (address : BitVec 5) (count : Nat) :
    (loadGlobals (α := α) address count).length = count := by
  induction count generalizing address with
  | zero => rfl
  | succ count ih => simp [loadGlobals, ih]

/-! Faithful port of Cake
    `crepProps$el_load_globals_elem`
    (`cakeml/pancake/semantics/crepPropsScript.sml:474`). The Lean `BitVec`
    specializes HOL's polymorphic word, `BitVec.ofNat` represents `n2w`, and
    the bound lets Lean use total list indexing just as HOL's `EL` does. -/
-- FLAPJACK-SPECIFIC (not an exact HOL port): generic over the word element type,
-- while HOL `prog`/`exp` are indexed by the word length.  The exact width-indexed
-- tag is on the corresponding `loadGlobals_getElemW` declaration below.
theorem loadGlobals_getElem
    (address : BitVec 5) (count n : Nat) (h : n < count) :
    (loadGlobals (α := α) address count)[n]'(by
      simpa only [loadGlobals_length] using h) =
        .loadGlob (address + BitVec.ofNat 5 n) := by
  induction count generalizing address n with
  | zero => omega
  | succ count ih =>
      cases n with
      | zero => simp [loadGlobals]
      | succ n =>
          have hlt : n < count := by omega
          simp only [loadGlobals, List.getElem_cons_succ]
          rw [ih (address := address + 1) (n := n) hlt]
          have haddr :
              (address + 1) + BitVec.ofNat 5 n =
                address + BitVec.ofNat 5 (n + 1) := by
            rw [BitVec.ofNat_add]
            simp
            ac_rfl
          rw [haddr]

/-- Faithful port of Cake `crepProps$var_cexp_load_globals_empty`
    (`cakeml/pancake/semantics/crepPropsScript.sml:698`): the loads generated by
    `load_globals` contain no local variables. -/
-- FLAPJACK-SPECIFIC (not an exact HOL port): generic over the word element type,
-- while HOL `prog`/`exp` are indexed by the word length.  The exact width-indexed
-- tag is on the corresponding `loadGlobals_crepExpVars_emptyW` declaration below.
theorem loadGlobals_crepExpVars_empty {α : Type u}
    (address : BitVec 5) (count : Nat) :
    (loadGlobals (α := α) address count).flatMap crepExpVars = [] := by
  induction count generalizing address with
  | zero => simp [loadGlobals]
  | succ count ih => simp [loadGlobals, ih, crepExpVars]

/-- Flapjack analogue of Cake
    `crepProps$assigned_free_vars_IMP_assigned_vars`
    (`cakeml/pancake/semantics/crepPropsScript.sml:373`): every free variable of
    a program is an assigned variable of that program. Its width-specialized
    counterpart below still uses String-backed function names in `CrepProg`,
    unlike HOL's `mlstring` identifiers, so neither declaration is tagged; the
    exact `mlstring`/width-indexed port is
    `crepAssignedFreeVarsHOL_imp_crepAssignedVarsHOL` below. -/
theorem mem_crepAssignedFreeVars_imp_mem_crepAssignedVars (program : CrepProg α) (name : Nat)
    (h : name ∈ crepAssignedFreeVars program) : name ∈ crepAssignedVars program := by
  revert h
  induction program using crepAssignedFreeVars.induct with
  | case1 => intro h; simp [crepAssignedFreeVars] at h
  | case2 => intro h; simp_all [crepAssignedFreeVars, crepAssignedVars]
  | case3 => intro h; simpa [crepAssignedFreeVars, crepAssignedVars] using h
  | case4 => intro h; simpa [crepAssignedFreeVars, crepAssignedVars] using h
  | case5 =>
      intro h
      simp only [crepAssignedFreeVars, crepAssignedVars, List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
  | case6 =>
      intro h
      simp only [crepAssignedFreeVars, crepAssignedVars, List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
  | case7 => intro h; simp_all [crepAssignedFreeVars, crepAssignedVars]
  | case8 =>
      intro h
      simp only [crepAssignedFreeVars, crepAssignedVars, List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
  | case9 => intro h; simpa [crepAssignedFreeVars, crepAssignedVars] using h
  | case10 => intro h; simpa [crepAssignedFreeVars, crepAssignedVars] using h
  | case11 => intro h; simp [crepAssignedFreeVars] at h

/-- Exact port of Cake `crepProps$assigned_free_vars_IMP_assigned_vars`
    (`cakeml/pancake/semantics/crepPropsScript.sml:373-378`) over the exact
    `CrepProgHOL` carrier (MlString function names and width-indexed words):
    every free variable of a program is an assigned variable of that program. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_free_vars_IMP_assigned_vars"]
theorem crepAssignedFreeVarsHOL_imp_crepAssignedVarsHOL {width : Nat} [NeZero width]
    (program : CrepProgHOL width) (name : Nat)
    (h : name ∈ crepAssignedFreeVarsHOL program) : name ∈ crepAssignedVarsHOL program := by
  revert h
  induction program using crepAssignedFreeVarsHOL.induct
  all_goals
    intro h
    simp_all [crepAssignedFreeVarsHOL, crepAssignedVarsHOL, List.mem_append]
    try grind

/-- Production bridge: transporting the exact HOL theorem across `crepProgToHOL`
    recovers the executable `CrepProg` implication, so the exact-carrier port and
    the production property agree. -/
theorem crepAssignedFreeVars_imp_crepAssignedVars_via_HOL {width : Nat} [NeZero width]
    (program : CrepProg (BitVec width)) (name : Nat)
    (h : name ∈ crepAssignedFreeVars program) : name ∈ crepAssignedVars program := by
  have hhol : name ∈ crepAssignedFreeVarsHOL (crepProgToHOL program) := by
    simpa [crepProgToHOL_crepAssignedFreeVars] using h
  have hmem := crepAssignedFreeVarsHOL_imp_crepAssignedVarsHOL (crepProgToHOL program) name hhol
  simpa [crepProgToHOL_crepAssignedVars] using hmem

/-- Variable-form of `nested_seq_assigned_free_vars_eq`: assigning each name
    from a temporary variable still assigns exactly the names. This is the form
    emitted by the non-`distinctLists` branch of `compileProgHOL`. -/
theorem crepAssignedFreeVars_nestedSeq_assign_var_zipWith {α : Type u}
    (names temporaries : List Nat) (h : names.length = temporaries.length) :
    crepAssignedFreeVars
        (crepNestedSeq
          (names.zipWith
            (fun name temporary => CrepProg.assign name (.var temporary : CrepExp α))
            temporaries)) =
      names := by
  induction names generalizing temporaries with
  | nil =>
      cases temporaries with
      | nil => simp [crepNestedSeq, crepAssignedFreeVars]
      | cons temporary temporaries => simp at h
  | cons name names ih =>
      cases temporaries with
      | nil => simp at h
      | cons temporary temporaries =>
          simp only [List.zipWith_cons_cons, List.length_cons] at h ⊢
          simp [crepNestedSeq, crepAssignedFreeVars, ih temporaries (by omega)]

/-- Untagged production adapter: writing a `word_lab` global cell on the
    14-field `CrepRuntimeState` leaves every local binding unchanged. HOL's
    exact `FLOOKUP_set_globals` (crepPropsScript.sml:297) is over the 11-field
    state; the same field equation is proved below over Flapjack's state, whose
    code map still has a String/`mlstring` carrier mismatch. -/
theorem flookup_setCrepRuntimeGlobals_locals {α σ : Type}
    (gv : BitVec 5) (w : PanWordLab α) (s : CrepRuntimeState α σ) (n : Nat) :
    FLOOKUP (setCrepRuntimeGlobals gv w s).locals n = FLOOKUP s.locals n :=
  rfl

/-- Generic-`α` analogue of `crepProps$FLOOKUP_set_globals`, deliberately
    untagged because HOL's state code map is keyed by `mlstring` and stores
    `mlstring`-bearing programs, while Flapjack uses `String`.
    `FLOOKUP (set_globals gv w s).locals n = FLOOKUP s.locals n`
    (crepPropsScript.sml:297). -/
theorem flookup_setCrepHolGlobals_locals {α σ : Type}
    (gv : BitVec 5) (w : PanWordLab α) (s : CrepHolState α σ) (n : Nat) :
    FLOOKUP (setCrepHolGlobals gv w s).locals n = FLOOKUP s.locals n :=
  rfl

/-! Membership equations for `crepAssignedFreeVars`, exposing Cake's
`assigned_free_vars_def` (`cakeml/pancake/crepLangScript.sml:149`) clause by
clause.  These keep the `not_mem_context_assigned_mem_gt` induction from
unfolding the well-founded definition at every `compileProgHOL` branch. -/

theorem mem_crepAssignedFreeVars_assign {α : Type u} (name : Nat)
    (value : CrepExp α) (x : Nat) :
    x ∈ crepAssignedFreeVars (.assign name value : CrepProg α) ↔ x = name := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_primitive {α : Type u} (names : List Nat)
    (operator : PrimOp) (arguments : List Nat) (x : Nat) :
    x ∈ crepAssignedFreeVars (.primitive names operator arguments : CrepProg α) ↔
      x ∈ names := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_seq {α : Type u} (first second : CrepProg α)
    (x : Nat) :
    x ∈ crepAssignedFreeVars (.seq first second) ↔
      x ∈ crepAssignedFreeVars first ∨ x ∈ crepAssignedFreeVars second := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_ite {α : Type u} (condition : CrepExp α)
    (thenBranch elseBranch : CrepProg α) (x : Nat) :
    x ∈ crepAssignedFreeVars (.ite condition thenBranch elseBranch) ↔
      x ∈ crepAssignedFreeVars thenBranch ∨ x ∈ crepAssignedFreeVars elseBranch := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_while {α : Type u} (condition : CrepExp α)
    (body : CrepProg α) (x : Nat) :
    x ∈ crepAssignedFreeVars (.while condition body) ↔
      x ∈ crepAssignedFreeVars body := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_shMem {α : Type u} (operator : WordMemOp)
    (name : Nat) (address : CrepExp α) (x : Nat) :
    x ∈ crepAssignedFreeVars (.shMem operator name address) ↔ x = name := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_call_some_some {α : Type u} (returns : List Nat)
    (code : α) (handler : CrepProg α) (name : FunName)
    (arguments : List (CrepExp α)) (x : Nat) :
    x ∈ crepAssignedFreeVars (.call (some (returns, some (code, handler))) name arguments) ↔
      x ∈ returns ∨ x ∈ crepAssignedFreeVars handler := by
  simp [crepAssignedFreeVars]

theorem mem_crepAssignedFreeVars_call_some_none {α : Type u} (returns : List Nat)
    (name : FunName) (arguments : List (CrepExp α)) (x : Nat) :
    x ∈ crepAssignedFreeVars (.call (some (returns, none)) name arguments) ↔
      x ∈ returns := by
  simp [crepAssignedFreeVars]

/-- CakeML's `flookup_res_var_distinct_zip_eq` (`crepPropsScript.sml:777`):
    folding `res_var` over the zip of a key list with its values leaves a key
    that is not in the key list untouched. -/
-- FLAPJACK-SPECIFIC (not an exact HOL port): HOL quantifies the key type freely, but this
-- statement requires [BEq α] [LawfulBEq α] because `resVar` uses Boolean key equality.
-- The raw function carrier also admits infinite support. Faithful finite-support port tracked by
-- bead flapjack-pxn.18.5.5.19 / flapjack-pxn.18.3.7.1.3.1.1.3.1.
theorem flookup_res_var_distinct_zip_eq [BEq α] [LawfulBEq α]
    (xs : List α) (ys : List (Option β)) (fm : FiniteMap α β) (x : α)
    (hlen : xs.length = ys.length) (hx : x ∉ xs) :
    FLOOKUP ((xs.zip ys).foldl resVar fm) x = FLOOKUP fm x :=
  FLOOKUP_foldl_resVar_zip_not_mem xs ys fm x hlen hx

/-! ## Width-indexed crepProps counterparts

HOL `crepPropsScript.sml` `exp`/`prog` are word-length indexed (`'a word`), so
the generic-over-`α` helper theorems above need positive-width specializations.
Expression-only wrappers below retain exact tags because `CrepExp` contains no
String-backed identifiers. The later program-property counterparts are
untagged: `CrepProg` embeds `FunName = String` in its `Call` and `ExtCall`
constructors, whereas HOL uses `funname = mlstring`. A width-indexed word payload
does not repair that identifier-carrier mismatch. -/

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "map_var_cexp_eq_var"]
theorem map_var_crepExpVars_eqW {width : Nat} [NeZero width] (names : List Nat) :
    (names.map (CrepExp.var (α := BitVec width))).flatMap crepExpVarsW = names :=
  map_var_crepExpVars_eq names

/-! Exact expression-carrier corollary of HOL
    `crepProps$length_load_shape_eq_shape` (`crepPropsScript.sml:30`). -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "length_load_shape_eq_shape"]
theorem length_loadShapeHOLW {width : Nat} [NeZero width]
    (count : Nat) (address : BitVec width) (value : CrepExpHOL width) :
    (loadShapeBytesHOLW address count value).length = count := by
  induction count generalizing address <;> simp [loadShapeBytesHOLW, *]

/-- BitVec stride algebra used by the exact `eval_load_shape_el_rel` port:
    advancing the running address by one `bytes_in_word` matches HOL's closed
    form `a + bytes_in_word * n2w n`. -/
private theorem loadShape_stride_step {width : Nat}
    (address stride : BitVec width) (n : Nat) :
    (address + stride) + stride * BitVec.ofNat width n =
      address + stride * BitVec.ofNat width (n + 1) := by
  rw [BitVec.ofNat_add, BitVec.mul_add]
  simp only [BitVec.mul_one]
  ac_rfl

/-- The zero-address special case: HOL `load_shape 0 _ e` emits the bare
    `Load e`, which evaluates exactly like `Load (Op Add [e; Const 0])`. -/
private theorem eval_load_op_add_zero {width : Nat} [NeZero width] {σ : Type}
    (targetState : CrepSemHOLState width σ) [DecidablePred targetState.memaddrs]
    (value : CrepExpHOL width) :
    evalCrepSemHOLExp targetState
        (.load (.op .add [value, .const (0 : BitVec width)])) =
      evalCrepSemHOLExp targetState (.load value) := by
  cases h : evalCrepSemHOLExp targetState value with
  | none => simp [evalCrepSemHOLExp, h]
  | some lab =>
      cases lab with
      | word w => simp [evalCrepSemHOLExp, h, wordOpHOL, wordOp]

/-- Exact width-indexed counterpart of HOL `crepProps$eval_load_shape_el_rel`
    (`cakeml/pancake/semantics/crepPropsScript.sml:40`): for `n < count`, the
    `n`-th generated load of `loadShapeBytesHOLW` evaluates exactly like the
    strided `Load (Op Add [e; Const (a + bytes_in_word * n2w n)])`, where the
    byte stride `bytes_in_word` is `n2w (width DIV 8)` and `n2w` is
    `BitVec.ofNat`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "eval_load_shape_el_rel"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem eval_loadShapeBytesHOLW_getElem {width : Nat} [NeZero width] {σ : Type}
    (targetState : CrepSemHOLState width σ) [DecidablePred targetState.memaddrs]
    (address : BitVec width) (count : Nat) (value : CrepExpHOL width) (n : Nat)
    (hn : n < count) :
    evalCrepSemHOLExp targetState
        ((loadShapeBytesHOLW address count value)[n]'(by
          simpa only [length_loadShapeHOLW] using hn)) =
      evalCrepSemHOLExp targetState
        (.load (.op .add [value,
          .const (address + BitVec.ofNat width (width / 8) * BitVec.ofNat width n)])) := by
  induction count generalizing address n with
  | zero => omega
  | succ count ih =>
      simp only [loadShapeBytesHOLW]
      cases n with
      | zero =>
          simp only [List.getElem_cons_zero]
          split
          · rename_i hcond
            have haddr : address = 0 := by simpa only [beq_iff_eq] using hcond
            subst haddr
            exact (eval_load_op_add_zero targetState value).symm
          · simp
      | succ n =>
          have hn' : n < count := by omega
          rw [List.getElem_cons_succ]
          rw [ih (address := address + BitVec.ofNat width (width / 8)) (n := n) hn']
          rw [loadShape_stride_step]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "length_load_globals_eq_read_size"]
theorem loadGlobals_lengthW {width : Nat} [NeZero width]
    (address : BitVec 5) (count : Nat) :
    (loadGlobalsW (width := width) address count).length = count :=
  loadGlobals_length address count

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "el_load_globals_elem"]
theorem loadGlobals_getElemW {width : Nat} [NeZero width]
    (address : BitVec 5) (count n : Nat) (h : n < count) :
    (loadGlobalsW (width := width) address count)[n]'(by
      simpa only [loadGlobals_lengthW] using h) =
        .loadGlob (address + BitVec.ofNat 5 n) :=
  loadGlobals_getElem address count n h

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "var_cexp_load_globals_empty"]
theorem loadGlobals_crepExpVars_emptyW {width : Nat} [NeZero width]
    (address : BitVec 5) (count : Nat) :
    (loadGlobalsW (width := width) address count).flatMap crepExpVarsW = [] :=
  loadGlobals_crepExpVars_empty address count

/-- Exact port of Cake `crepProps$nested_seq_assigned_vars_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:410-415`) over the exact
    `CrepProgHOL` carrier: `assigned_vars (nested_seq (MAP2 Assign ns vs)) = ns`
    when `LENGTH ns = LENGTH vs`. The claim is in `varname = num` keys only, so
    no `mlstring` identifier is inspected. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "nested_seq_assigned_vars_eq"]
theorem crepAssignedVarsHOL_nestedSeq_assign_zipWith {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExpHOL width))
    (h : names.length = values.length) :
    crepAssignedVarsHOL
        (crepNestedSeqHOL
          (names.zipWith (fun name value => CrepProgHOL.assign name value) values)) =
      names := by
  revert values
  induction names with
  | nil =>
      intro values h
      cases values with
      | nil => simp [List.zipWith, crepNestedSeqHOL, crepAssignedVarsHOL]
      | cons value values => simp at h
  | cons name names ih =>
      intro values h
      cases values with
      | nil => simp at h
      | cons value values =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [List.zipWith, crepNestedSeqHOL, crepAssignedVarsHOL, ih values h]

/-- Exact port of Cake `crepProps$nested_seq_assigned_free_vars_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:420-427`) over the exact
    `CrepProgHOL` carrier: `assigned_free_vars (nested_seq (MAP2 Assign ns vs)) = ns`
    when `LENGTH ns = LENGTH vs`. The claim is in `varname = num` keys only, so
    no `mlstring` identifier is inspected. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "nested_seq_assigned_free_vars_eq"]
theorem crepAssignedFreeVarsHOL_nestedSeq_assign_zipWith {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExpHOL width))
    (h : names.length = values.length) :
    crepAssignedFreeVarsHOL
        (crepNestedSeqHOL
          (names.zipWith (fun name value => CrepProgHOL.assign name value) values)) =
      names := by
  revert values
  induction names with
  | nil =>
      intro values h
      cases values with
      | nil => simp [List.zipWith, crepNestedSeqHOL, crepAssignedFreeVarsHOL]
      | cons value values => simp at h
  | cons name names ih =>
      intro values h
      cases values with
      | nil => simp at h
      | cons value values =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          simp [List.zipWith, crepNestedSeqHOL, crepAssignedFreeVarsHOL, ih values h]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_vars_nested_decs_append"]
theorem crepAssignedVarsHOL_nestedDecs_append {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExpHOL width)) (body : CrepProgHOL width)
    (h : names.length = values.length) :
    crepAssignedVarsHOL (nestedDecsHOL names values body) =
      names ++ crepAssignedVarsHOL body := by
  induction names generalizing values with
  | nil =>
      cases values with
      | nil => simp [nestedDecsHOL]
      | cons value values => simp at h
  | cons name names ih =>
      cases values with
      | nil => simp at h
      | cons value values =>
          simp only [List.length_cons] at h
          simp [nestedDecsHOL, crepAssignedVarsHOL, ih values (by omega)]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_free_vars_nested_decs_append"]
theorem crepAssignedFreeVarsHOL_nestedDecs_append {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExpHOL width)) (body : CrepProgHOL width)
    (h : names.length = values.length) :
    crepAssignedFreeVarsHOL (nestedDecsHOL names values body) =
      (crepAssignedFreeVarsHOL body).filter
        (fun candidate => decide (candidate ∉ names)) := by
  induction names generalizing values with
  | nil =>
      cases values with
      | nil =>
          simp only [nestedDecsHOL, List.not_mem_nil]
          symm
          exact List.filter_eq_self.mpr (fun _ _ => rfl)
      | cons value values => simp at h
  | cons name names ih =>
      cases values with
      | nil => simp at h
      | cons value values =>
          simp only [List.length_cons] at h
          rw [nestedDecsHOL, crepAssignedFreeVarsHOL, ih values (by omega), List.filter_filter]
          congr 1
          funext candidate
          by_cases hc : candidate = name
          · subst hc
            simp
          · simp [hc, List.mem_cons, bne_iff_ne]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_vars_seq_store_empty"]
theorem crepAssignedVarsHOL_nestedSeq_storesHOL {width : Nat} [NeZero width]
    (values : List (CrepExpHOL width)) (address : CrepExpHOL width) (offset : BitVec width) :
    crepAssignedVarsHOL (crepNestedSeqHOL (storesHOL address values offset)) = [] := by
  induction values generalizing offset with
  | nil => simp [storesHOL, crepNestedSeqHOL, crepAssignedVarsHOL]
  | cons value values ih =>
      simp [storesHOL, crepNestedSeqHOL, crepAssignedVarsHOL, ih]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_free_vars_seq_store_empty"]
theorem crepAssignedFreeVarsHOL_nestedSeq_storesHOL {width : Nat} [NeZero width]
    (values : List (CrepExpHOL width)) (address : CrepExpHOL width) (offset : BitVec width) :
    crepAssignedFreeVarsHOL (crepNestedSeqHOL (storesHOL address values offset)) = [] := by
  induction values generalizing offset with
  | nil => simp [storesHOL, crepNestedSeqHOL, crepAssignedFreeVarsHOL]
  | cons value values ih =>
      simp [storesHOL, crepNestedSeqHOL, crepAssignedFreeVarsHOL, ih]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_vars_store_globals_empty"]
theorem crepAssignedVarsHOL_nestedSeq_storeGlobalsHOL {width : Nat} [NeZero width]
    (values : List (CrepExpHOL width)) (address : BitVec 5) :
    crepAssignedVarsHOL (crepNestedSeqHOL (storeGlobalsHOL address values)) = [] := by
  induction values generalizing address with
  | nil => simp [storeGlobalsHOL, crepNestedSeqHOL, crepAssignedVarsHOL]
  | cons value values ih =>
      simp [storeGlobalsHOL, crepNestedSeqHOL, crepAssignedVarsHOL, ih]

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "assigned_free_vars_store_globals_empty"]
theorem crepAssignedFreeVarsHOL_nestedSeq_storeGlobalsHOL {width : Nat} [NeZero width]
    (values : List (CrepExpHOL width)) (address : BitVec 5) :
    crepAssignedFreeVarsHOL (crepNestedSeqHOL (storeGlobalsHOL address values)) = [] := by
  induction values generalizing address with
  | nil => simp [storeGlobalsHOL, crepNestedSeqHOL, crepAssignedFreeVarsHOL]
  | cons value values ih =>
      simp [storeGlobalsHOL, crepNestedSeqHOL, crepAssignedFreeVarsHOL, ih]

theorem crepAssignedVars_nestedDecs_appendW {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExp (BitVec width)))
    (body : CrepProg (BitVec width)) (h : names.length = values.length) :
    crepAssignedVarsW (nestedDecsW names values body) = names ++ crepAssignedVarsW body :=
  crepAssignedVars_nestedDecs_append names values body h

theorem crepAssignedFreeVars_nestedDecs_appendW {width : Nat} [NeZero width]
    (names : List Nat) (values : List (CrepExp (BitVec width)))
    (body : CrepProg (BitVec width)) (h : names.length = values.length) :
    crepAssignedFreeVarsW (nestedDecsW names values body) =
      (crepAssignedFreeVarsW body).filter (fun candidate => decide (candidate ∉ names)) :=
  crepAssignedFreeVars_nestedDecs_append names values body h

theorem crepAssignedVars_nestedSeq_storesW {width : Nat} [NeZero width]
    (address : CrepExp (BitVec width)) (values : List (CrepExp (BitVec width)))
    (offset : BitVec width) :
    crepAssignedVarsW (crepNestedSeqW (storesW address values offset)) = [] := by
  rw [storesW_eq_stores]
  exact crepAssignedVars_nestedSeq_stores address values offset (BitVec.ofNat width (width / 8))

theorem crepAssignedFreeVars_nestedSeq_storesW {width : Nat} [NeZero width]
    (address : CrepExp (BitVec width)) (values : List (CrepExp (BitVec width)))
    (offset : BitVec width) :
    crepAssignedFreeVarsW (crepNestedSeqW (storesW address values offset)) = [] := by
  rw [storesW_eq_stores]
  exact crepAssignedFreeVars_nestedSeq_stores address values offset (BitVec.ofNat width (width / 8))

@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "var_exp_load_shape"]
theorem crepExpVars_of_mem_loadShapeW {width : Nat} [NeZero width]
    (count : Nat) (address : BitVec width) (value n : CrepExp (BitVec width))
    (h : n ∈ loadShapeBytes address count value) : crepExpVars n = crepExpVars value := by
  rw [← loadShape_eq_loadShapeBytes_of_stride_eq address CrepBytesInWord.bytesInWord count value
    rfl] at h
  exact crepExpVars_of_mem_loadShape address CrepBytesInWord.bytesInWord count value n h

/-- Exact-carrier port of HOL `crepProps$var_exp_load_shape`
    (`cakeml/pancake/semantics/crepPropsScript.sml:215-221`) over the exact
    `CrepExpHOL` carrier: every expression generated by the fixed-stride loader
    has the same `var_cexp` as the address expression it loads from. The typed
    capture `var_exp_load_shape_typed`
    (`scripts/hol-probes/crep_props_typed_probe.out`) gives
    `∀(i :num) (a :α word) (e :α crepLang$exp) (n :α crepLang$exp).
      MEM n (load_shape a i e) ⇒ var_cexp n = var_cexp e`, so the binders are
    count, address, value, expression in that order and the ONE membership
    premise stays a single hypothesis. `load_shape` is the tagged
    `loadShapeBytesHOLW` (the exact compiler's loader), `MEM` is `∈` and
    `var_cexp` is the tagged `crepExpVarsHOL`; the positive type-indexed word
    translation is recorded by the word qualifier. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "var_exp_load_shape"
  (words_as_type_indexed_bitvec)]
theorem crepExpVarsHOL_of_mem_loadShapeBytesHOLW {width : Nat} [NeZero width]
    (count : Nat) (address : BitVec width) (value expression : CrepExpHOL width)
    (h : expression ∈ loadShapeBytesHOLW address count value) :
    crepExpVarsHOL expression = crepExpVarsHOL value := by
  induction count generalizing address with
  | zero => simp [loadShapeBytesHOLW] at h
  | succ count ih =>
      simp only [loadShapeBytesHOLW] at h
      split at h
      · rename_i hzero
        simp only [List.mem_cons] at h
        rcases h with hloaded | htail
        · rw [hloaded]
          simp only [crepExpVarsHOL]
        · exact ih _ htail
      · rename_i hnonzero
        simp only [List.mem_cons] at h
        rcases h with hloaded | htail
        · rw [hloaded]
          simp only [crepExpVarsHOL, crepExpVarsHOLList]
          simp
        · exact ih _ htail

/-- Exact port of Cake `crepProps$exps_of_def`
    (`cakeml/pancake/semantics/crepPropsScript.sml:1282-1299`) over the exact
    `CrepProgHOL`/`CrepExpHOL` carriers. Collects the expressions that occur
    directly in a Crepe program: the `Dec` value, both `Seq` sides, the `If`
    condition and branches, the `While` condition and body, the `Call`
    arguments plus the handler body when present, both store operands, the
    `StoreGlob` value, the `Return` values, the `Assign` value and the
    `ShMem` address; every other constructor contributes nothing. The `Call`
    function name is an `MlString` in both carriers and is ignored by HOL, so
    there is no name-carrier mismatch. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "exps_of_def"]
def crepExpsOfHOL {width : Nat} [NeZero width] : CrepProgHOL width → List (CrepExpHOL width)
  | .dec _ value body => value :: crepExpsOfHOL body
  | .seq first second => crepExpsOfHOL first ++ crepExpsOfHOL second
  | .ite condition thenBranch elseBranch =>
      condition :: (crepExpsOfHOL thenBranch ++ crepExpsOfHOL elseBranch)
  | .while condition body => condition :: crepExpsOfHOL body
  | .call none _ args => args
  | .call (some (_, none)) _ args => args
  | .call (some (_, some (_, handler))) _ args => args ++ crepExpsOfHOL handler
  | .store address value => [address, value]
  | .store32 address value => [address, value]
  | .storeByte address value => [address, value]
  | .storeGlob _ value => [value]
  | .return values => values
  | .assign _ value => [value]
  | .shMem _ _ address => [address]
  | _ => []
termination_by program => sizeOf program
decreasing_by
  all_goals decreasing_trivial

/-! ### Exact finite-support `crepProps` state facts

These restate the Cake `crepPropsScript.sml` whole-state facts over the reviewed
exact `CrepSemHOLState` carrier, whose `locals`/`globals`/`code` fields are the
finite-support `HolFiniteMapExact` translation of HOL's `|->` maps (the carrier
is imported from the `crepSem` counterpart, like the other crepSem helpers).
The `fmap_as_finite_support` qualifier requires a same-module canonical witness,
provided immediately below. -/

namespace CrepPropsFiniteSupport

/-- Canonical same-module witness for the `fmap_as_finite_support` qualifier used
by the tagged `crepProps` state facts in this module. The finite-map fields of
`CrepSemHOLState` are invertibly related to the broad function-backed
`CrepSemBroadState`; the proof is the imported canonical witness. -/
theorem holFmapAsFiniteSupportWitness {width : Nat} [NeZero width] {σ : Type} :
    (∀ (state : CrepSemBroadState width σ) (h : state.FiniteSupport),
        (CrepSemBroadState.ofBroad state h).toBroad = state) ∧
    (∀ state : CrepSemHOLState width σ,
        CrepSemBroadState.ofBroad state.toBroad state.toBroad_finiteSupport = state) :=
  CrepSemHOLState.holFmapAsFiniteSupportWitness

/-- Same-module canonical roundtrip witness for the exact Crep state carrier,
    required by the multi-carrier `fmap_as_finite_support_relation` qualifier on
    `eval_exps_not_load_global_eq`. -/
theorem holFmapAsFiniteSupportRelationWitness_CrepSemHOLState
    {width : Nat} [NeZero width] {σ : Type} (state : CrepSemHOLState width σ) :
    CrepSemBroadState.ofBroad state.toBroad state.toBroad_finiteSupport = state :=
  CrepSemBroadState.ofBroad_toBroad state

end CrepPropsFiniteSupport

/-- Exact port of HOL `lookup_locals_eq_map_vars`
    (`cakeml/pancake/semantics/crepPropsScript.sml:17-27`): mapping the local
    lookup over a list of variable names equals mapping the exact expression
    evaluator over the corresponding `Var` expressions.  HOL's
    `OPT_MMAP (FLOOKUP t.locals) ns` is Lean's `List.mapM t.locals.lookup` and
    `OPT_MMAP (eval t) (MAP Var ns)` is `List.mapM (evalCrepSemHOLExp t)` over
    `CrepExpHOL.var`; `eval`'s `Var` clause is exactly `.locals.lookup`, so no
    side condition beyond the exact carrier is needed (the `DecidablePred`
    argument is the evaluator encoding).  `CrepSemHOLState width σ` is the
    type-indexed-word crepSem state carrier whose `locals`/`globals`/`code` are
    HOL `|->` fields, hence the combined `fmap_as_finite_support`/words
    qualifiers; the same-module forwarding witness is
    `holFmapAsFiniteSupportWitness` above. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "lookup_locals_eq_map_vars"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem lookupLocalsEqMapVarsHOL {width : Nat} [NeZero width] {σ : Type}
    (ns : List Nat) (t : CrepSemHOLState width σ) [DecidablePred t.memaddrs] :
    ns.mapM t.locals.lookup =
      (ns.map (fun name => CrepExpHOL.var (width := width) name)).mapM
        (evalCrepSemHOLExp t) := by
  induction ns with
  | nil => rfl
  | cons name ns ih => simp [List.mapM_cons, evalCrepSemHOLExp, ih]

/-- Exact HOL `dec_clock_simp` (`crepPropsScript.sml:267-278`) over the exact
finite-support `CrepSemHOLState` carrier: the ten field equations, with HOL
`sh_memaddrs`/`be`/`base_addr`/`top_addr` rendered as `shMemaddrs`/`be`/
`baseAddr`/`topAddr`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "dec_clock_simp"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem decClockCrepSemHOL_simp {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) :
    (decClockCrepSemHOL s).locals = s.locals ∧
      (decClockCrepSemHOL s).globals = s.globals ∧
      (decClockCrepSemHOL s).code = s.code ∧
      (decClockCrepSemHOL s).memory = s.memory ∧
      (decClockCrepSemHOL s).memaddrs = s.memaddrs ∧
      (decClockCrepSemHOL s).shMemaddrs = s.shMemaddrs ∧
      (decClockCrepSemHOL s).be = s.be ∧
      (decClockCrepSemHOL s).ffi = s.ffi ∧
      (decClockCrepSemHOL s).baseAddr = s.baseAddr ∧
      (decClockCrepSemHOL s).topAddr = s.topAddr := by
  simp [decClockCrepSemHOL]

/-- Exact HOL `empty_locals_simp` (`crepPropsScript.sml:282-294`) over the exact
finite-support `CrepSemHOLState` carrier: clearing `locals` to `FEMPTY` preserves
the other nine fields. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "empty_locals_simp"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem emptyLocalsCrepSemHOL_simp {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) :
    (CrepSemHOLState.emptyLocals s).globals = s.globals ∧
      (CrepSemHOLState.emptyLocals s).code = s.code ∧
      (CrepSemHOLState.emptyLocals s).memory = s.memory ∧
      (CrepSemHOLState.emptyLocals s).memaddrs = s.memaddrs ∧
      (CrepSemHOLState.emptyLocals s).shMemaddrs = s.shMemaddrs ∧
      (CrepSemHOLState.emptyLocals s).clock = s.clock ∧
      (CrepSemHOLState.emptyLocals s).be = s.be ∧
      (CrepSemHOLState.emptyLocals s).ffi = s.ffi ∧
      (CrepSemHOLState.emptyLocals s).baseAddr = s.baseAddr ∧
      (CrepSemHOLState.emptyLocals s).topAddr = s.topAddr := by
  simp [CrepSemHOLState.emptyLocals]

/-- Exact HOL `FLOOKUP_set_globals` (`crepPropsScript.sml:297-301`) over the exact
finite-support `CrepSemHOLState` carrier: setting a global leaves the `locals`
finite map unchanged. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "FLOOKUP_set_globals"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem flookupSetGlobalsCrepSemHOL_locals {width : Nat} [NeZero width] {σ : Type}
    (key : BitVec 5) (value : HolWordLab width) (s : CrepSemHOLState width σ)
    (name : Nat) :
    (CrepSemHOLState.setGlobals key value s).locals.lookup name =
      s.locals.lookup name := by
  simp [CrepSemHOLState.setGlobals]

/-- Exact port of HOL `sh_mem_load_FLOOKUP_locals`
    (`crepPropsScript.sml:303-310`) over the exact finite-support
    `CrepSemHOLState` carrier and the exact `crepShMemLoadExactHOL` port of
    `sh_mem_load`: whenever a shared-memory load returns a non-terminal result
    (`NONE`, `SOME (Continue k)`, or `SOME (Break k)`), it leaves the lookup of
    any local distinct from the loaded name unchanged. HOL's `v`/`n` are the
    `Nat` local names `name`/`key`, and the free HOL `k` is the universally
    quantified `label`. HOL's `'a word` addresses are the type-indexed
    `BitVec width` with the `[NeZero width]` discharge, recorded by the combined
    `(fmap_as_finite_support := [locals, globals, code])`
    `(words_as_type_indexed_bitvec)` qualifiers; the same-module forwarding
    witness is `holFmapAsFiniteSupportWitness` above. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "sh_mem_load_FLOOKUP_locals"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepShMemLoadHOL_flookup_locals {width : Nat} [NeZero width] {σ : Type}
    (name : Nat) (address : BitVec width) (nb : Nat)
    (state : CrepSemHOLState width σ) [DecidablePred state.shMemaddrs]
    (res : Option (CrepResultHOLExact width)) (target : CrepSemHOLState width σ)
    (key : Nat) (label : Nat)
    (hstep : crepShMemLoadExactHOL name address nb state = (res, target))
    (hne : key ≠ name)
    (hres : res = none ∨ res = some (.continue label) ∨ res = some (.break label)) :
    target.locals.lookup key = state.locals.lookup key := by
  unfold crepShMemLoadExactHOL at hstep
  repeat' split at hstep
  all_goals
    rcases hstep with ⟨rfl, rfl⟩
  all_goals
    try simp_all
  all_goals
    simp_all [CrepSemHOLState.setVar, FUPDATE_HOL]

/-- Exact port of HOL `sh_mem_store_FLOOKUP_locals`
    (`crepPropsScript.sml:312-317`) over the exact finite-support
    `CrepSemHOLState` carrier and the exact `crepShMemStoreExactHOL` port of
    `sh_mem_store`: a shared-memory store never changes any local lookup
    (`FLOOKUP t.locals n = FLOOKUP s.locals n`, with no side condition). HOL's
    `v`/`n` are the `Nat` local names `name`/`key`. HOL's `'a word` addresses are
    the type-indexed `BitVec width` with the `[NeZero width]` discharge, recorded
    by the combined `(fmap_as_finite_support := [locals, globals, code])`
    `(words_as_type_indexed_bitvec)` qualifiers; the same-module forwarding
    witness is `holFmapAsFiniteSupportWitness` above. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "sh_mem_store_FLOOKUP_locals"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepShMemStoreHOL_flookup_locals {width : Nat} [NeZero width] {σ : Type}
    (name : Nat) (address : BitVec width) (nb : Nat)
    (state : CrepSemHOLState width σ) [DecidablePred state.shMemaddrs]
    (res : Option (CrepResultHOLExact width)) (target : CrepSemHOLState width σ)
    (key : Nat)
    (hstep : crepShMemStoreExactHOL name address nb state = (res, target)) :
    target.locals.lookup key = state.locals.lookup key := by
  unfold crepShMemStoreExactHOL at hstep
  repeat' split at hstep
  all_goals
    rcases hstep with ⟨rfl, rfl⟩
  all_goals
    rfl

/-- Exact port of HOL `set_mem_op_FLOOKUP_locals`
    (`crepPropsScript.sml:319-330`) over the exact finite-support
    `CrepSemHOLState` carrier and the exact `crepShMemOpExactHOL` port of
    `sh_mem_op`: a shared-memory operation at a name distinct from the queried
    local, with a `NONE`/`Continue`/`Break` result, leaves that local lookup
    unchanged.  HOL's `op r ad s` are `operator name address state`; the
    binders follow HOL's captured free-variable order
    `k,n,t,res,s,ad,r,op` (label `set_mem_op_FLOOKUP_locals_vars`).  HOL's
    `'a word` addresses are the type-indexed `BitVec width` with the
    `[NeZero width]` discharge, recorded by the combined
    `(fmap_as_finite_support := [locals, globals, code])`
    `(words_as_type_indexed_bitvec)` qualifiers; the same-module forwarding
    witness is `holFmapAsFiniteSupportWitness` above. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "set_mem_op_FLOOKUP_locals"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepShMemOpHOL_flookup_locals {width : Nat} [NeZero width] {σ : Type}
    (label : Nat) (key : Nat) (target : CrepSemHOLState width σ)
    (res : Option (CrepResultHOLExact width)) (state : CrepSemHOLState width σ)
    [DecidablePred state.shMemaddrs] (address : BitVec width) (name : Nat)
    (operator : WordMemOp)
    (hstep : crepShMemOpExactHOL operator name address state = (res, target))
    (hne : name ≠ key)
    (hres : res = none ∨ res = some (.continue label) ∨ res = some (.break label)) :
    target.locals.lookup key = state.locals.lookup key := by
  unfold crepShMemOpExactHOL at hstep
  cases operator with
  | load =>
      exact crepShMemLoadHOL_flookup_locals name address 0 state res target key label
        hstep (Ne.symm hne) hres
  | store =>
      exact crepShMemStoreHOL_flookup_locals name address 0 state res target key hstep
  | load8 =>
      exact crepShMemLoadHOL_flookup_locals name address 1 state res target key label
        hstep (Ne.symm hne) hres
  | store8 =>
      exact crepShMemStoreHOL_flookup_locals name address 1 state res target key hstep
  | load16 =>
      exact crepShMemLoadHOL_flookup_locals name address 2 state res target key label
        hstep (Ne.symm hne) hres
  | store16 =>
      exact crepShMemStoreHOL_flookup_locals name address 2 state res target key hstep
  | load32 =>
      exact crepShMemLoadHOL_flookup_locals name address 4 state res target key label
        hstep (Ne.symm hne) hres
  | store32 =>
      exact crepShMemStoreHOL_flookup_locals name address 4 state res target key hstep

/-- Exact port of HOL `load_glob_not_mem_load`
    (`crepPropsScript.sml:688-695`): a global load absent from an expression's
    expression list stays absent from every expression produced by
    `load_shape`.  The typed capture gives `∀(i :num) (a :α word)
    (h :α crepLang$exp) (ad :word5). ¬MEM (LoadGlob ad :α crepLang$exp)
    (exps h) ⇒ ¬MEM (LoadGlob ad :α crepLang$exp) (FLAT (MAP (exps :α
    crepLang$exp -> α crepLang$exp list) (load_shape a i h)))`.  `load_shape` is
    `loadShapeBytesHOLW`, `exps` is the tagged `crepExpsHOL`, `FLAT (MAP ...)`
    is `(·.map ·).flatten`, and HOL's fixed `word5` global-load index is
    `BitVec 5`; the type-indexed `'a word` address is `BitVec width` under
    `[NeZero width]`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "load_glob_not_mem_load"
  (words_as_type_indexed_bitvec)]
theorem loadGlobNotMemLoadHOL {width : Nat} [NeZero width]
    (i : Nat) (address : BitVec width) (expression : CrepExpHOL width)
    (ad : BitVec 5)
    (hnot : CrepExpHOL.loadGlob ad ∉ crepExpsHOL expression) :
    CrepExpHOL.loadGlob ad ∉
      ((loadShapeBytesHOLW address i expression).map crepExpsHOL).flatten := by
  induction i generalizing address with
  | zero => simp [loadShapeBytesHOLW]
  | succ i ih =>
      rw [loadShapeBytesHOLW]
      simp only [List.map_cons, List.flatten_cons, List.mem_append, not_or]
      refine ⟨?_, ih _⟩
      split
      · rename_i hz
        simpa [crepExpsHOL] using hnot
      · rename_i hz
        simp [crepExpsHOL, hnot]

private theorem evalCrepSemHOLExp_globals_eq_of_not_loadGlob
    {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) (g : HolFiniteMapExact (BitVec 5) (HolWordLab width)) :
    ∀ (e : CrepExpHOL width),
      (∀ ad : BitVec 5, CrepExpHOL.loadGlob ad ∉ crepExpsHOL e) →
      evalCrepSemHOLExp { s with globals := g } e = evalCrepSemHOLExp s e := by
  intro e hnot
  fun_induction evalCrepSemHOLExp s e with
  | case1 value => simp [evalCrepSemHOLExp]
  | case2 name => simp [evalCrepSemHOLExp]
  | case3 address ih =>
      have hnotAddress : ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL address := by
        intro ad hmem
        exact hnot ad (by simpa [crepExpsHOL] using hmem)
      simp only [evalCrepSemHOLExp]
      rw [ih hnotAddress]
  | case4 address ih =>
      have hnotAddress : ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL address := by
        intro ad hmem
        exact hnot ad (by simpa [crepExpsHOL] using hmem)
      simp only [evalCrepSemHOLExp]
      rw [ih hnotAddress]
  | case5 address ih =>
      have hnotAddress : ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL address := by
        intro ad hmem
        exact hnot ad (by simpa [crepExpsHOL] using hmem)
      simp only [evalCrepSemHOLExp]
      rw [ih hnotAddress]
  | case6 address =>
      exfalso
      exact hnot address (by simp [crepExpsHOL])
  | case7 _ args ih | case8 _ args ih =>
      have hnotArgs : ∀ e ∈ args, ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL e := by
        intro e he ad hmem
        exact hnot ad (by
          simp only [crepExpsHOL]
          exact List.mem_flatten.mpr
            ⟨crepExpsHOL e, List.mem_map.mpr ⟨e, he, rfl⟩, hmem⟩)
      simp only [evalCrepSemHOLExp]
      rw [optMmapCongHOL args args _ _ rfl (fun e he => ih e he (hnotArgs e he))]
  | case9 _ left right ihLeft ihRight | case10 _ left right ihLeft ihRight =>
      have hnotLeft : ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL left := by
        intro ad hmem
        exact hnot ad (by simp [crepExpsHOL, hmem])
      have hnotRight : ∀ ad, CrepExpHOL.loadGlob ad ∉ crepExpsHOL right := by
        intro ad hmem
        exact hnot ad (by simp [crepExpsHOL, hmem])
      simp only [evalCrepSemHOLExp]
      rw [ihLeft hnotLeft, ihRight hnotRight]
  | case11 => simp [evalCrepSemHOLExp]
  | case12 => simp [evalCrepSemHOLExp]

/-- Exact port of HOL `eval_exps_not_load_global_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:636-686`): a successful
    expression evaluation whose expression list contains no `LoadGlob` keeps
    the same result after replacing the state globals finite map. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "eval_exps_not_load_global_eq"
  (fmap_as_finite_support_relation :=
    [CrepSemHOLState.locals, CrepSemHOLState.globals, CrepSemHOLState.code, g])
  (words_as_type_indexed_bitvec)]
theorem evalExpsNotLoadGlobalEqHOL {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) (e : CrepExpHOL width) (v : HolWordLab width)
    (g : HolFiniteMapExact (BitVec 5) (HolWordLab width)) :
    evalCrepSemHOLExp s e = some v ∧
      (∀ ad : BitVec 5, CrepExpHOL.loadGlob ad ∉ crepExpsHOL e) →
    evalCrepSemHOLExp { s with globals := g } e = some v := by
  intro ⟨heval, hnot⟩
  rw [evalCrepSemHOLExp_globals_eq_of_not_loadGlob s g e hnot, heval]

/-- Exact port of HOL `eval_upd_clock_eq` (`crepPropsScript.sml:858-872`):
the exact `crepSem$eval` expression evaluator never reads the state `clock`
field, so replacing it is invisible. Quantifier order follows HOL's `t, e, ck`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "eval_upd_clock_eq"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evalCrepSemHOLExp_upd_clock_eq {width : Nat} [NeZero width] {σ : Type}
    (state : CrepSemHOLState width σ)
    (expression : CrepExpHOL width) (clock : Nat) :
    evalCrepSemHOLExp { state with clock := clock } expression =
      evalCrepSemHOLExp state expression := by
  fun_induction evalCrepSemHOLExp state expression with
  | case7 _ args ih | case8 _ args ih =>
      simp only [evalCrepSemHOLExp]
      rw [optMmapCongHOL args args _ _ rfl ih]
  | _ => simp_all [evalCrepSemHOLExp]

/-- Flapjack-specific equality helper for exact Crep expression evaluation.
An update of a local absent from `var_cexp` does not change the `eval_def`
result. This stronger equality statement is support for the successful-result
HOL theorem below, and is not a separate HOL declaration. -/
theorem evalCrepSemHOLExp_updateLocals_eq_of_not_vars {width : Nat} [NeZero width]
    {σ : Type} (state : CrepSemHOLState width σ)
    (expression : CrepExpHOL width) (name : Nat) (word : HolWordLab width)
    (hfresh : name ∉ crepExpVarsHOL expression) :
    evalCrepSemHOLExp { state with locals := state.locals.updateEq (name, word) }
        expression = evalCrepSemHOLExp state expression := by
  fun_induction evalCrepSemHOLExp state expression with
  | case2 variableName =>
      have hne : variableName ≠ name := Ne.symm (by simpa [crepExpVarsHOL] using hfresh)
      simp [evalCrepSemHOLExp, HolFiniteMapExact.updateEq, FUPDATE_HOL, hne]
  | case7 _ args ih | case8 _ args ih =>
      have hargs : ∀ e ∈ args, name ∉ crepExpVarsHOL e := by
        intro e he hvar
        apply hfresh
        rw [crepExpVarsHOL, crepExpVarsHOLList_eq_flatMap]
        exact List.mem_flatMap.mpr ⟨e, he, hvar⟩
      simp only [evalCrepSemHOLExp]
      rw [optMmapCongHOL args args _ _ rfl (fun e he => ih e he (hargs e he))]
  | _ => simp_all [evalCrepSemHOLExp, crepExpVarsHOL]

/-- Flapjack-only finite-list extension of the exact `var_cexp` noninterference
helper above. A list of HOL-equality local updates whose keys are all absent
from an expression leaves its exact evaluator result unchanged. There is no
separate HOL declaration for this list helper; it supports the induction in
`eval_nested_assign_distinct_eq`. -/
noncomputable def evalCrepSemHOLExpWithMemDec {width : Nat} [NeZero width] {σ : Type}
    (state : CrepSemHOLState width σ)
    (memDec : (address : BitVec width) → Decidable (state.memaddrs address))
    (expression : CrepExpHOL width) : Option (HolWordLab width) := by
  let _ := memDec
  exact evalCrepSemHOLExp state expression

theorem evalCrepSemHOLExpWithMemDec_updateLocals_eq_of_not_vars
    {width : Nat} [NeZero width]
    {σ : Type} (state : CrepSemHOLState width σ)
    (memDec : (address : BitVec width) → Decidable (state.memaddrs address))
    (expression : CrepExpHOL width) (name : Nat) (word : HolWordLab width)
    (hfresh : name ∉ crepExpVarsHOL expression) :
    evalCrepSemHOLExpWithMemDec { state with locals := state.locals.updateEq (name, word) }
        memDec expression = evalCrepSemHOLExpWithMemDec state memDec expression := by
  change evalCrepSemHOLExp
      { state with locals := state.locals.updateEq (name, word) } expression =
    evalCrepSemHOLExp state expression
  exact evalCrepSemHOLExp_updateLocals_eq_of_not_vars
    state expression name word hfresh

theorem evalCrepSemHOLExp_updateLocalsList_eq_of_not_vars {width : Nat} [NeZero width]
    {σ : Type} (state : CrepSemHOLState width σ)
    (memDec : (address : BitVec width) → Decidable (state.memaddrs address))
    (expression : CrepExpHOL width) (entries : List (Nat × HolWordLab width))
    (hfresh : ∀ entry, entry ∈ entries → entry.1 ∉ crepExpVarsHOL expression) :
    evalCrepSemHOLExpWithMemDec
        { state with locals := state.locals.updateListEq entries } memDec expression =
      evalCrepSemHOLExpWithMemDec state memDec expression := by
  induction entries generalizing state with
  | nil => rfl
  | cons entry entries ih =>
      have hfreshHead : entry.1 ∉ crepExpVarsHOL expression :=
        hfresh entry (by simp)
      have hfreshTail : ∀ item, item ∈ entries →
          item.1 ∉ crepExpVarsHOL expression := by
        intro item hmem
        exact hfresh item (by simp [hmem])
      let updated : CrepSemHOLState width σ :=
        { state with locals := state.locals.updateEq entry }
      have htail := ih updated memDec hfreshTail
      have hhead := evalCrepSemHOLExpWithMemDec_updateLocals_eq_of_not_vars
        state memDec expression entry.1 entry.2 hfreshHead
      have hstate :
          ({ state with locals := state.locals.updateListEq (entry :: entries) } :
            CrepSemHOLState width σ) =
          { updated with locals := updated.locals.updateListEq entries } := by
        cases state
        simp [updated, HolFiniteMapExact.updateListEq,
          HolFiniteMapExact.updateEq, FUPDATE_LIST_HOL_cons]
      cases hstate
      exact htail.trans hhead

/-- Exact port of HOL `crepProps$update_locals_not_vars_eval_eq`
(`crepPropsScript.sml:115-130`): under successful exact Crep expression
evaluation and absence of the assigned local from `var_cexp`, replacing that
local preserves the result. The finite-map qualifier records the exact
`CrepSemHOLState` locals/globals/code carriers. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "update_locals_not_vars_eval_eq"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem updateLocalsNotVarsEvalEqCrepHOL {width : Nat} [NeZero width] {σ : Type}
    (state : CrepSemHOLState width σ)
    (expression : CrepExpHOL width) (value : HolWordLab width)
    (name : Nat) (word : HolWordLab width)
    (hfresh : name ∉ crepExpVarsHOL expression)
    (heval : evalCrepSemHOLExp state expression = some value) :
    evalCrepSemHOLExp { state with locals := state.locals.updateEq (name, word) }
        expression = some value := by
  rw [evalCrepSemHOLExp_updateLocals_eq_of_not_vars state expression name word hfresh, heval]

/-- Exact port of the public HOL `crepProps$update_locals_not_vars_eval_eq'`
(`crepPropsScript.sml:194-200`; a `[local]` namesake at `:131` is the
result-carrying helper): `~MEM n (var_cexp e) ==>
eval (s with locals := s.locals |+ (n,w)) e = eval s e`.  HOL's binder list
`∀s e v n w` includes a `v` that occurs nowhere in the statement, so HOL
generalizes its type to a fresh type variable; it is retained, in HOL order,
as `(_v : α)` over an implicit `{α : Type}`.  `|+` is `updateEq` on the
finite-support locals.
The line qualifier disambiguates the two HOL declarations of this name. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "update_locals_not_vars_eval_eq'" 194
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem updateLocalsNotVarsEvalEq'CrepHOL {width : Nat} [NeZero width] {σ : Type} {α : Type}
    (state : CrepSemHOLState width σ) (expression : CrepExpHOL width) (_v : α)
    (name : Nat) (word : HolWordLab width)
    (hfresh : name ∉ crepExpVarsHOL expression) :
    evalCrepSemHOLExp { state with locals := state.locals.updateEq (name, word) }
        expression = evalCrepSemHOLExp state expression :=
  evalCrepSemHOLExp_updateLocals_eq_of_not_vars state expression name word hfresh

/-- Exact port of HOL `flookup_res_var_diff_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:249-255`):
    `n <> m ==> FLOOKUP (res_var l (m, v)) n = FLOOKUP l n`.
    HOL `res_var` is rendered as the reviewed `HolFiniteMapExact.resVarEq`
    (`res_var_def`), `FLOOKUP` as the finite-support `.lookup`, and the
    quantified finite map `l` is recorded as a bare finite-support parameter.
    `DecidableEq α` is Lean's encoding of HOL `=`, so the statement is
    polymorphic in the key type exactly as in HOL. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_diff_eq"
  (fmap_as_finite_support_relation := [l])]
theorem flookupResVarDiffEqHOL [DecidableEq α] (l : HolFiniteMapExact α β)
    (m n : α) (v : Option β) (hne : n ≠ m) :
    (HolFiniteMapExact.resVarEq l (m, v)).lookup n = l.lookup n := by
  cases v with
  | none =>
    simp only [HolFiniteMapExact.lookup_resVarEq_none]
    rw [show FDOMSUB_HOL l.lookup m n = FLOOKUP (FDOMSUB_HOL l.lookup m) n from rfl]
    rw [FLOOKUP_FDOMSUB_HOL]
    simp [FLOOKUP, if_neg hne]
  | some value =>
    simp only [HolFiniteMapExact.lookup_resVarEq_some]
    rw [show FUPDATE_HOL l.lookup (m, value) n =
        FLOOKUP (FUPDATE_HOL l.lookup (m, value)) n from rfl]
    rw [FLOOKUP_FUPDATE_HOL]
    simp [FLOOKUP, if_neg hne]

/-- Exact port of HOL `flookup_res_var_thm`
    (`cakeml/pancake/semantics/crepPropsScript.sml:257-263`):
    `FLOOKUP (res_var l (m, v)) n = if n = m then v else FLOOKUP l n`.
    HOL `res_var` is rendered as the reviewed `HolFiniteMapExact.resVarEq`
    (`res_var_def`), `FLOOKUP` as the finite-support `.lookup`, and the
    quantified finite map `l` is recorded as a bare finite-support parameter.
    `DecidableEq α` is Lean's encoding of HOL `=`, so the statement is
    polymorphic in the key type exactly as in HOL. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_thm"
  (fmap_as_finite_support_relation := [l])]
theorem flookupResVarThmHOL [DecidableEq α] (l : HolFiniteMapExact α β)
    (m n : α) (v : Option β) :
    (HolFiniteMapExact.resVarEq l (m, v)).lookup n = if n = m then v else l.lookup n := by
  cases v with
  | none =>
    simp only [HolFiniteMapExact.lookup_resVarEq_none]
    rw [show FDOMSUB_HOL l.lookup m n = FLOOKUP (FDOMSUB_HOL l.lookup m) n from rfl]
    rw [FLOOKUP_FDOMSUB_HOL]
    rfl
  | some value =>
    simp only [HolFiniteMapExact.lookup_resVarEq_some]
    rw [show FUPDATE_HOL l.lookup (m, value) n =
        FLOOKUP (FUPDATE_HOL l.lookup (m, value)) n from rfl]
    rw [FLOOKUP_FUPDATE_HOL]
    rfl

/-- Exact port of HOL `crepProps$res_var_commutes`
    (`cakeml/pancake/semantics/crepPropsScript.sml:234-241`): updating the
    locals map from `lc'` at two distinct names commutes.  The typed capture
    gives `(n :α) ≠ (h :α) ⇒ res_var (res_var (lc :α |-> β)
    (h,FLOOKUP (lc' :α |-> β) h)) (n,FLOOKUP lc' n) = res_var (res_var lc
    (n,FLOOKUP lc' n)) (h,FLOOKUP lc' h)`.  `res_var` is the reviewed
    `HolFiniteMapExact.resVarEq`, `FLOOKUP` is `.lookup`, and both maps are
    bare finite-support entries; the binders follow HOL's captured
    free-variable order `lc',lc,h,n` (label `res_var_commutes_vars`). -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "res_var_commutes"
  (fmap_as_finite_support_relation := [lc', lc])]
theorem resVarCommutesCrepPropsHOL {α β : Type} [DecidableEq α]
    (lc' : HolFiniteMapExact α β) (lc : HolFiniteMapExact α β) (h : α) (n : α)
    (hne : n ≠ h) :
    (HolFiniteMapExact.resVarEq (HolFiniteMapExact.resVarEq lc (h, lc'.lookup h))
        (n, lc'.lookup n)) =
      HolFiniteMapExact.resVarEq (HolFiniteMapExact.resVarEq lc (n, lc'.lookup n))
        (h, lc'.lookup h) := by
  apply HolFiniteMapExact.ext
  funext key
  rw [flookupResVarThmHOL (HolFiniteMapExact.resVarEq lc (h, lc'.lookup h)) n key
      (lc'.lookup n),
    flookupResVarThmHOL lc h key (lc'.lookup h),
    flookupResVarThmHOL (HolFiniteMapExact.resVarEq lc (n, lc'.lookup n)) h key
      (lc'.lookup h),
    flookupResVarThmHOL lc n key (lc'.lookup n)]
  by_cases hkn : key = n
  · subst hkn
    simp [hne]
  · by_cases hkh : key = h
    · subst hkh
      simp [Ne.symm hne]
    · simp [hkn, hkh]

/-- Exact port of HOL `crepProps$flookup_res_var_distinct_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:763-771`): folding `res_var`
    over a list of pairs whose keys omit `x` leaves the lookup at `x`
    unchanged.  The typed capture gives `∀(xs :(α # β option) list) (x :α)
    (fm :α |-> β). ¬MEM x (MAP (FST :α # β option -> α) xs) ⇒
    FLOOKUP (FOLDL (res_var :(α |-> β) -> α # β option -> (α |-> β)) fm xs) x =
    FLOOKUP fm x`.  `res_var` is `HolFiniteMapExact.resVarEq`, `FOLDL` is
    `List.foldl`, and `fm` is a bare finite-support entry. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_distinct_eq"
  (fmap_as_finite_support_relation := [fm])]
theorem flookupResVarDistinctEqHOL {α β : Type} [DecidableEq α]
    (xs : List (α × Option β)) (x : α) (fm : HolFiniteMapExact α β)
    (h : x ∉ xs.map Prod.fst) :
    (xs.foldl HolFiniteMapExact.resVarEq fm).lookup x = fm.lookup x := by
  induction xs generalizing fm with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨k, v⟩ := entry
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.foldl_cons]
      rw [ih (HolFiniteMapExact.resVarEq fm (k, v)) h.2]
      exact flookupResVarDiffEqHOL fm k x v h.1

/-- Exact port of HOL `crepProps$update_locals_not_vars_eval_eq''`
    (`cakeml/pancake/semantics/crepPropsScript.sml:203-211`): replacing the
    `locals` map with one updated at a name outside `var_cexp e` preserves the
    exact evaluation result.  The typed capture gives
    `∀(s :(α, β) state) (e :α crepLang$exp) (v :γ) (n :num)
    (w :α word_lab) (locals :num |-> α word_lab). ¬MEM n (var_cexp e) ⇒
    eval (s with locals := locals⟨n ↦ w⟩) e = eval (s with locals := locals) e`.
    The unused `v` binder keeps HOL's fresh type variable `γ`; `⟨n ↦ w⟩` is
    `updateEq` and the state/expression carriers are the width-indexed exact
    ones. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "update_locals_not_vars_eval_eq''"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem updateLocalsNotVarsEvalEq''CrepHOL {width : Nat} [NeZero width] {σ : Type}
    {γ : Type}
    (state : CrepSemHOLState width σ) (expression : CrepExpHOL width) (_v : γ)
    (name : Nat) (word : HolWordLab width)
    (locals : HolFiniteMapExact Nat (HolWordLab width))
    (hfresh : name ∉ crepExpVarsHOL expression) :
    evalCrepSemHOLExp { state with locals := locals.updateEq (name, word) }
        expression =
      evalCrepSemHOLExp { state with locals := locals } expression := by
  exact updateLocalsNotVarsEvalEq'CrepHOL { state with locals := locals } expression
    _v name word hfresh

/-- Exact HOL `opt_mmap_eval_upd_clock_eq` (`crepPropsScript.sml:875`): mapping
the exact expression evaluator (after a clock update by `clock + state.clock`)
over a list of expressions equals mapping the original evaluator. The
declaration is width-indexed (`BitVec width` under `[NeZero width]`) so it
carries the word-dimension qualifier, and it consumes the full
`CrepSemHOLState` whose `locals`/`globals`/`code` fields are reviewed
`HolFiniteMapExact` maps that `evalCrepSemHOLExp` reads, matching the sibling
`eval_upd_clock_eq` tag, so it carries the finite-map qualifier too. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "opt_mmap_eval_upd_clock_eq"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evalCrepSemHOLExps_upd_clock_eq {width : Nat} [NeZero width] {σ : Type}
    (state : CrepSemHOLState width σ)
    (expressions : List (CrepExpHOL width)) (clock : Nat) :
    expressions.mapM
        (fun e => evalCrepSemHOLExp { state with clock := clock + state.clock } e) =
      expressions.mapM (fun e => evalCrepSemHOLExp state e) :=
  Flapjack.list_mapM_congr _ _ expressions
    (fun e _ => evalCrepSemHOLExp_upd_clock_eq state e (clock + state.clock))

/-! ## FFI event-prefix monotonicity (HOL `crepPropsScript.sml:957`) -/

/-- Exact port of HOL `Theorem evaluate_io_events_mono`
(`cakeml/pancake/semantics/crepPropsScript.sml:957`):
`!exps s1 res s2. evaluate (exps,s1) = (res,s2) ==> s1.ffi.io_events ≼
s2.ffi.io_events`, where `evaluate` is the exact `crepSem$evaluate` port
`evalCrepSemHOLProgExact`, `exps : CrepProgHOL width` is the source program,
`res : CrepResultHOLExact width option` is HOL's `result option` (unused in the
conclusion but fixed by HOL type inference to carry the same word dimension),
`s2 : CrepSemHOLState width σ` is the result state, and HOL's `IS_PREFIX` (`≼`)
is Lean `List.IsPrefix` (`<+:`). The conclusion is HOL's list prefix on the two
states' `ffi.io_events`; `res` is only present so the hypothesis has HOL's exact
shape.

The `locals`/`globals`/`code` `|->` fields of `CrepSemHOLState` are the reviewed
canonical `HolFiniteMapExact` translation (same-module witness
`CrepPropsFiniteSupport.holFmapAsFiniteSupportWitness`), HOL's type-indexed
`'a word` is `BitVec width` under `[NeZero width]`, and `'ffi` is `σ : Type`;
hence the combined `fmap_as_finite_support`/words qualifiers. The proof mirrors
HOL's `recInduct evaluate_ind` + `IS_PREFIX_TRANS`: the shared-memory and
external-call leaves call `call_FFI`, whose returned/final forms keep or extend
the log, every other clause preserves `ffi`, and the recursive clauses compose
the sub-runs through `evalCrepSemHOLProgExact_ioEvents_prefix`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_io_events_mono"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepPropsEvaluateIoEventsMono {width : Nat} [NeZero width] {σ : Type}
    (program : CrepProgHOL width) (state : CrepSemHOLState width σ)
    (result : Option (CrepResultHOLExact width)) (finalState : CrepSemHOLState width σ)
    (heval : evalCrepSemHOLProgExact state program = (result, finalState)) :
    state.ffi.ioEvents <+: finalState.ffi.ioEvents := by
  classical
  have h := evalCrepSemHOLProgExact_ioEvents_prefix state program
  rw [heval] at h
  exact h

private theorem holFiniteMapExact_ext_resVar {α β : Type} {left right : HolFiniteMapExact α β}
    (h : ∀ k, left.lookup k = right.lookup k) : left = right := by
  obtain ⟨l, pl⟩ := left
  obtain ⟨r, pr⟩ := right
  have : l = r := funext h
  subst this
  rfl

private theorem foldl_resVarEq_restore_lookup {α β : Type} [DecidableEq α]
    (lc : HolFiniteMapExact α β) :
    ∀ (keys : List α) (m : HolFiniteMapExact α β) (k : α),
      ((keys.zip (keys.map lc.lookup)).foldl
          (fun current entry => HolFiniteMapExact.resVarEq current entry) m).lookup k =
        if k ∈ keys then lc.lookup k else m.lookup k
  | [], m, k => by simp
  | x :: keys, m, k => by
      simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
      rw [foldl_resVarEq_restore_lookup lc keys]
      by_cases hk : k ∈ keys
      · simp [hk]
      · have hres : (HolFiniteMapExact.resVarEq m (x, lc.lookup x)).lookup k =
            if k = x then lc.lookup x else m.lookup k := by
          cases hx : lc.lookup x <;>
            simp [HolFiniteMapExact.resVarEq, HolFiniteMapExact.lookup_eraseEq,
              HolFiniteMapExact.lookup_updateEq, FDOMSUB_HOL, FUPDATE_HOL] <;>
            split <;> simp_all
        rw [hres]
        by_cases hkx : k = x
        · subst hkx; simp [hk]
        · simp [hk, hkx]

private theorem fupdateListHOL_zip_not_mem {α β : Type} [DecidableEq α] (k : α) :
    ∀ (xs : List α) (ys : List β) (f : FiniteMap α β), k ∉ xs →
      FUPDATE_LIST_HOL f (xs.zip ys) k = f k
  | [], _, f, _ => by simp [FUPDATE_LIST_HOL]
  | _ :: _, [], f, _ => by simp [FUPDATE_LIST_HOL]
  | x :: xs, y :: ys, f, hk => by
      simp only [List.mem_cons, not_or] at hk
      rw [List.zip_cons_cons, FUPDATE_LIST_HOL_cons,
        fupdateListHOL_zip_not_mem k xs ys _ hk.2]
      simp [FUPDATE_HOL, hk.1]

/-- Exact port of HOL `crepProps$res_var_lookup_original_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:612-633`):
    `!xs ys lc. ALL_DISTINCT xs /\ LENGTH xs = LENGTH ys ==>
      FOLDL res_var (lc |++ ZIP (xs,ys)) (ZIP (xs,MAP (FLOOKUP lc) xs)) = lc`.
    `res_var` is the tagged `HolFiniteMapExact.resVarEq`, `|++` is `updateListEq`,
    and `FLOOKUP lc` is `lc.lookup`. HOL's polymorphic key/value types are the
    type parameters, with `DecidableEq` for HOL `=`. The standalone map `lc` is
    recorded as a bare relation-qualifier entry. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "res_var_lookup_original_eq"
  (fmap_as_finite_support_relation := [lc])]
theorem resVarLookupOriginalEqHOL {α β : Type} [DecidableEq α] :
    ∀ (xs : List α) (ys : List β) (lc : HolFiniteMapExact α β),
      xs.Nodup ∧ xs.length = ys.length →
      (xs.zip (xs.map lc.lookup)).foldl
          (fun current entry => HolFiniteMapExact.resVarEq current entry)
          (lc.updateListEq (xs.zip ys)) = lc := by
  intro xs ys lc ⟨_, hlen⟩
  apply holFiniteMapExact_ext_resVar
  intro k
  rw [foldl_resVarEq_restore_lookup lc xs]
  split
  · rfl
  · rename_i hk
    simp only [HolFiniteMapExact.lookup_updateListEq]
    exact fupdateListHOL_zip_not_mem k xs ys lc.lookup hk

/-- Exact port of HOL `crepProps$flookup_res_var_distinct_zip_eq`
    (`cakeml/pancake/semantics/crepPropsScript.sml:777-794`):
    `LENGTH xs = LENGTH ys /\ ~MEM x xs ==>
      FLOOKUP (FOLDL res_var fm (ZIP (xs,ys))) x = FLOOKUP fm x`.
    `res_var` is the tagged `HolFiniteMapExact.resVarEq` over HOL's `(key, value
    option)` pairs, and `FLOOKUP` is `.lookup`. HOL's free variables become
    the explicit binders, and HOL `=` on keys is `DecidableEq`. The standalone map
    `fm` is recorded as a bare relation-qualifier entry. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_distinct_zip_eq"
  (fmap_as_finite_support_relation := [fm])]
theorem flookupResVarDistinctZipEqHOL {α β : Type} [DecidableEq α] :
    ∀ (xs : List α) (ys : List (Option β)) (fm : HolFiniteMapExact α β) (x : α),
      xs.length = ys.length ∧ x ∉ xs →
      ((xs.zip ys).foldl (fun current entry => HolFiniteMapExact.resVarEq current entry) fm).lookup x =
        fm.lookup x
  | [], _, fm, x, _ => rfl
  | _ :: _, [], fm, x, ⟨hlen, _⟩ => by simp at hlen
  | k :: xs, y :: ys, fm, x, ⟨hlen, hx⟩ => by
      simp only [List.mem_cons, not_or] at hx
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [flookupResVarDistinctZipEqHOL xs ys _ x ⟨by simpa using hlen, hx.2⟩]
      have hxk : x ≠ k := hx.1
      cases y <;> simp [HolFiniteMapExact.resVarEq, HolFiniteMapExact.lookup_eraseEq,
        HolFiniteMapExact.lookup_updateEq, FDOMSUB_HOL, FUPDATE_HOL, hxk]

/-- Exact port of HOL `crepProps$flookup_res_var_distinct`
    (`cakeml/pancake/semantics/crepPropsScript.sml:796-812`): mapping the
    `res_var`-folded lookup over a key list disjoint from the folded keys
    equals mapping the original lookup.  The typed capture gives
    `∀(ys :α list) (xs :α list) (zs :β option list) (fm :α |-> β).
    distinct_lists xs ys ∧ LENGTH xs = LENGTH zs ⇒
    MAP (FLOOKUP (FOLDL (res_var :(α |-> β) -> α # β option -> (α |-> β)) fm
    (ZIP (xs,zs)))) ys = MAP (FLOOKUP fm) ys`.  HOL's Boolean `distinct_lists`
    is the tagged `distinctListsHol`, `MAP` is `List.map`, `ZIP` is
    `List.zip`, and `fm` is a bare finite-support entry. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_distinct"
  (fmap_as_finite_support_relation := [fm])]
theorem flookupResVarDistinctHOL {α β : Type} [DecidableEq α]
    (ys : List α) (xs : List α) (zs : List (Option β)) (fm : HolFiniteMapExact α β)
    (h : distinctListsHol xs ys = true ∧ xs.length = zs.length) :
    ys.map ((xs.zip zs).foldl HolFiniteMapExact.resVarEq fm).lookup = ys.map fm.lookup := by
  obtain ⟨hdisj, hlen⟩ := h
  apply List.map_congr_left
  intro k hk
  have hdisj' : ListDisjoint xs ys :=
    (distinctListsHol_eq_true_iff_listDisjoint xs ys).mp hdisj
  have hkxs : k ∉ xs := fun hkx => hdisj' k hkx hk
  exact flookupResVarDistinctZipEqHOL xs zs fm k ⟨hlen, hkxs⟩

/-- Exact port of HOL `crepProps$flookup_res_var_zip_distinct`
    (`cakeml/pancake/semantics/crepPropsScript.sml:820-830`): the same map
    equality when the folded map starts from `fm |++ ZIP (xs,as)`.  The typed
    capture gives `∀(ys :α list) (xs :α list) (as :β list)
    (cs :β option list) (fm :α |-> β). distinct_lists xs ys ∧
    LENGTH xs = LENGTH as ∧ LENGTH xs = LENGTH cs ⇒
    MAP (FLOOKUP (FOLDL (res_var :(α |-> β) -> α # β option -> (α |-> β))
    (fm |++ ZIP (xs,as)) (ZIP (xs,cs)))) ys = MAP (FLOOKUP fm) ys`.  `|++` is
    `updateListEq`, `res_var` is `HolFiniteMapExact.resVarEq`, and `fm` is a
    bare finite-support entry. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "flookup_res_var_zip_distinct"
  (fmap_as_finite_support_relation := [fm])]
theorem flookupResVarZipDistinctHOL {α β : Type} [DecidableEq α]
    (ys : List α) (xs : List α) (as : List β) (cs : List (Option β))
    (fm : HolFiniteMapExact α β)
    (h : distinctListsHol xs ys = true ∧ xs.length = as.length ∧
      xs.length = cs.length) :
    ys.map ((xs.zip cs).foldl HolFiniteMapExact.resVarEq
        (fm.updateListEq (xs.zip as))).lookup = ys.map fm.lookup := by
  obtain ⟨hdisj, hlenAs, hlenCs⟩ := h
  apply List.map_congr_left
  intro k hk
  have hdisj' : ListDisjoint xs ys :=
    (distinctListsHol_eq_true_iff_listDisjoint xs ys).mp hdisj
  have hkxs : k ∉ xs := fun hkx => hdisj' k hkx hk
  rw [flookupResVarDistinctZipEqHOL xs cs (fm.updateListEq (xs.zip as)) k
    ⟨hlenCs, hkxs⟩]
  show FLOOKUP (FUPDATE_LIST_HOL fm.lookup (xs.zip as)) k = FLOOKUP fm.lookup k
  have hkzip : k ∉ (xs.zip as).map Prod.fst := by
    rw [List.map_fst_zip (by omega)]
    exact hkxs
  exact FLOOKUP_FUPDATE_LIST_HOL_not_mem fm.lookup (xs.zip as) k hkzip

private abbrev crepUnassignedFreeVarsMotive {width : Nat} [NeZero width] {σ : Type}
    (x : CrepProgHOL width × CrepSemHOLState width σ) : Prop :=
  ∀ (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ) (n k : Nat),
    evalCrepSemHOLProgExact x.2 x.1 = (res, t) →
    (res = none ∨ res = some (.continue k) ∨ res = some (.break k)) →
    n ∉ crepAssignedFreeVarsHOL x.1 →
    t.locals.lookup n = x.2.locals.lookup n

private theorem lookup_updateListEq_not_mem {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (xs : List α) (ys : List β) (k : α) (hk : k ∉ xs) :
    (m.updateListEq (xs.zip ys)).lookup k = m.lookup k := by
  simp only [HolFiniteMapExact.lookup_updateListEq]
  exact fupdateListHOL_zip_not_mem k xs ys m.lookup hk

private theorem lookup_updateEq_ne {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (x : α) (v : β) (k : α) (hk : k ≠ x) :
    (m.updateEq (x, v)).lookup k = m.lookup k := by
  simp [HolFiniteMapExact.lookup_updateEq, FUPDATE_HOL, hk]

private theorem shMemLoad_locals {width : Nat} [NeZero width] {σ : Type}
    (name : Nat) (addr : BitVec width) (nb : Nat) (s : CrepSemHOLState width σ)
    [DecidablePred s.shMemaddrs] (res : Option (CrepResultHOLExact width))
    (t : CrepSemHOLState width σ) (n k : Nat)
    (h : crepShMemLoadExactHOL name addr nb s = (res, t))
    (hres : res = none ∨ res = some (.continue k) ∨ res = some (.break k)) (hn : n ≠ name) :
    t.locals.lookup n = s.locals.lookup n := by
  unfold crepShMemLoadExactHOL at h
  split at h <;> split at h <;> (try split at h) <;>
    (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h) <;>
    first
      | exact lookup_updateEq_ne _ _ _ n hn
      | (simp at hres; done)

private theorem shMemStore_locals {width : Nat} [NeZero width] {σ : Type}
    (name : Nat) (addr : BitVec width) (nb : Nat) (s : CrepSemHOLState width σ)
    [DecidablePred s.shMemaddrs] (res : Option (CrepResultHOLExact width))
    (t : CrepSemHOLState width σ) (n k : Nat)
    (h : crepShMemStoreExactHOL name addr nb s = (res, t))
    (hres : res = none ∨ res = some (.continue k) ∨ res = some (.break k)) :
    t.locals.lookup n = s.locals.lookup n := by
  unfold crepShMemStoreExactHOL at h
  split at h
  · split at h <;> split at h <;> (try split at h) <;>
      (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h) <;>
      first
        | rfl
        | (simp at hres; done)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres

theorem lookupCodeFinite_eq_HOLFinite {width : Nat} [NeZero width]
    (c : HolFiniteMapExact Flapjack.Basis.Pure.MlString.MlString (List Nat × CrepProgHOL width))
    (f : Flapjack.Basis.Pure.MlString.MlString) (args : List (HolWordLab width)) (len : Nat) :
    lookupCodeFiniteHOL c f args len = lookupCodeHOLFinite c.lookup f args len := by
  have h1 := lookupCodeFiniteHOL_lookup c f args len
  unfold lookupCodeHOLFinite
  split
  · rename_i hn
    rw [hn] at h1
    cases hF : lookupCodeFiniteHOL c f args len with
    | none => rfl
    | some val => rw [hF] at h1; simp at h1
  · rename_i body cl hs
    rw [hs] at h1
    cases hF : lookupCodeFiniteHOL c f args len with
    | none => rw [hF] at h1; simp at h1
    | some val =>
        obtain ⟨b, m⟩ := val
        rw [hF] at h1
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, hm⟩ := h1
        congr 2
        exact holFiniteMapExact_eq_of_lookup_eq hm

private theorem crepUnassignedFreeVarsEvaluateSameInduct {width : Nat} [NeZero width] {σ : Type} :
    ∀ x : CrepProgHOL width × CrepSemHOLState width σ, crepUnassignedFreeVarsMotive x := by
  intro x
  obtain ⟨p, s⟩ := x
  apply evalCrepSemHOLProgExact_induct (P := crepUnassignedFreeVarsMotive)
  all_goals try simp only [crepExactEvalExpClassical_eq] at *
  · -- skip
    intro s res t n k h _ _
    rw [evalCrepSemHOLProgExact_skip] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
  · -- dec
    intro v e prog s ih res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_dec_holShape] at h
    cases he : evalCrepSemHOLExp s e with
    | none =>
        rw [he] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    | some val =>
        rw [he] at h
        dsimp only at h
        rcases hb : evalCrepSemHOLProgExact
            { s with locals := s.locals.updateEq (v, val) } prog with ⟨q, r⟩
        rw [hb] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp only [crepAssignedFreeVarsHOL, List.mem_filter, bne_iff_ne, ne_eq, not_and,
          Decidable.not_not] at hn
        show (r.locals.resVarEq (v, s.locals.lookup v)).lookup n = s.locals.lookup n
        rw [HolFiniteMapExact.holFmapAsFiniteSupportResultWitness_resVarEq]
        by_cases hnv : n = v
        · subst hnv; cases s.locals.lookup n <;>
            simp [FDOMSUB_HOL, FUPDATE_HOL]
        · have hih := ih val he q r n k hb hres (fun hm => hnv (hn hm))
          have hih' : r.locals.lookup n = s.locals.lookup n :=
            hih.trans (lookup_updateEq_ne s.locals v val n hnv)
          clear hih
          have hih := hih'
          cases s.locals.lookup v <;> simp [FDOMSUB_HOL, FUPDATE_HOL, hnv, hih]
  · -- primitive
    intro names op args s res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_primitive_holShape] at h
    simp only [crepAssignedFreeVarsHOL] at hn
    split at h
    · split at h
      · split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact lookup_updateListEq_not_mem _ _ _ n hn
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- assign
    intro v src s res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_assign_holShape] at h
    simp only [crepAssignedFreeVarsHOL, List.mem_singleton] at hn
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact lookup_updateEq_ne _ _ _ n hn
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- store
    intro dst src s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_store_holShape] at h
    split at h
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- store32
    intro dst src s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_store32_holShape] at h
    split at h
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- storeByte
    intro dst src s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_storeByte_holShape] at h
    split at h
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- storeGlob
    intro dst src s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_storeGlob_holShape] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- shMem
    intro op v ad s res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_shMem_holShape] at h
    simp only [crepAssignedFreeVarsHOL, List.mem_singleton] at hn
    have key : ∀ (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ) a,
        crepShMemOpExactHOL op v a s = (res, t) →
        (res = none ∨ res = some (.continue k) ∨ res = some (.break k)) →
        t.locals.lookup n = s.locals.lookup n := by
      intro res t a h' hres'
      cases op <;> simp only [crepShMemOpExactHOL] at h' <;>
        first
          | exact shMemLoad_locals v a _ s res t n k h' hres' hn
          | exact shMemStore_locals v a _ s res t n k h' hres'
    split at h
    · split at h
      · split at h
        · exact key res t _ h hres
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
      · split at h
        · exact key res t _ h hres
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- seq
    intro c1 c2 s ih2 ih1 res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_seq_holShape] at h
    simp only [crepAssignedFreeVarsHOL, List.mem_append, not_or] at hn
    rcases h1 : evalCrepSemHOLProgExact s c1 with ⟨r1, s1⟩
    rw [h1] at h
    dsimp only at h
    by_cases hr1 : r1 = none
    · rw [if_pos hr1] at h
      rw [ih2 r1 s1 h1.symm hr1 res t n k h hres hn.2]
      exact ih1 r1 s1 n k h1 (Or.inl hr1) hn.1
    · rw [if_neg hr1] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ih1 _ _ n k h1 hres hn.1
  · -- ite
    intro e c1 c2 s ih res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_ite_holShape] at h
    simp only [crepAssignedFreeVarsHOL, List.mem_append, not_or] at hn
    split at h
    · rename_i w hw
      have := ih _ w hw rfl res t n k h hres (by split <;> simp_all)
      exact this
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- break
    intro l s res t n k h _ _
    rw [evalCrepSemHOLProgExact_break] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
  · -- continue
    intro l s res t n k h _ _
    rw [evalCrepSemHOLProgExact_continue] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj h; rfl
  · -- while
    intro e c s ihCont ihNone ihBody res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_while_holShape] at h
    simp only [crepAssignedFreeVarsHOL] at hn
    split at h
    · rename_i w hw
      by_cases hw0 : w ≠ 0
      · rw [if_pos hw0] at h
        by_cases hc : s.clock = 0
        · rw [if_pos hc] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
        · rw [if_neg hc] at h
          rcases hb : evalCrepSemHOLProgExact (decClockCrepSemHOL s) c with ⟨r, s1⟩
          rw [hb] at h
          dsimp only at h
          have hdec : (decClockCrepSemHOL s).locals.lookup n = s.locals.lookup n := rfl
          have body_ok : ∀ j, (r = none ∨ r = some (.continue j) ∨ r = some (.break j)) →
              s1.locals.lookup n = s.locals.lookup n := fun j hj =>
            (ihBody _ w hw rfl hw0 hc r s1 n j hb hj hn).trans hdec
          have hn' : n ∉ crepAssignedFreeVarsHOL (CrepProgHOL.while e c) := by
            simpa [crepAssignedFreeVarsHOL] using hn
          rcases r with _ | r
          · rw [ihNone _ w none s1 hw rfl hw0 hc hb.symm rfl res t n k h hres hn']
            exact body_ok 0 (Or.inl rfl)
          · cases r with
            | «continue» j =>
                cases j with
                | zero =>
                    rw [ihCont _ w _ s1 _ 0 hw rfl hw0 hc hb.symm rfl rfl rfl res t n k h hres hn']
                    exact body_ok 0 (Or.inr (Or.inl rfl))
                | succ j =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact body_ok (j + 1) (Or.inr (Or.inl rfl))
            | «break» j =>
                cases j with
                | zero =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact body_ok 0 (Or.inr (Or.inr rfl))
                | succ j =>
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact body_ok (j + 1) (Or.inr (Or.inr rfl))
            | _ =>
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                simp [exitLoopCrepResult] at hres
      · rw [if_neg hw0] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- return
    intro es s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_return_holShape] at h
    split at h <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres)
  · -- raise
    intro eid s res t n k h hres _
    rw [evalCrepSemHOLProgExact_raise] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- tick
    intro s res t n k h hres _
    rw [evalCrepSemHOLProgExact_tick] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
  · -- call
    intro caltyp f argexps s ihH ihB res t n k h hres hn
    classical
    rw [evalCrepSemHOLProgExact_call_holShape] at h
    cases ha : argexps.mapM (evalCrepSemHOLExp s) with
    | none => rw [ha] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    | some args =>
      rw [ha] at h
      dsimp only at h
      cases hl : lookupCodeFiniteHOL s.code f args args.length with
      | none => rw [hl] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
      | some pl =>
        obtain ⟨prog, nl⟩ := pl
        rw [hl] at h
        dsimp only at h
        have hl' : lookupCodeHOLFinite s.code.lookup f args args.length = some (prog, nl) := by
          rw [← lookupCodeFinite_eq_HOLFinite]; exact hl
        rcases caltyp with _ | ⟨rts, hh⟩
        · -- caltyp = NONE: no outcome is NONE/Continue/Break
          dsimp only at h
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          rcases hb : evalCrepSemHOLProgExact { decClockCrepSemHOL s with locals := nl } prog with
            ⟨r, st⟩
          rw [hb] at h
          rcases r with _ | r
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          · cases r <;> (obtain ⟨rfl, rfl⟩ := Prod.mk.inj h) <;> simp at hres
        · dsimp only at h
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          rename_i hg
          split at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          rename_i hc
          rcases hb : evalCrepSemHOLProgExact { decClockCrepSemHOL s with locals := nl } prog with
            ⟨r, st⟩
          rw [hb] at h
          have hnr : n ∉ rts := by
            rcases hh with _ | ⟨_, _⟩ <;>
              simp only [crepAssignedFreeVarsHOL, List.mem_append, not_or] at hn <;>
              first | exact hn | exact hn.1
          rcases r with _ | r
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
          · cases r with
            | «break» _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | «continue» _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | error => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | timeOut => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | finalFfi _ => obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | «return» retvs =>
                dsimp only at h
                split at h
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
                · split at h
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
                    exact lookup_updateListEq_not_mem _ _ _ n hnr
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
            | exception eid =>
                rcases hh with _ | ⟨eid', hp⟩
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
                · dsimp only at h
                  simp only [crepAssignedFreeVarsHOL, List.mem_append, not_or] at hn
                  split at h
                  · rename_i he
                    have ha' : argexps.mapM (crepExactEvalExpClassical s) = some args := by
                      have heq := optMmapCongHOL argexps argexps
                        (crepExactEvalExpClassical s) (evalCrepSemHOLExp s) rfl
                        (fun expression _ => crepExactEvalExpClassical_eq s expression)
                      exact heq.trans ha
                    have hih := ihH args (prog, nl) prog nl (some (.exception eid), st)
                      (some (.exception eid)) st (.exception eid) eid _ rts (some (eid', hp))
                      (eid', hp) eid' hp ha' hl' rfl hg hc hb.symm rfl rfl rfl rfl rfl rfl rfl he
                    exact hih res t n k h hres hn.2
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
  · -- extCall
    intro f p1 l1 p2 l2 s res t n k h hres _
    classical
    rw [evalCrepSemHOLProgExact_extCall_holShape] at h
    split at h
    · split at h
      · split at h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simp at hres

/-- Exact port of HOL `crepProps$unassigned_free_vars_evaluate_same`
    (`cakeml/pancake/semantics/crepPropsScript.sml:330-374`):
    `!p s res t n k. evaluate (p,s) = (res,t) /\
      (res = NONE \/ res = SOME (Continue k) \/ res = SOME (Break k)) /\
      ~MEM n (assigned_free_vars p) ==> FLOOKUP t.locals n = FLOOKUP s.locals n`.
    `evaluate` is the tagged line-443 Crep evaluator `evalCrepSemHOLProgExact`,
    `assigned_free_vars` is the tagged `crepAssignedFreeVarsHOL`, and `FLOOKUP` is
    `.lookup`. As in HOL, the proof is `recInduct evaluate_ind`, using the tagged
    Crep `evaluate_ind` (`evalCrepSemHOLProgExact_induct`) and the tagged clause
    equations. The `CrepSemHOLState` maps use the canonical finite-support
    translation, and `'a word` is `BitVec width`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "unassigned_free_vars_evaluate_same"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepUnassignedFreeVarsEvaluateSameHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (p : CrepProgHOL width) (s : CrepSemHOLState width σ)
      (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ) (n k : Nat),
      evalCrepSemHOLProgExact s p = (res, t) ∧
        (res = none ∨ res = some (.continue k) ∨ res = some (.break k)) ∧
        n ∉ crepAssignedFreeVarsHOL p →
      t.locals.lookup n = s.locals.lookup n := by
  intro p s res t n k ⟨h, hres, hn⟩
  exact crepUnassignedFreeVarsEvaluateSameInduct (p, s) res t n k h hres hn

/-- Exact port of HOL `crepProps$unassigned_vars_evaluate_same`
    (`cakeml/pancake/semantics/crepPropsScript.sml:380-388`): the same
    locals-preservation statement as
    `crepProps$unassigned_free_vars_evaluate_same`, proved in HOL as the one-line
    corollary `metis_tac[assigned_free_vars_IMP_assigned_vars,
    unassigned_free_vars_evaluate_same]`.  Binder order follows HOL's explicit
    `!p s res t n k`; `evaluate` is `evalCrepSemHOLProgExact`,
    `assigned_free_vars` is `crepAssignedFreeVarsHOL` and `FLOOKUP` is
    `.lookup`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "unassigned_vars_evaluate_same"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem crepUnassignedVarsEvaluateSameHOL {width : Nat} [NeZero width] {σ : Type}
    (p : CrepProgHOL width) (s : CrepSemHOLState width σ)
    (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ)
    (n k : Nat)
    (h : evalCrepSemHOLProgExact s p = (res, t) ∧
      (res = none ∨ res = some (.continue k) ∨ res = some (.break k)) ∧
      n ∉ crepAssignedFreeVarsHOL p) :
    t.locals.lookup n = s.locals.lookup n := by
  obtain ⟨hstep, hres, hfree⟩ := h
  exact crepUnassignedFreeVarsEvaluateSameHOL p s res t n k ⟨hstep, hres, hfree⟩

private theorem updateListEq_cons' {α β : Type} [DecidableEq α]
    (m : HolFiniteMapExact α β) (e : α × β) (l : List (α × β)) :
    m.updateListEq (e :: l) = (m.updateEq e).updateListEq l := by
  apply HolFiniteMapExact.ext
  funext k
  rfl

private theorem updateListEq_nil' {α β : Type} [DecidableEq α] (m : HolFiniteMapExact α β) :
    m.updateListEq [] = m := by
  apply HolFiniteMapExact.ext
  funext k
  rfl

private theorem genlistAddrs_succ (a : BitVec 5) (n : Nat) :
    (List.range (n + 1)).map (fun x => a + BitVec.ofNat 5 x) =
      a :: (List.range n).map (fun x => (a + 1) + BitVec.ofNat 5 x) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- Exact port of HOL `crepProps$evaluate_seq_store_globals_res`
    (`crepPropsScript.sml:566-572`): `!vars vs t a. ALL_DISTINCT vars /\
    LENGTH vars = LENGTH vs /\ w2n a + LENGTH vs <= 32 ==>
    evaluate (nested_seq (store_globals a (MAP Var vars)),
      t with locals := t.locals |++ ZIP (vars,vs)) =
    (NONE, t with <|locals := t.locals |++ ZIP (vars,vs);
      globals := t.globals |++ ZIP (GENLIST (λx. a + n2w x) (LENGTH vs), vs)|>)`.
    `evaluate` is the tagged `evalCrepSemHOLProgExact`, `nested_seq`/`store_globals`
    are the tagged `crepNestedSeqHOL`/`storeGlobalsHOL`, `|++` is `updateListEq`,
    `ALL_DISTINCT` is `Nodup`, `w2n` is `toNat`, and `GENLIST f n` is
    `(List.range n).map f` with `n2w` the `BitVec.ofNat 5` cast. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_seq_store_globals_res"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evaluateSeqStoreGlobalsResHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (vars : List Nat) (vs : List (HolWordLab width)) (t : CrepSemHOLState width σ)
      (a : BitVec 5),
      vars.Nodup ∧ vars.length = vs.length ∧ a.toNat + vs.length ≤ 32 →
      evalCrepSemHOLProgExact { t with locals := t.locals.updateListEq (vars.zip vs) }
          (crepNestedSeqHOL (storeGlobalsHOL a (vars.map CrepExpHOL.var))) =
        (none, { t with
          locals := t.locals.updateListEq (vars.zip vs)
          globals := t.globals.updateListEq
            (((List.range vs.length).map (fun x => a + BitVec.ofNat 5 x)).zip vs) }) := by
  intro vars
  induction vars with
  | nil =>
      intro vs t a ⟨_, hlen, _⟩
      cases vs with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [List.map_nil, storeGlobalsHOL, crepNestedSeqHOL, List.zip_nil_right,
            List.length_nil, List.range_zero, updateListEq_nil']
          exact evalCrepSemHOLProgExact_skip _
  | cons h vars ih =>
      intro vs t a ⟨hnd, hlen, hbound⟩
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.nodup_cons] at hnd
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.length_cons] at hbound
          simp only [List.map_cons, storeGlobalsHOL, crepNestedSeqHOL]
          rw [evalCrepSemHOLProgExact_seq_holShape, evalCrepSemHOLProgExact_storeGlob]
          have hlk : ({ t with locals := t.locals.updateListEq ((h :: vars).zip (v :: vs)) } :
              CrepSemHOLState width σ).locals.lookup h = some v := by
            simp only [List.zip_cons_cons, HolFiniteMapExact.lookup_updateListEq,
              FUPDATE_LIST_HOL_cons]
            rw [fupdateListHOL_zip_not_mem h vars vs _ hnd.1]
            simp [FUPDATE_HOL]
          rw [show crepExactEvalExp
              ({ t with locals := t.locals.updateListEq ((h :: vars).zip (v :: vs)) } :
              CrepSemHOLState width σ) (fun a => Classical.propDecidable _)
              (CrepExpHOL.var h) = some v from by
                rw [crepExactEvalExp_eq_eval]
                simp only [evalCrepSemHOLExp]
                exact hlk]
          dsimp only
          rw [if_pos rfl]
          let t'' : CrepSemHOLState width σ :=
            { t with locals := t.locals.updateEq (h, v), globals := t.globals.updateEq (a, v) }
          have hst : CrepSemHOLState.setGlobals a v
              ({ t with locals := t.locals.updateListEq ((h :: vars).zip (v :: vs)) } :
                CrepSemHOLState width σ) =
              { t'' with locals := t''.locals.updateListEq (vars.zip vs) } := by
            simp only [CrepSemHOLState.setGlobals, List.zip_cons_cons, updateListEq_cons', t'']
          have hb : (a + 1).toNat + vs.length ≤ 32 := by
            have h1 : (1 : BitVec 5).toNat = 1 := rfl
            rw [BitVec.toNat_add, h1]
            omega
          rw [hst, ih vs t'' (a + 1) ⟨hnd.2, hlen, hb⟩, List.length_cons, genlistAddrs_succ,
            List.zip_cons_cons,
            updateListEq_cons', List.zip_cons_cons, updateListEq_cons']

private theorem evalCrepStore_locals {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) (d e : CrepExpHOL width) :
    (evalCrepSemHOLProgExact s (.store d e : CrepProgHOL width)).2.locals = s.locals := by
  rw [evalCrepSemHOLProgExact_store]
  split
  · split <;> rfl
  · rfl

/-- Exact port of HOL `crepProps$evaluate_seq_stroes_locals_eq`
    (`crepPropsScript.sml:483-495`): `!es ad a s res t.
    evaluate (nested_seq (stores ad es a),s) = (res,t) ==> t.locals = s.locals`.
    `evaluate` is the tagged `evalCrepSemHOLProgExact` and `nested_seq`/`stores`
    are the tagged `crepNestedSeqHOL`/`storesHOL`. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_seq_stroes_locals_eq"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evaluateSeqStoresLocalsEqHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (es : List (CrepExpHOL width)) (ad : CrepExpHOL width) (a : BitVec width)
      (s : CrepSemHOLState width σ) (res : Option (CrepResultHOLExact width))
      (t : CrepSemHOLState width σ),
      evalCrepSemHOLProgExact s (crepNestedSeqHOL (storesHOL ad es a)) = (res, t) →
      t.locals = s.locals := by
  intro es
  induction es with
  | nil =>
      intro ad a s res t h
      simp only [storesHOL, crepNestedSeqHOL, evalCrepSemHOLProgExact_skip] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      rfl
  | cons e es ih =>
      intro ad a s res t h
      simp only [storesHOL, crepNestedSeqHOL] at h
      rw [evalCrepSemHOLProgExact_seq_holShape] at h
      have hl := evalCrepStore_locals s
        (if a == 0 then ad else .op .add [ad, .const a]) e
      rcases h1 : evalCrepSemHOLProgExact s
          (.store (if a == 0 then ad else .op .add [ad, .const a]) e) with ⟨r1, s1⟩
      rw [h1] at h hl
      dsimp only at h hl
      split at h
      · rw [ih ad _ s1 res t h, hl]
      · obtain ⟨_, rfl⟩ := Prod.mk.inj h
        exact hl

private theorem crepExactEvalExp_var {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) (n : Nat) :
    crepExactEvalExp s (fun a => Classical.propDecidable (s.memaddrs a)) (.var n) =
      s.locals.lookup n := by
  simp only [crepExactEvalExp_eq_eval, evalCrepSemHOLExp]

private theorem crepExactEvalExp_storeAddr {width : Nat} [NeZero width] {σ : Type}
    (s : CrepSemHOLState width σ) (ad : Nat) (addr a : BitVec width)
    (had : s.locals.lookup ad = some (.word addr)) :
    crepExactEvalExp s (fun x => Classical.propDecidable (s.memaddrs x))
        (if a == 0 then CrepExpHOL.var ad else .op .add [.var ad, .const a]) =
      some (.word (addr + a)) := by
  rw [crepExactEvalExp_eq_eval]
  by_cases ha : a = 0
  · subst ha
    simp [evalCrepSemHOLExp, had]
  · have : (a == 0) = false := by simpa using ha
    rw [this]
    simp [evalCrepSemHOLExp, had, List.mapM_cons, wordOpHOL, wordOp]

/-- The `evaluate_seq_stores_mem_state_rel` induction, over any state whose
    locals bind `ad` to `Word addr` and `es` to `vs`. -/
private theorem evalSeqStoresMem {width : Nat} [NeZero width] {σ : Type} (ad : Nat) :
    ∀ (es : List Nat) (vs : List (HolWordLab width)) (a : BitVec width)
      (s : CrepSemHOLState width σ) (addr : BitVec width) (m : BitVec width → HolWordLab width)
      (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ),
      es.mapM s.locals.lookup = some vs →
      s.locals.lookup ad = some (.word addr) →
      @panMemStoresHOL width _ (addr + a) vs s.memaddrs
          (fun x => Classical.propDecidable (s.memaddrs x)) s.memory = some m →
      evalCrepSemHOLProgExact s
          (crepNestedSeqHOL (storesHOL (.var ad) (es.map CrepExpHOL.var) a)) = (res, t) →
      res = none ∧ t = { s with memory := m }
  | [], vs, a, s, addr, m, res, t, hes, _, hm, h => by
      have hvs : vs = [] := by simp at hes; exact hes
      subst hvs
      simp only [panMemStoresHOL, Option.some.injEq] at hm
      subst hm
      simp only [List.map_nil, storesHOL, crepNestedSeqHOL, evalCrepSemHOLProgExact_skip] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨rfl, rfl⟩
  | e :: es, vs, a, s, addr, m, res, t, hes, had, hm, h => by
      simp only [List.mapM_cons] at hes
      cases hv : s.locals.lookup e with
      | none => simp [hv] at hes
      | some v =>
      cases hvs : es.mapM s.locals.lookup with
      | none => simp [hv, hvs] at hes
      | some vs' =>
      simp [hv, hvs] at hes
      subst hes
      simp only [panMemStoresHOL] at hm
      cases hm1 : @panMemStoreHOL width _ (addr + a) v s.memaddrs
          (fun x => Classical.propDecidable (s.memaddrs x)) s.memory with
      | none => simp [hm1] at hm
      | some m1 =>
      rw [hm1] at hm
      dsimp only at hm
      have hdom : s.memaddrs (addr + a) := by
        by_cases hn : s.memaddrs (addr + a)
        · exact hn
        · simp [panMemStoreHOL, hn] at hm1
      have hm1' : m1 = fun current => if current = addr + a then v else s.memory current := by
        simp [panMemStoreHOL, hdom] at hm1
        exact hm1.symm
      simp only [List.map_cons, storesHOL, crepNestedSeqHOL] at h
      rw [evalCrepSemHOLProgExact_seq_holShape, evalCrepSemHOLProgExact_store,
        crepExactEvalExp_storeAddr s ad addr a had, crepExactEvalExp_var, hv] at h
      dsimp only at h
      split at h
      · rename_i hdec
        rw [if_pos rfl] at h
        have hstep := evalSeqStoresMem ad es vs' (a + BitVec.ofNat width (width / 8))
          { s with memory := m1 } addr m res t hvs had
          (by rw [← BitVec.add_assoc]; exact hm) (by rw [hm1']; exact h)
        refine ⟨hstep.1, ?_⟩
        rw [hstep.2]
      · rename_i hn _
        exact absurd hdom hn

private theorem mapM_cons_some_inv {α β : Type} (f : α → Option β) (x : α) (xs : List α)
    (y : β) (ys : List β) (h : (x :: xs).mapM f = some (y :: ys)) :
    f x = some y ∧ xs.mapM f = some ys := by
  simp only [List.mapM_cons] at h
  cases hx : f x with
  | none => simp [hx] at h
  | some b =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
          simp [hx, hxs] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩

private theorem mapM_lookup_updateListEq_crep {β : Type}
    (m : HolFiniteMapExact Nat β) (xs : List Nat) (ys : List β)
    (hnodup : xs.Nodup) (hlen : xs.length = ys.length) :
    xs.mapM (m.updateListEq (xs.zip ys)).lookup = some ys := by
  have hfun : (m.updateListEq (xs.zip ys)).lookup =
      fun key => FLOOKUP (FUPDATE_LIST m.lookup (xs.zip ys)) key := by
    funext key
    simp only [HolFiniteMapExact.lookup_updateListEq, FUPDATE_LIST_HOL_eq_FUPDATE_LIST, FLOOKUP]
  rw [hfun]
  exact opt_mmap_some_eq_zip_flookup xs m.lookup ys hnodup hlen

/-- Exact port of HOL `crepProps$evaluate_seq_stores_mem_state_rel`
    (`crepPropsScript.sml:498-515`): `!es vs ad a s res t addr m.
    LENGTH es = LENGTH vs /\ ~MEM ad es /\ ALL_DISTINCT es /\
    mem_stores (addr+a) vs s.memaddrs s.memory = SOME m /\
    evaluate (nested_seq (stores (Var ad) (MAP Var es) a),
      s with locals := s.locals |++ ((ad,Word addr)::ZIP (es,vs))) = (res,t) ==>
    res = NONE /\ t.memory = m /\ t.memaddrs = s.memaddrs /\
    t.sh_memaddrs = s.sh_memaddrs /\ (t.be <=> s.be) /\ t.ffi = s.ffi /\
    t.code = s.code /\ t.clock = s.clock /\ t.base_addr = s.base_addr /\
    t.top_addr = s.top_addr`. `mem_stores` is the tagged `panMemStoresHOL`
    with the classical address decision, `|++` is `updateListEq`, and the
    evaluator and syntax are the tagged exact ports. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_seq_stores_mem_state_rel"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evaluateSeqStoresMemStateRelHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (es : List Nat) (vs : List (HolWordLab width)) (ad : Nat) (a : BitVec width)
      (s : CrepSemHOLState width σ) (res : Option (CrepResultHOLExact width))
      (t : CrepSemHOLState width σ) (addr : BitVec width) (m : BitVec width → HolWordLab width),
      es.length = vs.length ∧ ad ∉ es ∧ es.Nodup ∧
        @panMemStoresHOL width _ (addr + a) vs s.memaddrs
          (fun x => Classical.propDecidable (s.memaddrs x)) s.memory = some m ∧
        evalCrepSemHOLProgExact
          { s with locals := s.locals.updateListEq ((ad, .word addr) :: es.zip vs) }
          (crepNestedSeqHOL (storesHOL (.var ad) (es.map CrepExpHOL.var) a)) = (res, t) →
      res = none ∧ t.memory = m ∧ t.memaddrs = s.memaddrs ∧ t.shMemaddrs = s.shMemaddrs ∧
        t.be = s.be ∧ t.ffi = s.ffi ∧ t.code = s.code ∧ t.clock = s.clock ∧
        t.baseAddr = s.baseAddr ∧ t.topAddr = s.topAddr := by
  intro es vs ad a s res t addr m ⟨hlen, had, hnd, hm, h⟩
  have hall := mapM_lookup_updateListEq_crep s.locals (ad :: es) (.word addr :: vs)
    (List.nodup_cons.mpr ⟨had, hnd⟩) (by simp [hlen])
  obtain ⟨hl, hls⟩ := mapM_cons_some_inv _ ad es (.word addr) vs hall
  obtain ⟨rfl, rfl⟩ := evalSeqStoresMem ad es vs a
    { s with locals := s.locals.updateListEq ((ad, .word addr) :: es.zip vs) } addr m res t
    hls hl hm h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Flapjack-specific proof motive for the evaluator-induction proof of
    `evaluateCodeInvariantHOL`; HOL has no separate declaration for this
    Lean-shaped induction predicate. -/
private abbrev codeInvariantMotive {width : Nat} [NeZero width] {σ : Type}
    (x : CrepProgHOL width × CrepSemHOLState width σ) : Prop :=
  ∀ (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ),
    evalCrepSemHOLProgExact x.2 x.1 = (res, t) → t.code = x.2.code

/-- Flapjack-specific proof helper for `evaluateCodeInvariantHOL`: the exact
    shared-memory operation evaluator preserves `code`. HOL has no separate
    theorem for this local evaluator fact. -/
private theorem shMemOpCodePreserved {width : Nat} [NeZero width] {σ : Type}
    (op : WordMemOp) (name : Nat) (addr : BitVec width) (s : CrepSemHOLState width σ)
    (res : Option (CrepResultHOLExact width)) (t : CrepSemHOLState width σ)
    [DecidablePred s.shMemaddrs]
    (h : crepShMemOpExactHOL op name addr s = (res, t)) : t.code = s.code := by
  cases op <;>
    simp only [crepShMemOpExactHOL, crepShMemLoadExactHOL, crepShMemStoreExactHOL] at h
  all_goals repeat' (first | split at h | simp_all)
  all_goals (rcases h with ⟨_, rfl⟩ <;> rfl)

/-- Flapjack-specific assembly helper for `evaluateCodeInvariantHOL`. It
    instantiates the exact Crep evaluator induction principle with the theorem's
    result predicate; HOL has no separate declaration for this Lean proof
    scaffolding. -/
private theorem codeInvariantInduct {width : Nat} [NeZero width] {σ : Type} :
    ∀ x : CrepProgHOL width × CrepSemHOLState width σ, codeInvariantMotive x := by
  intro x
  classical
  obtain ⟨p, s⟩ := x
  apply evalCrepSemHOLProgExact_induct (P := codeInvariantMotive)
  all_goals try simp only [crepExactEvalExpClassical_eq] at *
  · intro s res t h
    rw [evalCrepSemHOLProgExact_skip] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    rfl
  · intro v e prog s ih res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_dec_holShape] at h
    cases he : evalCrepSemHOLExp s e with
    | none => simp only [he] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some val =>
      simp only [he] at h
      rcases hb : evalCrepSemHOLProgExact
          (CrepSemHOLState.setVar v val s) prog with ⟨q, r⟩
      have hb' := hb
      simp only [CrepSemHOLState.setVar] at hb'
      simp only [hb'] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      have hi := ih val he q r hb
      simpa [CrepSemHOLState.setVar] using hi
  · intro names op args s res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_primitive_holShape] at h
    cases he : args.mapM s.locals.lookup with
    | none => simp only [he] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some ws =>
      simp only [he] at h
      cases hp : crepPrimopHOLExact op ws with
      | none => simp only [hp] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
      | some results =>
        simp only [hp] at h
        by_cases hv : names.length = results.length ∧
            (∀ name ∈ names, (s.locals.lookup name).isSome) ∧ names.Nodup
        · simp only [if_pos hv] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
        · simp only [if_neg hv] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro v src s res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_assign_holShape] at h
    cases he : evalCrepSemHOLExp s src with
    | none => simp only [he] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some w =>
      simp only [he] at h
      cases hv : s.locals.lookup v with
      | none => simp only [hv] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
      | some val => simp only [hv] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro dst src s res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_store_holShape] at h
    cases hd : evalCrepSemHOLExp s dst with
    | none => simp only [hd] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some d =>
      cases d with
      | word adr =>
        cases hs : evalCrepSemHOLExp s src with
        | none => simp only [hd, hs] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
        | some w =>
          cases hm : panMemStoreHOL adr w s.memaddrs s.memory with
          | none => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
          | some m => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro dst src s res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_store32_holShape] at h
    cases hd : evalCrepSemHOLExp s dst with
    | none => simp only [hd] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some d => cases d with
      | word adr =>
        cases hs : evalCrepSemHOLExp s src with
        | none => simp only [hd, hs] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
        | some val => cases val with
          | word w =>
            cases hm : panMemStore32HOL s.memory s.memaddrs s.be adr (BitVec.ofNat 32 w.toNat) with
            | none => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
            | some m => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro dst src s res t h
    change t.code = s.code
    rw [evalCrepSemHOLProgExact_storeByte_holShape] at h
    cases hd : evalCrepSemHOLExp s dst with
    | none => simp only [hd] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some d => cases d with
      | word adr =>
        cases hs : evalCrepSemHOLExp s src with
        | none => simp only [hd, hs] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
        | some val => cases val with
          | word w =>
            cases hm : panMemStoreByteWord8HOL s.memory s.memaddrs s.be adr (BitVec.ofNat 8 w.toNat) with
            | none => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
            | some m => simp only [hd, hs, hm] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro dst src s res t h
    rw [evalCrepSemHOLProgExact_storeGlob_holShape] at h
    repeat' split at h <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj h) <;> rfl
  · intro op v ad s res t h
    rw [evalCrepSemHOLProgExact_shMem_holShape] at h
    cases he : evalCrepSemHOLExp s ad with
    | none => simp only [he] at h; obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
    | some value =>
      cases value with
      | word addr =>
        by_cases hload : crepIsLoadMemOp op = true
        · simp only [hload] at h
          cases hv : s.locals.lookup v with
          | none => simp [he, hv] at h; rcases h with ⟨_, rfl⟩; rfl
          | some val =>
            have hcode := shMemOpCodePreserved op v addr s res t
            simp [he, hv] at h
            exact hcode h
        · simp only [if_neg hload] at h
          cases hv : s.locals.lookup v with
          | none => simp [he, hv] at h; rcases h with ⟨_, rfl⟩; rfl
          | some val =>
            cases val with
            | word word =>
              have hcode := shMemOpCodePreserved op v addr s res t
              simp [he, hv] at h
              exact hcode h
  · intro c1 c2 s ih2 ih1 res t h
    rw [evalCrepSemHOLProgExact_seq_holShape] at h
    rcases h1 : evalCrepSemHOLProgExact s c1 with ⟨r1, s1⟩
    rw [h1] at h
    dsimp only at h
    by_cases hr : r1 = none
    · rw [if_pos hr] at h
      have hi2 := ih2 r1 s1 h1.symm hr res t h
      have hi1 := ih1 r1 s1 h1
      exact hi2.trans hi1
    · rw [if_neg hr] at h
      obtain ⟨_, rfl⟩ := Prod.mk.inj h
      exact ih1 r1 s1 h1
  · intro e c1 c2 s ih res t h
    rw [evalCrepSemHOLProgExact_ite_holShape] at h
    split at h
    · rename_i w hv
      have hi := ih (.word w) w hv rfl res t h
      exact hi
    · obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro n s res t h
    rw [evalCrepSemHOLProgExact_break] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    rfl
  · intro n s res t h
    rw [evalCrepSemHOLProgExact_continue] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    rfl
  · intro e c s ihCont ihNone ihBody res t h
    rw [evalCrepSemHOLProgExact_while_holShape] at h
    split at h
    · rename_i w hv
      have hv' := hv
      by_cases hw : w ≠ 0
      · rw [if_pos hw] at h
        by_cases hc : s.clock = 0
        · rw [if_pos hc] at h
          obtain ⟨_, rfl⟩ := Prod.mk.inj h
          rfl
        · rw [if_neg hc] at h
          rcases hb : evalCrepSemHOLProgExact (decClockCrepSemHOL s) c with ⟨r, s1⟩
          simp only [hb] at h
          have hcne : s.clock ≠ 0 := fun h0 => hc h0
          have hbody : s1.code = s.code := by
            have hrec := ihBody (.word w) w hv' rfl hw hcne
            have hrec' := hrec r s1 hb
            simpa [decClockCrepSemHOL] using hrec'
          cases r with
          | none =>
            have hi := ihNone (.word w) w none s1 hv' rfl hw hcne hb.symm rfl res t h
            exact hi.trans hbody
          | some r' =>
            cases r' with
            | «continue» j =>
              cases j with
              | zero =>
                have hi := ihCont (.word w) w (some (.continue 0)) s1 (.continue 0) 0
                  hv' rfl hw hcne hb.symm rfl rfl rfl res t h
                exact hi.trans hbody
              | succ j =>
                obtain ⟨_, rfl⟩ := Prod.mk.inj h
                exact hbody
            | «break» j =>
              cases j with
              | zero => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
              | succ _ => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
            | error => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
            | timeOut => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
            | «return» values => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
            | «exception» eid => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
            | finalFfi event => obtain ⟨_, rfl⟩ := Prod.mk.inj h; exact hbody
      · rw [if_neg hw] at h
        obtain ⟨_, rfl⟩ := Prod.mk.inj h
        rfl
    · obtain ⟨_, rfl⟩ := Prod.mk.inj h; rfl
  · intro es s res t h
    rw [evalCrepSemHOLProgExact_return_holShape] at h
    repeat' split at h <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj h) <;> rfl
  · intro eid s res t h
    rw [evalCrepSemHOLProgExact_raise] at h
    obtain ⟨_, rfl⟩ := Prod.mk.inj h
    rfl
  · intro s res t h
    rw [evalCrepSemHOLProgExact_tick] at h
    repeat' split at h <;> (obtain ⟨_, rfl⟩ := Prod.mk.inj h) <;> rfl
  · intro caltyp fname argexps s ihH ihB res t h
    rw [evalCrepSemHOLProgExact_call_holShape] at h
    cases ha : argexps.mapM (evalCrepSemHOLExp s) with
    | none => simp only [ha] at h; rcases h with ⟨_, rfl⟩; rfl
    | some args =>
      simp only [ha] at h
      unfold lookupCodeFiniteHOL at h
      cases hl : s.code.lookup fname with
      | none => simp only [hl] at h; rcases h with ⟨_, rfl⟩; rfl
      | some entry =>
        obtain ⟨params, prog⟩ := entry
        simp only [hl] at h
        by_cases hparams : params.length = args.length ∧ params.Nodup
        · simp only [hparams] at h
          by_cases hnodup : crepReturnInfoNodupError caltyp
          · simp only [if_pos hnodup] at h
            rcases h with ⟨_, rfl⟩; rfl
          · simp only [if_neg hnodup] at h
            by_cases hc : s.clock = 0
            · simp only [hc] at h
              rcases h with ⟨_, rfl⟩; rfl
            · simp only [hc] at h
              let newlocals : HolFiniteMapExact Nat (HolWordLab width) :=
                HolFiniteMapExact.empty.updateList (params.zip args)
              have hfinite : lookupCodeFiniteHOL s.code fname args args.length =
                  some (prog, newlocals) := by
                simp [lookupCodeFiniteHOL, hl, hparams, newlocals]
              have hlookupRaw := lookupCodeFiniteHOL_lookup s.code fname args args.length
              rw [hfinite] at hlookupRaw
              have hlookup : lookupCodeHOLFinite s.code.lookup fname args args.length =
                  some (prog, newlocals) := by
                have hraw : lookupCodeHOL s.code.lookup fname args args.length =
                    some (prog, newlocals.lookup) := by
                  have htmp := lookupCodeFiniteHOL_lookup s.code fname args args.length
                  rw [hfinite] at htmp
                  simpa using htmp.symm
                exact (lookupCodeHOLFinite_eq_some_iff s.code.lookup fname args args.length
                  prog newlocals).2 hraw
              have ha' : argexps.mapM (crepExactEvalExpClassical s) = some args := by
                have heq := optMmapCongHOL argexps argexps
                  (crepExactEvalExpClassical s) (evalCrepSemHOLExp s) rfl
                  (fun expression _ => crepExactEvalExpClassical_eq s expression)
                exact heq.trans ha
              have hclock : s.clock ≠ 0 := hc
              have hrec := ihB args (prog, newlocals) prog newlocals ha' hlookup rfl hnodup hclock
              rcases hb : evalCrepSemHOLProgExact
                  { decClockCrepSemHOL s with locals := newlocals } prog with ⟨r, s1⟩
              have hbodyCode : s1.code = s.code := by
                have hp := hrec r s1 hb
                simpa [decClockCrepSemHOL] using hp
              simp only [and_self, if_true] at h
              rw [hb] at h
              cases r with
              | none => rcases h with ⟨_, rfl⟩; exact hbodyCode
              | some r' =>
                cases r' with
                | «break» j => rcases h with ⟨_, rfl⟩; exact hbodyCode
                | «continue» j => rcases h with ⟨_, rfl⟩; exact hbodyCode
                | error => rcases h with ⟨_, rfl⟩; exact hbodyCode
                | timeOut => rcases h with ⟨_, rfl⟩; exact hbodyCode
                | finalFfi event => rcases h with ⟨_, rfl⟩; exact hbodyCode
                | «return» retvs =>
                  cases caltyp with
                  | none => rcases h with ⟨_, rfl⟩; exact hbodyCode
                  | some info =>
                    obtain ⟨rts, handler⟩ := info
                    by_cases hlen : retvs.length ≠ rts.length
                    · simp [hlen] at h
                      rcases h with ⟨_, rfl⟩
                      exact hbodyCode
                    · simp [hlen] at h
                      cases hm : rts.mapM s.locals.lookup with
                      | none => simp [hm] at h; rcases h with ⟨_, rfl⟩; exact hbodyCode
                      | some vals =>
                        simp [hm] at h
                        rcases h with ⟨_, rfl⟩
                        exact hbodyCode
                | «exception» eid =>
                  cases caltyp with
                  | none => rcases h with ⟨_, rfl⟩; exact hbodyCode
                  | some info =>
                    obtain ⟨rts, handler⟩ := info
                    cases handler with
                    | none => rcases h with ⟨_, rfl⟩; exact hbodyCode
                    | some handlerInfo =>
                      obtain ⟨eid', body⟩ := handlerInfo
                      by_cases heid : eid = eid'
                      · simp only [heid] at h
                        have hIH := ihH args (prog, newlocals) prog newlocals
                          (some (.exception eid), s1) (some (.exception eid)) s1
                          (.exception eid) eid (rts, some (eid', body)) rts
                          (some (eid', body)) (eid', body) eid' body
                          ha' hlookup rfl hnodup hclock hb.symm rfl rfl rfl rfl rfl rfl rfl heid
                        exact (hIH res t h).trans hbodyCode
                      · simp only [heid] at h
                        rcases h with ⟨_, rfl⟩
                        exact hbodyCode
        · simp only [hparams] at h
          rcases h with ⟨_, rfl⟩; rfl
  · intro f p1 l1 p2 l2 s res t h
    rw [evalCrepSemHOLProgExact_extCall_holShape] at h
    cases h1 : s.locals.lookup l1 with
    | none => simp [h1] at h; rcases h with ⟨_, rfl⟩; rfl
    | some v1 =>
      cases v1 with
      | word configLength =>
        cases h2 : s.locals.lookup p1 with
        | none => simp [h1, h2] at h; rcases h with ⟨_, rfl⟩; rfl
        | some v2 =>
          cases v2 with
          | word configAddress =>
            cases h3 : s.locals.lookup l2 with
            | none => simp [h1, h2, h3] at h; rcases h with ⟨_, rfl⟩; rfl
            | some v3 =>
              cases v3 with
              | word arrayLengthValue =>
                cases h4 : s.locals.lookup p2 with
                | none => simp [h1, h2, h3, h4] at h; rcases h with ⟨_, rfl⟩; rfl
                | some v4 =>
                  cases v4 with
                  | word arrayAddress =>
                    cases hc : readBytearrayWordHOL configAddress configLength.toNat
                        (panMemLoadByteWord8HOL s.memory s.memaddrs s.be) with
                    | none => simp [h1, h2, h3, h4, hc] at h; rcases h with ⟨_, rfl⟩; rfl
                    | some configBytes =>
                      cases ha : readBytearrayWordHOL arrayAddress arrayLengthValue.toNat
                          (panMemLoadByteWord8HOL s.memory s.memaddrs s.be) with
                      | none => simp [h1, h2, h3, h4, hc, ha] at h; rcases h with ⟨_, rfl⟩; rfl
                      | some arrayBytes =>
                        cases hf : callFFIHOL s.ffi (HolFfiName.extCall f) configBytes arrayBytes with
                        | final event =>
                          simp [h1, h2, h3, h4, hc, ha, hf] at h
                          rcases h with ⟨_, rfl⟩
                          rfl
                        | ret newFfi newBytes =>
                          simp [h1, h2, h3, h4, hc, ha, hf] at h
                          rcases h with ⟨_, rfl⟩
                          rfl

/-- Exact port of HOL `evaluate_code_invariant` from
    `cakeml/pancake/semantics/crepPropsScript.sml:1252-1260`. HOL states
    `!p t res st. evaluate (p,t) = (res,st) ==> st.code = t.code`; this theorem
    keeps the same exact Crep evaluator, arbitrary outcome and state, and sole
    evaluator-equation premise. `CrepSemHOLState`'s `locals`, `globals`, and
    `code` fields use the reviewed canonical finite-support translation, and
    `words_as_type_indexed_bitvec` records HOL's positive word dimension as
    `BitVec width`. The recursive proof follows the exact evaluator induction
    clauses, including the recursive call-handler clause. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_code_invariant"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evaluateCodeInvariantHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (p : CrepProgHOL width) (t : CrepSemHOLState width σ)
      (res : Option (CrepResultHOLExact width)) (st : CrepSemHOLState width σ),
      evalCrepSemHOLProgExact t p = (res, st) → st.code = t.code := by
  intro p t res st h
  exact codeInvariantInduct (p, t) res st h

/-- Exact port of HOL `crepProps$evaluate_seq_assign_load_globals`
    (`crepPropsScript.sml:707-713`): `!ns t a. ALL_DISTINCT ns /\
    w2n a + LENGTH ns <= 32 /\ (!n. MEM n ns ==> FLOOKUP t.locals n <> NONE) /\
    (!n. MEM n (GENLIST (λx. a + n2w x) (LENGTH ns)) ==> FLOOKUP t.globals n <> NONE) ==>
    evaluate (nested_seq (MAP2 Assign ns (load_globals a (LENGTH ns))), t) =
    (NONE, t with locals := t.locals |++
      ZIP (ns, MAP (λn. THE (FLOOKUP t.globals n))
        (GENLIST (λx. a + n2w x) (LENGTH ns))))`.
    `evaluate` is the tagged `evalCrepSemHOLProgExact`, `nested_seq` is
    `crepNestedSeqHOL`, `load_globals` is `loadGlobalsHOL`, `MAP2` is
    `List.zipWith`, `THE` is `holThe` over the exact word-lab carrier, `|++` is
    `updateListEq`, `ALL_DISTINCT` is `Nodup`, `w2n` is `toNat`, and `GENLIST f n`
    is `(List.range n).map f` with `n2w` the `BitVec.ofNat 5` cast. -/
@[hol "cakeml/pancake/semantics/crepPropsScript.sml" "evaluate_seq_assign_load_globals"
  (fmap_as_finite_support := [locals, globals, code])
  (words_as_type_indexed_bitvec)]
theorem evaluateSeqAssignLoadGlobalsHOL {width : Nat} [NeZero width] {σ : Type} :
    ∀ (ns : List Nat) (t : CrepSemHOLState width σ) (a : BitVec 5),
      ns.Nodup ∧ a.toNat + ns.length ≤ 32 ∧
      (∀ n, n ∈ ns → t.locals.lookup n ≠ none) ∧
      (∀ n, n ∈ (List.range ns.length).map (fun x => a + BitVec.ofNat 5 x) →
        t.globals.lookup n ≠ none) →
      evalCrepSemHOLProgExact t
          (crepNestedSeqHOL (List.zipWith .assign ns (loadGlobalsHOL a ns.length))) =
        (none, { t with
          locals := t.locals.updateListEq
            (ns.zip (((List.range ns.length).map (fun x => a + BitVec.ofNat 5 x)).map
              (fun n => holThe (t.globals.lookup n)))) }) := by
  intro ns
  induction ns with
  | nil =>
      intro t a _
      simp only [List.length_nil, List.range_zero, List.map_nil, loadGlobalsHOL,
        List.zipWith_nil_left, crepNestedSeqHOL, List.zip_nil_right]
      rw [evalCrepSemHOLProgExact_skip]
      congr 1
  | cons h ns ih =>
      intro t a ⟨hnd, hbound, hloc, hglob⟩
      obtain ⟨hnn, hndTail⟩ := List.nodup_cons.mp hnd
      simp only [List.length_cons] at hbound hglob
      have haddr : (List.range (ns.length + 1)).map (fun x => a + BitVec.ofNat 5 x) =
          a :: (List.range ns.length).map (fun x => (a + 1) + BitVec.ofNat 5 x) :=
        genlistAddrs_succ a ns.length
      have hglobA : t.globals.lookup a ≠ none := by
        apply hglob
        rw [haddr]
        simp
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hglobA
      obtain ⟨old, hold⟩ := Option.ne_none_iff_exists'.mp
        (hloc h (by simp))
      have hglobTail : ∀ n, n ∈ (List.range ns.length).map
          (fun x => (a + 1) + BitVec.ofNat 5 x) → t.globals.lookup n ≠ none := by
        intro n hn
        apply hglob
        rw [haddr]
        exact List.mem_cons_of_mem a hn
      have hlocTail : ∀ m, m ∈ ns → (t.locals.updateEq (h, w)).lookup m ≠ none := by
        intro m hm
        have hmn : m ≠ h := fun heq => hnn (heq ▸ hm)
        rw [lookup_updateEq_ne t.locals h w m hmn]
        exact hloc m (List.mem_cons_of_mem h hm)
      have hb : (a + 1).toNat + ns.length ≤ 32 := by
        have h1 : (1 : BitVec 5).toNat = 1 := rfl
        rw [BitVec.toNat_add, h1]
        omega
      have hrhs : ((List.range (ns.length + 1)).map (fun x => a + BitVec.ofNat 5 x)).map
            (fun n => holThe (t.globals.lookup n)) =
          w :: ((List.range ns.length).map (fun x => (a + 1) + BitVec.ofNat 5 x)).map
            (fun n => holThe (t.globals.lookup n)) := by
        rw [haddr, List.map_cons, hw]
        simp only [holThe]
      simp only [List.length_cons, loadGlobalsHOL, List.zipWith_cons_cons, crepNestedSeqHOL]
      rw [evalCrepSemHOLProgExact_seq_holShape, evalCrepSemHOLProgExact_assign_holShape]
      simp only [evalCrepSemHOLExp, hw, hold]
      rw [if_pos trivial]
      rw [hrhs, List.zip_cons_cons, updateListEq_cons']
      rw [ih { t with locals := t.locals.updateEq (h, w) } (a + 1)
        ⟨hndTail, hb, hlocTail, hglobTail⟩]

end Flapjack
