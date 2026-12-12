module

public import Flapjack.Compiler.Backend.BviTailrec.Proofs.ScanTotal
public import Flapjack.Compiler.Backend.BviTailrec.Proofs.TermCorrespondence
public import Flapjack.Compiler.Backend.BviTailrec.Proofs.HasRecCorrespondence
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Correspondence between source-shaped and executed tail-recursion scans. -/
namespace Flapjack.Compiler.Backend.BviTailrec
open Bvi

mutual
/-- A singleton list scan returns exactly the source single-expression scan. -/
theorem scanExpr_single (ctx : List ValueType) (loc : Nat) (e : Exp) :
    scanExpr ctx loc [e] = [scanSing ctx loc e] := by
  cases e with
  | ifThenElse cond yes no =>
    rw [scanExpr.eq_def, scanSing.eq_def]
    try dsimp only
    rw [scanExpr_single ctx loc cond]
    try dsimp only
    rw [scanExpr_single _ loc yes, scanExpr_single _ loc no]
    rfl
  | «let» xs body =>
    rw [scanExpr.eq_def, scanSing.eq_def]
    try dsimp only
    rw [scanExpr_list ctx loc xs]
    rw [scanExpr_single _ loc body]
    cases last : (scanList ctx loc xs).getLast? with
    | none => rfl
    | some s => obtain ⟨a, b, c, d⟩ := s; rfl
  | tick body =>
    rw [scanExpr.eq_def, scanSing.eq_def]
    try dsimp only
    exact scanExpr_single ctx loc body
  | var n => rw [scanExpr.eq_def]
  | force a n => rw [scanExpr.eq_def]
  | op op xs => rw [scanExpr.eq_def]
  | raise e => rw [scanExpr.eq_def]
  | call a b c d => rw [scanExpr.eq_def]
  | «return» xs => rw [scanExpr.eq_def]
  | letCall a b c d e => rw [scanExpr.eq_def]
termination_by sizeOf e

/-- The source list traversal agrees with the context-threaded list scan. -/
theorem scanExpr_list (ctx : List ValueType) (loc : Nat) (xs : List Exp) :
    scanExpr ctx loc xs = scanList ctx loc xs := by
  cases xs with
  | nil => rw [scanExpr.eq_def, scanList.eq_def]
  | cons x xs =>
    cases xs with
    | nil =>
      rw [scanExpr_single, scanList.eq_def]
      dsimp only
      rw [scanList.eq_def]
    | cons y ys =>
      rw [scanExpr.eq_def, scanList.eq_def]
      try dsimp only
      rw [scanExpr_single ctx loc x]
      try dsimp only
      rw [scanExpr_list _ loc (y :: ys)]
      rfl
termination_by sizeOf xs
end

/-- The list scan agrees with both source singleton and list traversals. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "scan_expr_eq"]
theorem scanExpr_eq :
    (∀ e ctx loc, scanExpr ctx loc [e] = [scanSing ctx loc e]) ∧
    (∀ es ctx loc, scanExpr ctx loc es = scanList ctx loc es) := by
  exact ⟨fun e ctx loc => scanExpr_single ctx loc e,
    fun es ctx loc => scanExpr_list ctx loc es⟩

/-- Refining an optional index never changes the context length. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "try_update_LENGTH"]
theorem tryUpdate_length (ty : ValueType) (idx : Option Nat) (ctx : List ValueType) :
    (tryUpdate ty idx ctx).length = ctx.length := by
  cases idx with
  | none => rfl
  | some n => simp only [tryUpdate]; split <;> simp

/-- Refining both operands never changes the context length. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "update_context_LENGTH"]
theorem updateContext_length (ty : ValueType) (ctx : List ValueType) (x y : Exp) :
    (updateContext ty ctx x y).length = ctx.length := by
  simp [updateContext, update, tryUpdate_length]

/-- Scanning operands produces one result per input expression. -/
theorem scanList_length (ctx : List ValueType) (loc : Nat) (xs : List Exp) :
    (scanList ctx loc xs).length = xs.length := by
  induction xs generalizing ctx with
  | nil => rw [scanList.eq_def]; rfl
  | cons x xs ih =>
    rw [scanList.eq_def]
    simp only [List.length_cons]
    rw [ih]

/-- The source-shaped list scan preserves the input length. -/
theorem scanExpr_length (ctx : List ValueType) (loc : Nat) (xs : List Exp) :
    (scanExpr ctx loc xs).length = xs.length := by
  rw [scanExpr_list, scanList_length]

/-- HOL `scan_expr_not_nil`: the singleton scan is never the empty list. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "scan_expr_not_nil"]
theorem scanExpr_not_nil (x : Exp) (ts : List ValueType) (loc : Nat) :
    scanExpr ts loc [x] ≠ [] := by
  rw [scanExpr_single]
  simp

/-- HOL `LENGTH_scan_expr`: the source-shaped list scan preserves the input
length. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "LENGTH_scan_expr"]
theorem scanExpr_length_hol (ts : List ValueType) (loc : Nat) (xs : List Exp) :
    (scanExpr ts loc xs).length = xs.length := scanExpr_length ts loc xs

/-- HOL `scan_expr_SING`: the singleton list of the head of a singleton scan is
that scan. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "scan_expr_SING"]
theorem scanExpr_SING (x : Exp) (ts : List ValueType) (loc : Nat) :
    [@Flapjack.holHd (List ValueType × ValueType × Bool × Option AssocOp)
        ⟨([], .any, false, none)⟩ (scanExpr ts loc [x])] = scanExpr ts loc [x] := by
  rw [scanExpr_single]
  simp [Flapjack.holHd]

/-- HOL `scan_expr_HD_SING`: the head of a singleton scan is `y` exactly when
the scan is the singleton list of `y`. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "scan_expr_HD_SING"]
theorem scanExpr_HD_SING (x : Exp) (ts : List ValueType) (loc : Nat)
    (y : List ValueType × ValueType × Bool × Option AssocOp) :
    @Flapjack.holHd (List ValueType × ValueType × Bool × Option AssocOp)
        ⟨([], .any, false, none)⟩ (scanExpr ts loc [x]) = y ↔
      scanExpr ts loc [x] = [y] := by
  rw [scanExpr_single]
  simp [Flapjack.holHd]

mutual
/-- A single scan preserves the length of the inferred context. -/
theorem scanSing_context_length (ctx : List ValueType) (loc : Nat) (e : Exp) :
    (scanSing ctx loc e).1.length = ctx.length := by
  cases e with
  | ifThenElse cond yes no =>
    rw [scanSing.eq_def]
    dsimp only
    have hc := scanSing_context_length ctx loc cond
    have hy := scanSing_context_length (scanSing ctx loc cond).1 loc yes
    have hn := scanSing_context_length (scanSing ctx loc cond).1 loc no
    simp only [List.length_map, List.length_zip]
    omega
  | «let» xs body =>
    rw [scanSing.eq_def]
    dsimp only
    generalize hscans : scanList ctx loc xs = scans
    cases last : scans.getLast? with
    | none =>
      simp only
      have length := scanSing_context_length
        ((scans.map fun (_, ty, _, _) => ty) ++ ctx) loc body
      simp only [List.length_append, List.length_map] at length
      simp only [List.length_drop]
      omega
    | some entry =>
      have entryLength : entry.1.length = ctx.length := by
        apply scanList_context_length ctx loc xs entry
        rw [hscans]
        exact List.mem_of_getLast? last
      obtain ⟨a, b, c, d⟩ := entry
      change a.length = ctx.length at entryLength
      simp only
      have length := scanSing_context_length
        ((scans.map fun (_, ty, _, _) => ty) ++ a) loc body
      simp only [List.length_append, List.length_map] at length
      simp only [List.length_drop]
      omega
  | tick body =>
    rw [scanSing.eq_def]
    exact scanSing_context_length ctx loc body
  | op op xs =>
    rw [scanSing.eq_def]
    dsimp only
    cases h : fromOp op == .noop with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases check : (checkOp ctx (fromOp op) loc (.op op xs)).isSome <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      cases termResult : term ctx (opType (fromOp op)) (.op op xs) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      cases xs with
      | nil => rfl
      | cons x xs => cases xs with
        | nil => rfl
        | cons y ys => cases ys <;> simp [updateContext_length]
    | true =>
      simp only [↓reduceIte]
      cases arg : argType op == .int <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · cases xs with
        | nil =>
          cases op <;> try rfl
          case blockOp operation => cases operation <;> (try simp) <;> (try split) <;> rfl
        | cons x xs => cases xs with
          | nil =>
            cases op <;> try rfl
            case blockOp operation => cases operation <;> (try simp) <;> (try split) <;> rfl
          | cons y ys =>
            cases op <;> try rfl
            case blockOp operation => cases operation <;> (try simp) <;> (try split) <;> rfl
      · cases xs with
        | nil => cases c : isConst op <;> simp
        | cons x xs => cases xs with
          | nil => cases c : isConst op <;> simp
          | cons y ys => cases ys <;> cases c : isConst op <;> simp [updateContext_length]
  | var n => rw [scanSing.eq_def]
  | force l n => rw [scanSing.eq_def]
  | raise e => rw [scanSing.eq_def]
  | call a b c d => rw [scanSing.eq_def]
  | «return» xs => rw [scanSing.eq_def]
  | letCall a b c d e => rw [scanSing.eq_def]
termination_by sizeOf e

/-- Every context in a list scan has the input context's length. -/
theorem scanList_context_length (ctx : List ValueType) (loc : Nat) (xs : List Exp)
    (entry : List ValueType × ValueType × Bool × Option AssocOp)
    (mem : entry ∈ scanList ctx loc xs) : entry.1.length = ctx.length := by
  cases xs with
  | nil => rw [scanList.eq_def] at mem; simp at mem
  | cons x xs =>
    rw [scanList.eq_def] at mem
    dsimp only at mem
    simp only [List.mem_cons] at mem
    rcases mem with same | tail
    · subst entry; exact scanSing_context_length ctx loc x
    · exact (scanList_context_length _ loc xs entry tail).trans (scanSing_context_length ctx loc x)
termination_by sizeOf xs
end

/-- The last member of a list satisfies a predicate that holds throughout it. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "EVERY_LAST1"]
theorem every_last1 {α : Type} {P : α → Prop} (xs : List α) (y : α)
    (premises : (∀ x ∈ xs, P x) ∧ xs.getLast? = some y) : P y := by
  exact premises.1 y (List.mem_of_getLast? premises.2)

/-- Every context produced by the scan has the input context's length. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "scan_expr_LENGTH"]
theorem scanExpr_context_length (ctx : List ValueType) (loc : Nat) (xs : List Exp)
    (ys : List (List ValueType × ValueType × Bool × Option AssocOp))
    (scan : scanExpr ctx loc xs = ys) : ∀ entry ∈ ys, entry.1.length = ctx.length := by
  intro entry mem
  rw [← scan, scanExpr_list] at mem
  exact scanList_context_length ctx loc xs entry mem

/-- The optional last element is absent exactly for an empty list. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "LAST1_thm"]
theorem last1_none_iff {α : Type} (xs : List α) : xs.getLast? = none ↔ xs = [] :=
  List.getLast?_eq_none_iff

/-- The source `LAST1` clause set, rendered by the standard optional last
    element. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "LAST1_def"]
theorem last1_eq {α : Type} :
    (([].getLast? : Option α) = none) ∧
      (∀ x : α, ([x].getLast? : Option α) = some x) ∧
      (∀ (x : α) (v3 : List α) (v2 : α),
        (x :: v2 :: v3).getLast? = (v2 :: v3).getLast?) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x
    rfl
  · intro x v3 v2
    rfl

/-- Every recognized accumulator operator round-trips to its source BVI
operation. -/
theorem toOp_fromOp (op : ClosLang.Op) (recognized : fromOp op ≠ .noop) : toOp (fromOp op) = op := by
  cases op <;> try (simp_all [fromOp, toOp])
  case intOp operation => cases operation <;> simp_all
  case blockOp operation => cases operation <;> simp_all

/-- Classifying an accumulator operation after conversion recovers it. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "from_op_to_op"]
theorem fromOp_toOp (assoc : AssocOp) : fromOp (toOp assoc) = assoc := by
  cases assoc <;> rfl

/-- Candidate analysis agrees with the source check on each operation
recognized by `fromOp`. -/
theorem checkOpFuel_eq_recognized (fuel : Nat) (ctx : List ValueType) (op : ClosLang.Op)
    (loc : Nat) (args : List Exp) (recognized : fromOp op ≠ .noop) :
    checkOpFuel fuel ctx (fromOp op) loc args = some (checkOp ctx (fromOp op) loc (.op op args)) := by
  have opEq := toOp_fromOp op recognized
  simpa only [opEq] using checkOpFuel_eq fuel ctx (fromOp op) loc args recognized

/-- The operation branch of the executed scan agrees with the source scan
whenever it returns. -/
theorem scanFuel_op_eq (fuel : Nat) (ctx : List ValueType) (loc : Nat)
    (op : ClosLang.Op) (args : List Exp)
    (result : List ValueType × ValueType × Bool × Option AssocOp)
    (run : scanFuel (fuel + 1) ctx loc (.op op args) = some result) :
    result = scanSing ctx loc (.op op args) := by
  have same : scanFuel (fuel + 1) ctx loc (.op op args) = some (scanSing ctx loc (.op op args)) := by
    rw [scanFuel.eq_def, scanSing.eq_def]
    dsimp only
    cases assoc : fromOp op with
    | noop =>
      simp only [BEq.beq, instBEqAssocOp.beq, AssocOp.ctorIdx]
      cases args with
      | nil => cases op <;> simp_all [apply_ite] <;> split <;> simp_all
      | cons x xs => cases xs with
        | nil => simp_all [apply_ite]
        | cons y ys => cases ys <;> simp_all [apply_ite]
    | plus | times | append =>
      have recognized : fromOp op ≠ .noop := by rw [assoc]; decide
      have checked := checkOpFuel_eq_recognized fuel ctx op loc args recognized
      rw [assoc] at checked
      simp only [BEq.beq, instBEqAssocOp.beq, AssocOp.ctorIdx,
        checked, termBounded_eq, bind, Option.bind, pure]
      cases check : checkOp ctx _ loc (.op op args) <;> cases termResult : term ctx _ (.op op args) <;>
        cases args with
        | nil => simp_all
        | cons x xs => cases xs with
          | nil => simp_all
          | cons y ys => cases ys <;> simp_all
  rw [same] at run
  exact (Option.some.inj run).symm

/-- Successful fuel-bounded scans return the source-shaped scan results. -/
theorem scanFuel_correspondence (fuel : Nat) :
    (∀ ctx loc e result, scanFuel fuel ctx loc e = some result → result = scanSing ctx loc e) ∧
    (∀ ctx loc xs result, scanListFuel fuel ctx loc xs = some result → result = scanList ctx loc xs) := by
  induction fuel with
  | zero =>
    constructor
    · intro ctx loc e result run
      simp [scanFuel] at run
    · intro ctx loc xs result run
      cases xs <;> simp_all [scanListFuel, scanList.eq_def]
  | succ fuel ih =>
    constructor
    · intro ctx loc e result run
      cases e with
      | op op args => exact scanFuel_op_eq fuel ctx loc op args result run
      | ifThenElse cond yes no =>
        cases hc : scanFuel fuel ctx loc cond with
        | none => simp [scanFuel, hc] at run
        | some c =>
          have ceq := ih.1 ctx loc cond c hc
          subst c
          cases hy : scanFuel fuel (scanSing ctx loc cond).1 loc yes with
          | none => simp [scanFuel, hc, hy] at run
          | some y =>
            have yeq := ih.1 (scanSing ctx loc cond).1 loc yes y hy
            subst y
            cases hn : scanFuel fuel (scanSing ctx loc cond).1 loc no with
            | none => simp [scanFuel, hc, hy, hn] at run
            | some n =>
              have neq := ih.1 (scanSing ctx loc cond).1 loc no n hn
              subst n
              rw [scanSing.eq_def]
              simpa [scanFuel, hc, hy, hn] using run.symm
      | «let» xs body =>
        cases hs : scanListFuel fuel ctx loc xs with
        | none => simp [scanFuel, hs] at run
        | some scans =>
          have seq := ih.2 ctx loc xs scans hs
          subst scans
          simp only [scanFuel, hs, bind, Option.bind, pure] at run
          generalize hb : scanFuel fuel _ loc body = answer at run
          cases answer with
          | none => simp at run
          | some b =>
            have beq := ih.1 _ loc body b hb
            subst b
            rw [scanSing.eq_def]
            simpa using run.symm
      | tick body =>
        rw [scanSing.eq_def]
        exact ih.1 ctx loc body result run
      | var n => simpa [scanFuel, scanSing.eq_def] using run.symm
      | force b n => simpa [scanFuel, scanSing.eq_def] using run.symm
      | raise e => simpa [scanFuel, scanSing.eq_def] using run.symm
      | call a b c d => simpa [scanFuel, scanSing.eq_def] using run.symm
      | «return» xs => simpa [scanFuel, scanSing.eq_def] using run.symm
      | letCall a b c d e => simpa [scanFuel, scanSing.eq_def] using run.symm
    · intro ctx loc xs result run
      cases xs with
      | nil => simpa [scanListFuel, scanList.eq_def] using run.symm
      | cons x xs =>
        cases hx : scanFuel fuel ctx loc x with
        | none => simp [scanListFuel, hx] at run
        | some head =>
          have heq := ih.1 ctx loc x head hx
          subst head
          cases ht : scanListFuel fuel (scanSing ctx loc x).1 loc xs with
          | none => simp [scanListFuel, hx, ht] at run
          | some tail =>
            have teq := ih.2 (scanSing ctx loc x).1 loc xs tail ht
            subst tail
            rw [scanList.eq_def]
            simpa [scanListFuel, hx, ht] using run.symm

/-- Retrying with structural fuel computes the source expression scan. -/
theorem scanBounded_eq (fuel : Nat) (ctx : List ValueType) (loc : Nat) (e : Exp) :
    scanBounded fuel ctx loc e = some (scanSing ctx loc e) := by
  cases h : scanFuel fuel ctx loc e with
  | some result =>
    have eq := (scanFuel_correspondence fuel).1 ctx loc e result h
    subst result
    simp [scanBounded, h]
  | none =>
    have bound : expBudget e < max fuel (expBudget e + 1) := by omega
    obtain ⟨result, done⟩ := scanFuel_succeeds (max fuel (expBudget e + 1)) ctx loc e bound
    have eq := (scanFuel_correspondence _).1 ctx loc e result done
    subst result
    simp [scanBounded, h, done]

/-- Retrying with structural fuel computes the source list scan. -/
theorem scanListBounded_eq (fuel : Nat) (ctx : List ValueType) (loc : Nat) (xs : List Exp) :
    scanListBounded fuel ctx loc xs = some (scanList ctx loc xs) := by
  cases h : scanListFuel fuel ctx loc xs with
  | some result =>
    have eq := (scanFuel_correspondence fuel).2 ctx loc xs result h
    subst result
    simp [scanListBounded, h]
  | none =>
    have bound : listBudget xs < max fuel (listBudget xs + 1) := by omega
    obtain ⟨result, done⟩ := scanListFuel_succeeds (max fuel (listBudget xs + 1)) ctx loc xs bound
    have eq := (scanFuel_correspondence _).2 ctx loc xs result done
    subst result
    simp [scanListBounded, h, done]

/-- Flapjack's single-expression form of the source rewrite decision. The
source definition uses a singleton list scan; this form uses `scanSing`. -/
def checkExpSingle (loc arity : Nat) (e : Exp) : Option AssocOp :=
  if !hasRec1 loc e then none else
    let (_, ty, _, op) := scanSing (List.replicate arity .any) loc e
    match op with
    | some o => if ty == opType o then some o else none
    | none => none

/-- Source-shaped candidate decision using the original list-based scan. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "check_exp_def"]
def checkExpOriginal (loc arity : Nat) (e : Exp) : Option AssocOp :=
  if !hasRec1 loc e then none else
    match scanExpr (List.replicate arity .any) loc [e] with
    | [] => none
    | (_, ty, _, op) :: _ =>
      match op with
      | some o => if ty == opType o then some o else none
      | none => none

/-- The source's list-based decision and its singleton form agree. -/
theorem checkExpOriginal_eq (loc arity : Nat) (e : Exp) :
    checkExpOriginal loc arity e = checkExpSingle loc arity e := by
  simp [checkExpOriginal, checkExpSingle, scanExpr_single]

/-- Boolean equality on the source type abstraction agrees with equality; the
datatype carries `BEq` without `LawfulBEq`, so this is checked by cases. -/
private theorem valueType_beq_true (a b : ValueType) : (a == b) = true ↔ a = b := by
  cases a
  all_goals
    cases b
    all_goals decide

/-- Boolean inequality on the source type abstraction agrees with inequality. -/
private theorem valueType_bne_true (a b : ValueType) : (a != b) = true ↔ a ≠ b := by
  cases a
  all_goals
    cases b
    all_goals decide

/-- HOL `check_exp_eq`: the source decision, restated with the singleton scan
and the singleton recursion test. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "check_exp_eq"]
theorem checkExp_eq (loc arity : Nat) (exp : Exp) :
    checkExpOriginal loc arity exp =
      (if !hasRecSing loc exp then none else
        let context := List.replicate arity .any
        match scanSing context loc exp with
        | (_, ty, _, opr) =>
          match opr with
          | none => none
          | some op => if ty != opType op then none else some op) := by
  rw [checkExpOriginal_eq, checkExpSingle]
  simp only [hasRec1, hasRec_sing_eq]
  generalize hs : scanSing (List.replicate arity .any) loc exp = s
  obtain ⟨ts, ty, r, opr⟩ : List ValueType × ValueType × Bool × Option AssocOp := s
  cases opr with
  | none => simp
  | some o =>
    cases ty
    all_goals
      cases o
      all_goals simp [opType, valueType_beq_true, valueType_bne_true]

/-- HOL `check_exp_SOME_simp`: the source decision returns `SOME op` exactly
when the expression recurses into `loc` and its singleton scan reports `op`
with the operation's type. -/
@[hol "cakeml/compiler/backend/bvi_tailrecScript.sml" "check_exp_SOME_simp"]
theorem checkExp_SOME_simp (loc arity : Nat) (expr : Exp) (op : AssocOp) :
    checkExpOriginal loc arity expr = some op ↔
      ∃ (ts : List ValueType) (ty : ValueType) (r : Bool),
        hasRec1 loc expr = true ∧
          scanExpr (List.replicate arity .any) loc [expr] = [(ts, ty, r, some op)] ∧
          ty = opType op := by
  simp only [checkExpOriginal, scanExpr_single]
  by_cases h : hasRec1 loc expr = true
  · simp only [h, Bool.not_true]
    generalize hs : scanSing (List.replicate arity .any) loc expr = s
    obtain ⟨ts, ty, r, opr⟩ : List ValueType × ValueType × Bool × Option AssocOp := s
    cases opr with
    | none => simp
    | some o =>
      cases ty
      all_goals
        cases op
        all_goals
          cases o
          all_goals simp [opType, valueType_beq_true]
  · simp [h]

/-- The executed decision computes the source-shaped single-expression
decision for every fuel value. -/
theorem checkExpFuel_eq (fuel loc arity : Nat) (e : Exp) :
    checkExpFuel fuel loc arity e = some (checkExpSingle loc arity e) := by
  simp [checkExpFuel, checkExpSingle, hasRecBounded_eq_hasRec1, scanBounded_eq]
  split <;> simp_all
  split <;> simp_all

/-- A singleton scan satisfies a predicate exactly when its HOL head does. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "scan_expr_EVERY_SING"]
theorem scanExpr_every_single
    (P : (List ValueType × ValueType × Bool × Option AssocOp) → Bool)
    (ts : List ValueType) (loc : Nat) (x : Exp) :
    (scanExpr ts loc [x]).all P = true ↔
      P (@Flapjack.holHd _ ⟨([], .any, false, none)⟩ (scanExpr ts loc [x])) = true := by
  rw [scanExpr_single]
  simp [Flapjack.holHd]

end Flapjack.Compiler.Backend.BviTailrec
