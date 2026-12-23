module

public import Flapjack.Compiler.Backend.BviTailrec.Proofs.RewriteCorrespondence
public import Flapjack.Compiler.Backend.Semantics.BvlSem.Value
public import Flapjack.Compiler.Backend.BvlToBvi.Proofs.ListLengthStub
public import Mathlib.Data.List.Forall2

@[expose] public section

/-! Value and environment relations used by the source tail-recursion proof. -/
namespace Flapjack.Compiler.Backend.BviTailrec
open BvlSem
open Flapjack.Compiler.Backend.BackendCommon

namespace TermEvaluationCarrier
/-- The BVI reference-map carrier roundtrips through its finite-support view. -/
theorem holFmapAsFiniteSupportWitness {C F : Type} :
    (∀ s : BviSem.BviStateBroad C F, (BviSem.BviState.ofBroad s).toBroad = s) ∧
      (∀ s : BviSem.BviState C F, BviSem.BviState.ofBroad s.toBroad = s) :=
  BviSem.holFmapAsFiniteSupportWitness
end TermEvaluationCarrier

/-- The inferred type context is sound for each value in the environment. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "ty_rel_def"]
def tyRel (env : List Value) (types : List ValueType) : Prop :=
  List.Forall₂ (fun value ty =>
    (ty = .int → ∃ k, value = .number k) ∧
    (ty = .list → ∃ ys, valueToList value = some ys)) env types

/-- Value of the identity expression for each accumulator operation. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "op_id_val_def"]
def opIdValue : AssocOp → Value
  | .plus => .number 0
  | .times => .number 1
  | .append => .block nilTag []
  | .noop => .number 6333

/-- The source environment relation, using optional lookup for its bounded
accumulator position. The source uses `EL`; the bound makes the lookup total. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "env_rel_def"]
def envRel (ty : ValueType) (optimized : Bool) (acc : Nat)
    (env1 env2 : List Value) : Prop :=
  env1 <+: env2 ∧
    (optimized = true → env1.length = acc ∧ acc < env2.length ∧
      match ty with
      | .int => ∃ k, env2[acc]? = some (.number k)
      | .list => ∃ value ys, env2[acc]? = some value ∧ valueToList value = some ys
      | .any => False)

/-- Decoding the source list encoding returns the original elements. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "list_to_v_simp"]
theorem listToValue_decode (xs : List Value) : valueToList (listToValue xs) = some xs :=
  valueToList_listToValue xs

/-- A successfully decoded list is the corresponding canonical encoding. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "list_to_v_imp"]
theorem listToValue_of_decode (x : Value) (xs : List Value)
    (h : valueToList x = some xs) : listToValue xs = x :=
  Flapjack.Compiler.Backend.BvlSem.listToValue_valueToList x xs h

/-- A sound type context has exactly one entry per environment value. -/
theorem tyRel_length {env : List Value} {types : List ValueType} (h : tyRel env types) :
    env.length = types.length := h.length_eq

/-- A context lookup identifies an environment value satisfying its inferred
type. This is auxiliary infrastructure for the term-evaluation cases. -/
theorem tyRel_lookup {env : List Value} {types : List ValueType} (h : tyRel env types)
    (n : Nat) (ty : ValueType) (found : types[n]? = some ty) :
    ∃ value, env[n]? = some value ∧
      (ty = .int → ∃ k, value = .number k) ∧
      (ty = .list → ∃ ys, valueToList value = some ys) := by
  induction h generalizing n ty with
  | nil => simp at found
  | @cons value head env types hhead htail ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst ty
      exact ⟨value, rfl, hhead⟩
    | succ n =>
      simp only [List.getElem?_cons_succ] at found ⊢
      exact ih n ty found

/-- A value satisfies the semantic obligations of an inferred type. This is
Flapjack infrastructure for context-refinement proofs. -/
def valueMatchesType (value : Value) (ty : ValueType) : Prop :=
  (ty = .int → ∃ k, value = .number k) ∧
  (ty = .list → ∃ ys, valueToList value = some ys)

/-- Replacing a context entry by a type known to hold of the corresponding
environment value preserves the type relation. -/
theorem tyRel_set {env : List Value} {types : List ValueType} (related : tyRel env types)
    (n : Nat) (value : Value) (ty : ValueType) (lookup : env[n]? = some value)
    (typed : valueMatchesType value ty) : tyRel env (types.set n ty) := by
  induction related generalizing n with
  | nil => simp at lookup
  | @cons v t vs ts head tail ih =>
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lookup
      subst value
      simp only [List.set_cons_zero]
      exact .cons typed tail
    | succ n =>
      simp only [List.getElem?_cons_succ] at lookup
      simp only [List.set_cons_succ]
      exact .cons head (ih n lookup)

/-- Refining an operand's variable type preserves the environment relation
when that variable's value satisfies the new type. -/
theorem tyRel_update {env : List Value} {types : List ValueType} (related : tyRel env types)
    (ty : ValueType) (e : Bvi.Exp)
    (sound : ∀ n, e = .var n → ∃ value, env[n]? = some value ∧ valueMatchesType value ty) :
    tyRel env (update ty e types) := by
  cases e with
  | var n =>
    simp only [update, indexOf, tryUpdate]
    split
    · obtain ⟨value, lookup, typed⟩ := sound n rfl
      exact tyRel_set related n value ty lookup typed
    · exact related
  | _ => exact related

/-- If an operand evaluates to a value of the inferred type, refining its
variable entry preserves the type relation. -/
theorem tyRel_update_of_evaluation {C F : Type} {env : List Value} {types : List ValueType}
    (related : tyRel env types) (ty : ValueType) (e : Bvi.Exp)
    (state next : BviSem.BviState C F) (value : Value)
    (run : BviSem.evaluate [e] env state = (.val [value], next))
    (typed : valueMatchesType value ty) : tyRel env (update ty e types) := by
  apply tyRel_update related ty e
  intro n equal
  subst e
  cases lookup : env[n]? with
  | none => simp [BviSem.evaluate, lookup] at run
  | some actual =>
    have same : actual = value := by simpa [BviSem.evaluate, lookup] using congrArg Prod.fst run
    subst actual
    exact ⟨value, rfl, typed⟩

/-- The scan's two-operand context refinement remains sound after successful
evaluations whose results have the inferred type. -/
theorem tyRel_updateContext_of_evaluation {C F : Type} {env : List Value} {types : List ValueType}
    (related : tyRel env types) (ty : ValueType) (x y : Bvi.Exp)
    (stateX nextX stateY nextY : BviSem.BviState C F) (vx vy : Value)
    (runX : BviSem.evaluate [x] env stateX = (.val [vx], nextX))
    (runY : BviSem.evaluate [y] env stateY = (.val [vy], nextY))
    (typedX : valueMatchesType vx ty) (typedY : valueMatchesType vy ty) :
    tyRel env (updateContext ty types x y) := by
  exact tyRel_update_of_evaluation
    (tyRel_update_of_evaluation related ty x stateX nextX vx runX typedX)
    ty y stateY nextY vy runY typedY

/-- A successful environment lookup has a corresponding type-context entry
that describes the looked-up value. -/
theorem tyRel_lookup_value {env : List Value} {types : List ValueType} (related : tyRel env types)
    (n : Nat) (value : Value) (lookup : env[n]? = some value) :
    ∃ ty, types[n]? = some ty ∧ valueMatchesType value ty := by
  have bound : n < types.length := by
    rw [← tyRel_length related]
    exact (List.getElem?_eq_some_iff.mp lookup).1
  have found : types[n]? = some types[n] := by simp [bound]
  obtain ⟨actual, get, int, list⟩ := tyRel_lookup related n types[n] found
  have same : actual = value := Option.some.inj (get.symm.trans lookup)
  subst actual
  exact ⟨types[n], found, int, list⟩

/-- Variable case of the source scan type-soundness invariant. The evaluator
is not yet source-reviewed, so this supporting case is untagged. -/
theorem scanExpr_var_sound {C F : Type} (ts : List ValueType) (loc n : Nat)
    (env : List Value) (state next : BviSem.BviState C F) (value : Value)
    (related : tyRel env ts)
    (run : BviSem.evaluate [.var n] env state = (.val [value], next)) :
    (∀ entry ∈ scanExpr ts loc [.var n], tyRel env entry.1) ∧
      tyRel [value] ((scanExpr ts loc [.var n]).map fun (_, ty, _, _) => ty) := by
  have lookup : env[n]? = some value := by
    cases get : env[n]? with
    | none => simp [BviSem.evaluate, get] at run
    | some actual =>
      have same : actual = value := by simpa [BviSem.evaluate, get] using congrArg Prod.fst run
      simp [same]
  obtain ⟨ty, found, typed⟩ := tyRel_lookup_value related n value lookup
  rw [scanExpr_single, scanSing.eq_def]
  simp only [found, Option.getD_some, List.mem_singleton, forall_eq, List.map_cons, List.map_nil]
  exact ⟨related, .cons typed .nil⟩

/-- A small integer constant evaluates to its integer value without changing
the BVI state. This is untagged pending evaluator and dispatcher review. -/
theorem evaluate_smallInt {C F : Type} (k : Int) (small : smallEnoughInt k)
    (env : List Value) (state : BviSem.BviState C F) :
    BviSem.evaluate [.op (.intOp (.const k)) []] env state = (.val [.number k], state) := by
  simp [BviSem.evaluate, BviSem.fixClock, BviSem.doApp, BviSem.doAppFallback,
    BviSem.doAppAux, small]

/-- Arithmetic operators accepted by the integer-term checker return an
integer and preserve the state for two integer operands. -/
theorem doApp_arith {C F : Type} (op : ClosLang.IntOp) (a b : Int)
    (allowed : isArith (.intOp op) = true) :
    ∃ integer, ∀ state : BviSem.BviState C F,
      BviSem.doApp (.intOp op) [.number a, .number b] state = (.val (.number integer, state)) := by
  cases op <;> simp [isArith] at allowed
  case add =>
    refine ⟨a + b, ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]

  case sub =>
    refine ⟨a - b, ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]
  case mult =>
    refine ⟨a * b, ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]

/-- Source list constructors preserve the state. -/
theorem doApp_cons {C F : Type} (head tail : Value) (state : BviSem.BviState C F) :
    BviSem.doApp (.blockOp (.cons 0)) [head, tail] state =
      .val (.block 0 [head, tail], state) := by
  simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
    BvlSem.applyBlock, BviSem.fromBvl_toBvl]

/-- Source list append decodes both inputs, concatenates them, and preserves
the state. -/
theorem doApp_append {C F : Type} (left right : Value) (xs ys : List Value)
    (leftList : valueToList left = some xs) (rightList : valueToList right = some ys)
    (state : BviSem.BviState C F) :
    BviSem.doApp (.blockOp .listAppend) [left, right] state =
      .val (listToValue (xs ++ ys), state) := by
  simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
    BvlSem.applyBlock, leftList, rightList, BviSem.fromBvl_toBvl]

/-- Integer relations accepted by the term checker return a value and leave
the BVI state unchanged. -/
theorem doApp_relation {C F : Type} (op : ClosLang.IntOp) (a b : Int)
    (allowed : isRel (.intOp op) = true) :
    ∃ value, ∀ state : BviSem.BviState C F,
      BviSem.doApp (.intOp op) [.number a, .number b] state = .val (value, state) := by
  cases op <;> simp [isRel] at allowed
  case less =>
    refine ⟨boolValue (decide (a < b)), ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]
  case lessEq =>
    refine ⟨boolValue (decide (a ≤ b)), ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]
  case greater =>
    refine ⟨boolValue (decide (a > b)), ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]
  case greaterEq =>
    refine ⟨boolValue (decide (a ≥ b)), ?_⟩
    intro state
    simp [BviSem.doApp, BviSem.doAppFallback, BviSem.doAppAux, BvlSem.doApp,
      BvlSem.applyNumeric, BvlSem.doIntApp, BviSem.fromBvl_toBvl]

/-- Every accepted integer term evaluates to the same integer in every BVI
state and leaves that state unchanged. Untagged pending evaluator review. -/
theorem termInt_total {C F : Type} (ts : List ValueType) (e : Bvi.Exp) (env : List Value)
    (accepted : termInt ts e = true) (related : tyRel env ts) :
    ∃ integer, ∀ state : BviSem.BviState C F,
      BviSem.evaluate [e] env state = (.val [.number integer], state) := by
  cases e with
  | var n =>
    have found : ts[n]? = some .int := by
      cases hget : ts[n]? with
      | none => simp [termInt, hget] at accepted
      | some ty =>
        cases ty <;> simp_all [termInt, BEq.beq, instBEqOption.beq,
          instBEqValueType.beq, ValueType.ctorIdx]
    obtain ⟨value, lookup, typed, _⟩ := tyRel_lookup related n .int found
    obtain ⟨integer, rfl⟩ := typed rfl
    exact ⟨integer, by intro state; simp [BviSem.evaluate, lookup]⟩
  | op op xs =>
    cases xs with
    | nil =>
      cases op with
      | intOp operation =>
        cases operation with
        | const k =>
          have small : smallEnoughInt k := by
            rw [termInt.eq_def] at accepted
            change (decide (-268435457 ≤ k) && decide (k ≤ 268435457)) = true at accepted
            simpa [smallEnoughInt] using accepted
          exact ⟨k, fun state => evaluate_smallInt k small env state⟩
        | _ => simp [termInt, isConst] at accepted
      | _ => simp [termInt, isConst] at accepted
    | cons x xs =>
      cases xs with
      | nil => simp [termInt] at accepted
      | cons y ys =>
        cases ys with
        | cons z zs => simp [termInt] at accepted
        | nil =>
          have parts : isArith op = true ∧ termInt ts x = true ∧ termInt ts y = true := by
            rw [termInt.eq_def] at accepted
            change (isArith op && termInt ts x && termInt ts y) = true at accepted
            simpa only [Bool.and_eq_true, and_assoc] using accepted
          obtain ⟨a, ha⟩ := termInt_total ts x env parts.2.1 related
          obtain ⟨b, hb⟩ := termInt_total ts y env parts.2.2 related
          cases op with
          | intOp operation =>
            obtain ⟨integer, hr⟩ := doApp_arith (C := C) (F := F) operation b a parts.1
            refine ⟨integer, ?_⟩
            intro state
            have args := BvlToBvi.Proofs.evaluate_pair x y env state (.number a) (.number b) (ha state) (hb state)
            rw [BviSem.evaluate, BviSem.fixClock_evaluate, args]
            simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append]
            rw [hr state]
          | _ => simp [isArith] at parts
  | _ => simp [termInt] at accepted
termination_by sizeOf e

/-- Integer-term evaluation has the source theorem's result and state shape.
The evaluator inherits the real-model assumption in SOUNDNESS item 8. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_int_SING"
  (fmap_as_finite_support := [refs])]
theorem termInt_evaluation {C F : Type} (ts : List ValueType) (e : Bvi.Exp)
    (env : List Value) (state : BviSem.BviState C F) (result : BviSem.BviResult)
    (next : BviSem.BviState C F)
    (h : termInt ts e = true ∧ tyRel env ts ∧ BviSem.evaluate [e] env state = (result, next)) :
    state = next ∧ ∃ value, result = .val [value] ∧
      (∀ state' : BviSem.BviState C F, BviSem.evaluate [e] env state' = (result, state')) ∧
      ∃ integer, value = .number integer := by
  obtain ⟨accepted, related, run⟩ := h
  obtain ⟨integer, evaluate⟩ := termInt_total (C := C) (F := F) ts e env accepted related
  have resultEq : (result, next) = (.val [.number integer], state) := run.symm.trans (evaluate state)
  cases resultEq
  exact ⟨rfl, .number integer, rfl, evaluate, integer, rfl⟩

/-- A state-preserving binary operation evaluates after its arguments in the
same state, with the source evaluator's reversed argument order. -/
theorem evaluate_binary {C F : Type} (op : ClosLang.Op) (x y : Bvi.Exp) (env : List Value)
    (vx vy output : Value)
    (hx : ∀ state : BviSem.BviState C F, BviSem.evaluate [x] env state = (.val [vx], state))
    (hy : ∀ state : BviSem.BviState C F, BviSem.evaluate [y] env state = (.val [vy], state))
    (hop : ∀ state : BviSem.BviState C F, BviSem.doApp op [vy, vx] state = .val (output, state)) :
    ∀ state : BviSem.BviState C F, BviSem.evaluate [.op op [x, y]] env state = (.val [output], state) := by
  intro state
  have args := BvlToBvi.Proofs.evaluate_pair x y env state vx vy (hx state) (hy state)
  rw [BviSem.evaluate, BviSem.fixClock_evaluate, args]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  rw [hop state]

/-- A variable accepted by the general/list term checker evaluates without
changing state, and a list-typed result decodes as a list. -/
theorem termAny_var_total {C F : Type} (ts : List ValueType) (list : Bool) (n : Nat)
    (env : List Value) (accepted : termAny ts list (.var n) = true) (related : tyRel env ts) :
    ∃ value, (list = true → ∃ ys, valueToList value = some ys) ∧
      ∀ state : BviSem.BviState C F, BviSem.evaluate [.var n] env state = (.val [value], state) := by
  cases list with
  | false =>
    have bound : n < ts.length := by simpa [termAny] using accepted
    have envBound : n < env.length := by simpa [tyRel_length related] using bound
    refine ⟨env[n], by simp, ?_⟩
    intro state
    simp [BviSem.evaluate, envBound]
  | true =>
    have found : ts[n]? = some .list := by
      cases hget : ts[n]? with
      | none => simp [termAny, hget] at accepted
      | some ty =>
        cases ty <;> simp_all [termAny, BEq.beq, instBEqOption.beq,
          instBEqValueType.beq, ValueType.ctorIdx]
    obtain ⟨value, lookup, _, typed⟩ := tyRel_lookup related n .list found
    refine ⟨value, (fun _ => typed rfl), ?_⟩
    intro state
    simp [BviSem.evaluate, lookup]

/-- An integer arithmetic or relation primitive accepted by the general term
checker returns a state-independent value. -/
theorem doApp_intTerm {C F : Type} (op : ClosLang.IntOp) (a b : Int)
    (allowed : (isArith (.intOp op) || isRel (.intOp op)) = true) :
    ∃ value, ∀ state : BviSem.BviState C F,
      BviSem.doApp (.intOp op) [.number a, .number b] state = .val (value, state) := by
  cases arith : isArith (.intOp op) with
  | true =>
    obtain ⟨integer, result⟩ := doApp_arith (C := C) (F := F) op a b arith
    exact ⟨.number integer, result⟩
  | false =>
    have rel : isRel (.intOp op) = true := by simpa [arith] using allowed
    exact doApp_relation op a b rel

/-- The source nil constructor produces the canonical empty list. -/
theorem evaluate_nil {C F : Type} (env : List Value) (state : BviSem.BviState C F) :
    BviSem.evaluate [.op (.blockOp (.cons 0)) []] env state = (.val [listToValue []], state) := by
  simp [BviSem.evaluate, BviSem.fixClock, BviSem.doApp, BviSem.doAppFallback,
    BviSem.doAppAux, BvlSem.doApp, BvlSem.applyBlock, BviSem.fromBvl_toBvl, listToValue, nilTag]

/-- Every accepted general/list term evaluates without changing the BVI
state; list-mode results are valid source list values. -/
theorem termAny_total {C F : Type} (ts : List ValueType) (list : Bool)
    (e : Bvi.Exp) (env : List Value) (accepted : termAny ts list e = true) (related : tyRel env ts) :
    ∃ value, (list = true → ∃ ys, valueToList value = some ys) ∧
      ∀ state : BviSem.BviState C F, BviSem.evaluate [e] env state = (.val [value], state) := by
  cases e with
  | var n => exact termAny_var_total ts list n env accepted related
  | op op xs =>
    cases xs with
    | nil =>
      cases op with
      | blockOp operation =>
        cases operation with
        | cons tag =>
          cases tag with
          | zero =>
            have listTrue : list = true := by simpa [termAny] using accepted
            subst list
            refine ⟨listToValue [], ?_, evaluate_nil env⟩
            intro _
            exact ⟨[], valueToList_listToValue []⟩
          | succ tag => cases list <;> simp [termAny, isConst] at accepted
        | _ => cases list <;> simp [termAny, isConst] at accepted
      | intOp operation =>
        cases operation with
        | const k =>
          cases list with
          | true => simp [termAny] at accepted
          | false =>
            have small : smallEnoughInt k := by
              rw [termAny.eq_def] at accepted
              change (decide (-268435457 ≤ k) && decide (k ≤ 268435457)) = true at accepted
              simpa [smallEnoughInt] using accepted
            exact ⟨.number k, by simp, fun state => evaluate_smallInt k small env state⟩
        | _ => cases list <;> simp [termAny, isConst] at accepted
      | _ => cases list <;> simp [termAny, isConst] at accepted
    | cons x xs =>
      cases xs with
      | nil => simp [termAny] at accepted
      | cons y ys =>
        cases ys with
        | cons z zs => simp [termAny] at accepted
        | nil =>
          cases op with
          | blockOp operation =>
            cases operation with
            | listAppend =>
              have parts : termAny ts true x = true ∧ termAny ts true y = true := by
                rw [termAny.eq_def] at accepted
                change (termAny ts true x && termAny ts true y) = true at accepted
                simpa only [Bool.and_eq_true] using accepted
              obtain ⟨vx, lx, hx⟩ := termAny_total ts true x env parts.1 related
              obtain ⟨vy, ly, hy⟩ := termAny_total ts true y env parts.2 related
              obtain ⟨xs, dx⟩ := lx rfl
              obtain ⟨ys, dy⟩ := ly rfl
              refine ⟨listToValue (ys ++ xs), ?_, ?_⟩
              · intro _; exact ⟨ys ++ xs, valueToList_listToValue _⟩
              · exact evaluate_binary (.blockOp .listAppend) x y env vx vy _ hx hy
                  (fun state => doApp_append vy vx ys xs dy dx state)
            | cons tag =>
              cases tag with
              | zero =>
                have parts : termAny ts true x = true ∧ termAny ts false y = true := by
                  rw [termAny.eq_def] at accepted
                  change (termAny ts true x && termAny ts false y) = true at accepted
                  simpa only [Bool.and_eq_true] using accepted
                obtain ⟨vx, lx, hx⟩ := termAny_total ts true x env parts.1 related
                obtain ⟨vy, _, hy⟩ := termAny_total ts false y env parts.2 related
                obtain ⟨xs, dx⟩ := lx rfl
                refine ⟨.block 0 [vy, vx], ?_, ?_⟩
                · intro _; exact ⟨vy :: xs, by simp [valueToList, consTag, dx]⟩
                · exact evaluate_binary (.blockOp (.cons 0)) x y env vx vy _ hx hy
                    (fun state => doApp_cons vy vx state)
              | succ tag => cases list <;> simp [termAny, isArith, isRel] at accepted
            | _ => cases list <;> simp [termAny, isArith, isRel] at accepted
          | intOp operation =>
            cases list with
            | true => simp [termAny] at accepted
            | false =>
              have parts : (isArith (.intOp operation) || isRel (.intOp operation)) = true ∧
                  termInt ts x = true ∧ termInt ts y = true := by
                rw [termAny.eq_def] at accepted
                change ((isArith (.intOp operation) || isRel (.intOp operation)) &&
                  termInt ts x && termInt ts y) = true at accepted
                simpa only [Bool.and_eq_true, and_assoc] using accepted
              obtain ⟨a, ha⟩ := termInt_total ts x env parts.2.1 related
              obtain ⟨b, hb⟩ := termInt_total ts y env parts.2.2 related
              obtain ⟨value, hv⟩ := doApp_intTerm (C := C) (F := F) operation b a parts.1
              exact ⟨value, by simp, evaluate_binary (.intOp operation) x y env
                (.number a) (.number b) value ha hb hv⟩
          | _ => cases list <;> simp [termAny, isArith, isRel] at accepted
  | _ => simp [termAny] at accepted
termination_by sizeOf e

/-- General and list term evaluation preserves state and list shape when
requested. The evaluator inherits the real-model assumption in SOUNDNESS item 8. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_any_SING"
  (fmap_as_finite_support := [refs])]
theorem termAny_evaluation {C F : Type} (ts : List ValueType) (list : Bool)
    (e : Bvi.Exp) (env : List Value) (state : BviSem.BviState C F)
    (result : BviSem.BviResult) (next : BviSem.BviState C F)
    (h : termAny ts list e = true ∧ tyRel env ts ∧ BviSem.evaluate [e] env state = (result, next)) :
    state = next ∧ ∃ value, result = .val [value] ∧
      (∀ state' : BviSem.BviState C F, BviSem.evaluate [e] env state' = (result, state')) ∧
      (list = true → ∃ ys, valueToList value = some ys) := by
  obtain ⟨accepted, related, run⟩ := h
  obtain ⟨value, typed, evaluate⟩ := termAny_total (C := C) (F := F) ts list e env accepted related
  have resultEq : (result, next) = (.val [value], state) := run.symm.trans (evaluate state)
  cases resultEq
  exact ⟨rfl, value, rfl, evaluate, typed⟩

/-- The type-directed term checker guarantees a state-preserving result with
the value shape required by the selected source type. -/
theorem term_total {C F : Type} (ts : List ValueType) (ty : ValueType)
    (e : Bvi.Exp) (env : List Value) (accepted : term ts ty e = true) (related : tyRel env ts) :
    ∃ value, (match ty with
      | .int => ∃ integer, value = .number integer
      | .list => ∃ ys, valueToList value = some ys
      | .any => True) ∧
      ∀ state : BviSem.BviState C F, BviSem.evaluate [e] env state = (.val [value], state) := by
  cases ty with
  | int =>
    obtain ⟨integer, run⟩ := termInt_total (C := C) (F := F) ts e env accepted related
    exact ⟨.number integer, ⟨integer, rfl⟩, run⟩
  | list =>
    obtain ⟨value, typed, run⟩ := termAny_total (C := C) (F := F) ts true e env accepted related
    exact ⟨value, typed rfl, run⟩
  | any =>
    obtain ⟨value, _, run⟩ := termAny_total (C := C) (F := F) ts false e env accepted related
    exact ⟨value, trivial, run⟩

/-- Type-directed term evaluation preserves state and the original value shape.
The evaluator inherits the real-model assumption in SOUNDNESS item 8. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "term_ok_SING"
  (fmap_as_finite_support := [refs])]
theorem term_evaluation {C F : Type} (ts : List ValueType) (ty : ValueType)
    (e : Bvi.Exp) (env : List Value) (state : BviSem.BviState C F)
    (result : BviSem.BviResult) (next : BviSem.BviState C F)
    (h : term ts ty e = true ∧ tyRel env ts ∧ BviSem.evaluate [e] env state = (result, next)) :
    state = next ∧ ∃ value, result = .val [value] ∧
      (∀ state' : BviSem.BviState C F, BviSem.evaluate [e] env state' = (result, state')) ∧
      (match ty with
       | .int => ∃ integer, value = .number integer
       | .list => ∃ ys, valueToList value = some ys
       | .any => True) := by
  obtain ⟨accepted, related, run⟩ := h
  obtain ⟨value, typed, evaluate⟩ := term_total (C := C) (F := F) ts ty e env accepted related
  have resultEq : (result, next) = (.val [value], state) := run.symm.trans (evaluate state)
  cases resultEq
  cases ty <;> exact ⟨rfl, value, rfl, evaluate, typed⟩

/-- Type soundness is preserved by prefixing related values and types. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "ty_rel_APPEND"]
theorem tyRel_append (env : List Value) (ts ws : List ValueType) (vs : List Value)
    (h : tyRel env ts ∧ tyRel vs ws) : tyRel (vs ++ env) (ws ++ ts) := by
  exact List.rel_append h.2 h.1

/-- A source-typed environment remains well typed when joined with another
context of the same length. -/
@[hol "cakeml/compiler/backend/proofs/bvi_tailrecProofScript.sml" "ty_rel_decide_ty"]
theorem tyRel_decideType (ts tt : List ValueType) (env : List Value)
    (hyp : (tyRel env ts ∨ tyRel env tt) ∧ ts.length = tt.length) :
    tyRel env ((ts.zip tt).map fun (x, y) => decideType x y) := by
  obtain ⟨valid, sameLength⟩ := hyp
  induction ts generalizing tt env with
  | nil =>
    cases tt <;> simp_all [tyRel]
  | cons t ts ih =>
    cases tt with
    | nil => simp at sameLength
    | cons u tt =>
      cases env with
      | nil => simp [tyRel] at valid
      | cons v env =>
        simp only [tyRel, List.forall₂_cons] at valid ⊢
        have tails : tyRel env ts ∨ tyRel env tt := by
          rcases valid with h | h
          · exact Or.inl h.2
          · exact Or.inr h.2
        constructor
        · cases t <;> cases u <;> simp_all [decideType, tyRel] <;> tauto
        · exact ih tt env tails (by simpa using sameLength)

end Flapjack.Compiler.Backend.BviTailrec
