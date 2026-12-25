module

public import Flapjack.SemanticPrimitivesHOL.PatternMatch
public import Flapjack.SemanticPrimitivesProps.MatchMap

@[expose] public section

/-! Appending environments in source pattern matching. -/
namespace Flapjack.SemanticPrimitivesProps
open Flapjack.AstHOL Flapjack.NamespaceHOL Flapjack.SemanticPrimitivesHOL

/-- Close the case goals of the `pmatch`/`pmatchList` mutual induction: unfold
both matchers and the binding functions, then discharge what remains. -/
local macro "closePmatchExtend" : tactic =>
  `(tactic| all_goals
    intros
    simp_all [pmatch, pmatchList, patBindings, patsBindings]
    try grind)

mutual
/-- Pattern matching only adds bindings in front of the incoming environment. -/
private theorem pmatch_append_bindings (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (pattern : Pat) (value : Value) (pre suffix : List (VarN × Value)) :
    pmatch envC store pattern value (pre ++ suffix) =
      mapMatch (fun items => items ++ suffix) (pmatch envC store pattern value pre) := by
  cases pattern with
  | pany => simp [pmatch, mapMatch]
  | pvar name => simp [pmatch, mapMatch]
  | plit lit =>
    cases value with
    | litv actual =>
      simp only [pmatch, mapMatch]
      split
      · simp
      · split
        · simp
        · simp
    | conv stamp values => simp [pmatch, mapMatch]
    | closure env name body => simp [pmatch, mapMatch]
    | recclosure env fns name => simp [pmatch, mapMatch]
    | loc b n => simp [pmatch, mapMatch]
    | vectorv values => simp [pmatch, mapMatch]
    | env env genid => simp [pmatch, mapMatch]
  | pas pattern name =>
    simpa [pmatch] using
      pmatch_append_bindings envC store pattern value ((name, value) :: pre) suffix
  | ptannot pattern t =>
    simpa [pmatch] using pmatch_append_bindings envC store pattern value pre suffix
  | pref pattern =>
    cases value with
    | loc flag index =>
      simp only [pmatch, mapMatch]
      cases found : storeLookup index store with
      | none => simp
      | some entry =>
        cases entry with
        | refv contents =>
          exact pmatch_append_bindings envC store pattern contents pre suffix
        | w8array ws => simp
        | varray vs => simp
        | thunk mode v => simp
    | litv lit => simp [pmatch, mapMatch]
    | conv stamp values => simp [pmatch, mapMatch]
    | closure env name body => simp [pmatch, mapMatch]
    | recclosure env fns name => simp [pmatch, mapMatch]
    | vectorv values => simp [pmatch, mapMatch]
    | env env genid => simp [pmatch, mapMatch]
  | pcon name patterns =>
    cases name with
    | none =>
      cases value with
      | conv stamp values =>
        cases stamp with
        | none =>
          simp only [pmatch, mapMatch]
          split
          · exact pmatchList_append_bindings envC store patterns values pre suffix
          · simp
        | some actual => simp [pmatch, mapMatch]
      | litv lit => simp [pmatch, mapMatch]
      | closure env name body => simp [pmatch, mapMatch]
      | recclosure env fns name => simp [pmatch, mapMatch]
      | loc b n => simp [pmatch, mapMatch]
      | vectorv values => simp [pmatch, mapMatch]
      | env env genid => simp [pmatch, mapMatch]
    | some stamp =>
      cases value with
      | conv actualStamp values =>
        cases actualStamp with
        | none => simp [pmatch, mapMatch]
        | some actual =>
          simp only [pmatch, mapMatch]
          cases lookup : nsLookup envC stamp with
          | none => simp
          | some entry =>
            cases entry with
            | mk arity expected =>
              by_cases fits : (sameType expected actual && (patterns.length == arity)) = true
              · by_cases same : sameCtor expected actual = true
                · by_cases lengthOk : (values.length == arity) = true
                  · simp only [ite_eq_left fits, ite_eq_left same, ite_eq_left lengthOk]
                    exact pmatchList_append_bindings envC store patterns values pre suffix
                  · simp only [ite_eq_left fits, ite_eq_left same, ite_eq_right lengthOk]
                · simp only [ite_eq_left fits, ite_eq_right same]
              · simp only [ite_eq_right fits]
      | litv lit => simp [pmatch, mapMatch]
      | closure env name body => simp [pmatch, mapMatch]
      | recclosure env fns name => simp [pmatch, mapMatch]
      | loc b n => simp [pmatch, mapMatch]
      | vectorv values => simp [pmatch, mapMatch]
      | env env genid => simp [pmatch, mapMatch]
termination_by sizeOf pattern

/-- List matching maps successful bindings and preserves the two failures. -/
private theorem pmatchList_append_bindings (envC : Namespace ModN ConN (Nat × Stamp))
    (store : Store Value) (patterns : List Pat) (values : List Value)
    (pre suffix : List (VarN × Value)) :
    pmatchList envC store patterns values (pre ++ suffix) =
      mapMatch (fun items => items ++ suffix) (pmatchList envC store patterns values pre) := by
  cases patterns with
  | nil =>
    cases values with
    | nil => simp [pmatchList, mapMatch]
    | cons value values => simp [pmatchList, mapMatch]
  | cons pattern patterns =>
    cases values with
    | nil => simp [pmatchList, mapMatch]
    | cons value values =>
      have head := pmatch_append_bindings envC store pattern value pre suffix
      cases result : pmatch envC store pattern value pre with
      | typeError => simp [pmatchList, head, result, mapMatch]
      | «match» bindings =>
        simpa [pmatchList, head, result, mapMatch] using
          pmatchList_append_bindings envC store patterns values bindings suffix
      | noMatch =>
        have tail := pmatchList_append_bindings envC store patterns values pre suffix
        cases tailResult : pmatchList envC store patterns values pre with
        | typeError => simp_all [pmatchList, mapMatch]
        | «match» bindings => simp_all [pmatchList, mapMatch]
        | noMatch => simp_all [pmatchList, mapMatch]
termination_by sizeOf patterns
end

/-- Original `pmatch_append`: a successful match keeps the appended suffix on
    the produced bindings. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "pmatch_append"]
theorem pmatch_append :
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (st : Store Value) (p : Pat) (v : Value)
        (env env' env'' : List (VarN × Value)),
      pmatch cenv st p v env = .match env' →
        pmatch cenv st p v (env ++ env'') = .match (env' ++ env'')) ∧
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (st : Store Value) (ps : List Pat)
        (vs : List Value) (env env' env'' : List (VarN × Value)),
      pmatchList cenv st ps vs env = .match env' →
        pmatchList cenv st ps vs (env ++ env'') = .match (env' ++ env'')) := by
  constructor
  · intro cenv st p v env env' env'' found
    simp only [pmatch_append_bindings, found, mapMatch]
  · intro cenv st ps vs env env' env'' found
    simp only [pmatchList_append_bindings, found, mapMatch]

/-- Original `pmatch_acc`: appending the same suffix to the incoming bindings
    preserves every match outcome, with the suffix added to the result. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "pmatch_acc"]
theorem pmatch_acc :
    (∀ (envc : Namespace ModN ConN (Nat × Stamp)) (store : Store Value) (p : Pat) (v : Value)
        (env env' env2 : List (VarN × Value)),
      (pmatch envc store p v env = .match env' ↔
          pmatch envc store p v (env ++ env2) = .match (env' ++ env2)) ∧
        (pmatch envc store p v env = .noMatch ↔
          pmatch envc store p v (env ++ env2) = .noMatch) ∧
        (pmatch envc store p v env = .typeError ↔
          pmatch envc store p v (env ++ env2) = .typeError)) ∧
    (∀ (envc : Namespace ModN ConN (Nat × Stamp)) (store : Store Value) (ps : List Pat)
        (vs : List Value) (env env' env2 : List (VarN × Value)),
      (pmatchList envc store ps vs env = .match env' ↔
          pmatchList envc store ps vs (env ++ env2) = .match (env' ++ env2)) ∧
        (pmatchList envc store ps vs env = .noMatch ↔
          pmatchList envc store ps vs (env ++ env2) = .noMatch) ∧
        (pmatchList envc store ps vs env = .typeError ↔
          pmatchList envc store ps vs (env ++ env2) = .typeError)) := by
  constructor
  · intro envc store p v env env' env2
    rw [pmatch_append_bindings]
    cases h : pmatch envc store p v env with
    | «match» bindings =>
      simp [mapMatch]
    | noMatch =>
      simp [mapMatch]
    | typeError =>
      simp [mapMatch]
  · intro envc store ps vs env env' env2
    rw [pmatchList_append_bindings]
    cases h : pmatchList envc store ps vs env with
    | «match» bindings =>
      simp [mapMatch]
    | noMatch =>
      simp [mapMatch]
    | typeError =>
      simp [mapMatch]

/-- Successful matching prepends exactly the pattern's bindings to the incoming
environment. -/
private theorem pmatchExtend_core (cenv : Namespace ModN ConN (Nat × Stamp))
    (s : Store Value) :
    (∀ (p : Pat) (v : Value) (env env' : List (VarN × Value)),
      pmatch cenv s p v env = .match env' →
        ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = patBindings p) ∧
    (∀ (ps : List Pat) (vs : List Value) (env env' : List (VarN × Value)),
      pmatchList cenv s ps vs env = .match env' →
        ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = patsBindings ps) := by
  apply pmatch.mutual_induct cenv s
    (motive1 := fun pattern value env => ∀ env',
      pmatch cenv s pattern value env = .match env' →
        ∃ added, env' = added ++ env ∧ added.map Prod.fst = patBindings pattern)
    (motive2 := fun patterns values env => ∀ env',
      pmatchList cenv s patterns values env = .match env' →
        ∃ added, env' = added ++ env ∧ added.map Prod.fst = patsBindings patterns)
  case case2 =>
    intro value env name env' found
    simp only [pmatch] at found
    cases found
    exact ⟨[(name, value)], by simp [patBindings]⟩
  case case15 =>
    intro value env pattern name ih env' found
    simp only [pmatch] at found
    obtain ⟨pre, heq, hnames⟩ := ih env' found
    refine ⟨pre ++ [(name, value)], ?_, ?_⟩
    · rw [heq]
      simp [List.append_assoc]
    · simp [patBindings, hnames]
  case case22 =>
    intro env pattern patterns value values env' headMatch ihHead ihTail env'' found
    simp only [pmatchList, headMatch] at found
    obtain ⟨head, hhead, hheadNames⟩ := ihHead env' headMatch
    obtain ⟨suffix, hsuffix, hnames⟩ := ihTail env'' found
    refine ⟨suffix ++ head, ?_, ?_⟩
    · rw [hsuffix, hhead]
      simp [List.append_assoc]
    · simp [patsBindings, hnames, hheadNames]
  closePmatchExtend

/-- Original `pmatch_extend`: a successful match only adds its bindings in front
of the incoming environment, in `pat_bindings` order. HOL's final `env''` binder
is unused and independent, so its type stays a fresh `α` (and `β` for the list
case), as in the typed capture. -/
@[hol "cakeml/semantics/proofs/semanticPrimitivesPropsScript.sml" "pmatch_extend"]
theorem pmatch_extend {α β : Type} :
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (s : Store Value) (p : Pat) (v : Value)
        (env env' : List (VarN × Value)) (_env'' : α),
      pmatch cenv s p v env = .match env' →
        ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = patBindings p) ∧
    (∀ (cenv : Namespace ModN ConN (Nat × Stamp)) (s : Store Value) (ps : List Pat)
        (vs : List Value) (env env' : List (VarN × Value)) (_env'' : β),
      pmatchList cenv s ps vs env = .match env' →
        ∃ env'', env' = env'' ++ env ∧ env''.map Prod.fst = patsBindings ps) := by
  constructor
  · intro cenv s p v env env' _env'' found
    exact (pmatchExtend_core cenv s).1 p v env env' found
  · intro cenv s ps vs env env' _env'' found
    exact (pmatchExtend_core cenv s).2 ps vs env env' found

end Flapjack.SemanticPrimitivesProps
