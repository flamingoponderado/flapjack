module

public import Flapjack.TypeSysProps.Expression
public import Flapjack.TypeSysProps.Constructor
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.Pattern
public import Flapjack.TypeSysProps.Abbrev
public import Flapjack.NamespaceProps.LiftLookup
public import Flapjack.NamespaceProps.Empty
public import Flapjack.NamespaceProps.All
public import Flapjack.TypeSystemHOL.Declarations

@[expose] public section

/-! Well-formedness preservation for declaration typing. -/
namespace Flapjack.TypeSysProps
open Flapjack Flapjack.TypeSystemHOL Flapjack.TypeSoundInvariants Flapjack.NamespaceHOL
  Flapjack.AstHOL Flapjack.SemanticPrimitivesHOL Flapjack.Basis.Pure.MlString

noncomputable local instance (α : Type) : DecidableEq α := Classical.typeDecidableEq α

/-- A typed binding list makes its de Bruijn-level namespace value-well-formed. -/
private theorem tenvValOkAlistToNsTenvAddTvs (tvs : Nat) (bindings : List (MlString × SemanticT))
    (h : (bindings.map Prod.snd).all (checkFreevars tvs []) = true) :
    tenvValOk (M := MlString) (alistToNs (tenvAddTvs tvs bindings)) := by
  apply nsAllAlistToNs (M := MlString)
  intro entry member
  simp only [tenvAddTvs, List.mem_map] at member
  obtain ⟨⟨name, t⟩, mem, rfl⟩ := member
  exact List.all_eq_true.mp h t (List.mem_map_of_mem (f := Prod.snd) mem)

/-- Namespace append for the classical key equality used by `tenvOk`. -/
private theorem nsAllAppendHOL {M N V : Type} (P : Ident M N → V → Prop)
    (e1 e2 : Namespace M N V)
    (h : @nsAll M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N) P e1 ∧
      @nsAll M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N) P e2) :
    @nsAll M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N) P
      (@nsAppend M N V e1 e2) :=
  nsAll_nsAppend P e1 e2 h

/-- Lifting a namespace for the classical key equality used by `tenvOk`. -/
private theorem nsAllLiftHOL {M N V : Type} (P : Ident M N → V → Prop) (mn : M)
    (env : Namespace M N V) :
    @nsAll M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N) P
        (@nsLift M N V mn env) ↔
      @nsAll M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N)
        (fun id => P (.long mn id)) env :=
  @nsAll_nsLift M N V (Classical.typeDecidableEq M) (Classical.typeDecidableEq N) P mn env

/-- The empty value namespace is value-well-formed. -/
private theorem tenvValOkEmpty : tenvValOk (nsEmpty : TenvVal) := by
  intro id v found
  cases id with
  | short _ => simp [nsEmpty, nsLookup] at found
  | long _ _ => simp [nsEmpty, nsLookup] at found

/-- The empty constructor namespace is constructor-well-formed. -/
private theorem tenvCtorOkEmpty : tenvCtorOk (nsEmpty : TenvCtor) := by
  intro id v found
  cases id with
  | short _ => simp [nsEmpty, nsLookup] at found
  | long _ _ => simp [nsEmpty, nsLookup] at found

/-- The empty abbreviation namespace is abbreviation-well-formed. -/
private theorem tenvAbbrevOkEmpty : tenvAbbrevOk (nsEmpty : TenvAbbrev) := by
  intro id v found
  cases id with
  | short _ => simp [nsEmpty, nsLookup] at found
  | long _ _ => simp [nsEmpty, nsLookup] at found

/-- Declaration typing preserves environment well-formedness. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_d_tenv_ok_helper"]
theorem typeDTenvOkHelper :
    (∀ (check : Bool) (tenv : TypeEnv) (d : Dec) (tdecs : TypeIds) (tenv' : TypeEnv),
      TypeD check tenv d tdecs tenv' → tenvOk tenv → tenvOk tenv') ∧
    (∀ (check : Bool) (tenv : TypeEnv) (ds : List Dec) (tdecs : TypeIds) (tenv' : TypeEnv),
      TypeDs check tenv ds tdecs tenv' → tenvOk tenv → tenvOk tenv') := by
  refine ⟨?_, ?_⟩
  all_goals
    intro check tenv d tdecs tenv' typed
    let P := fun (env : TypeEnv) (d : Dec) (ids : TypeIds) (env' : TypeEnv)
        (_ : TypeD check env d ids env') => tenvOk env → tenvOk env'
    let Ps := fun (env : TypeEnv) (ds : List Dec) (ids : TypeIds) (env' : TypeEnv)
        (_ : TypeDs check env ds ids env') => tenvOk env → tenvOk env'
    first
    | refine TypeD.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    | refine TypeDs.rec (motive_1 := P) (motive_2 := Ps) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ typed
    all_goals dsimp only [P, Ps] at *
    case refine_1 =>
      intro tvs env p e t bindings loc value distinct pattern expression principal hok
      have free := (typePFreevars.1 tvs env p t bindings pattern).2
      exact ⟨tenvValOkAlistToNsTenvAddTvs tvs bindings free,
        tenvCtorOkEmpty, tenvAbbrevOkEmpty⟩
    case refine_2 =>
      intro env p e t bindings loc restricted distinct pattern expression hok
      have free := (typePFreevars.1 0 env p t bindings pattern).2
      exact ⟨tenvValOkAlistToNsTenvAddTvs 0 bindings free,
        tenvCtorOkEmpty, tenvAbbrevOkEmpty⟩
    case refine_3 =>
      intro env funs bindings tvs loc typed principal hok
      have okEmpty : tenvValExpOk (bindVarList 0 bindings (bindTvar tvs TenvValExp.empty)) :=
        tenvValExpOkBvlFuns funs bindings env bindings () (bindTvar tvs TenvValExp.empty)
          ⟨typed, by
            rw [bindTvar]
            split
            · simp [tenvValExpOk]
            · simp [tenvValExpOk]⟩
      have free := typeEFreevars.2.2 env (bindVarList 0 bindings (bindTvar tvs TenvValExp.empty))
        funs bindings typed ⟨okEmpty, hok.1⟩
      have hnum : numTvs (bindVarList 0 bindings (bindTvar tvs TenvValExp.empty)) = tvs := by
        rw [numTvsBindVarList]
        cases tvs with
        | zero => simp [bindTvar, numTvs]
        | succ n => simp [bindTvar, numTvs, Nat.add_zero]
      rw [hnum] at free
      exact ⟨tenvValOkAlistToNsTenvAddTvs tvs bindings free,
        tenvCtorOkEmpty, tenvAbbrevOkEmpty⟩
    case refine_4 =>
      intro env defs ids newTypes loc distinct fresh valid arity types hok
      have abbrevNew : tenvAbbrevOk newTypes := by
        rw [types]
        apply nsAllAlistToNs
        intro entry member
        simp only [List.mem_map] at member
        obtain ⟨⟨⟨params, name, ctors⟩, id⟩, _, rfl⟩ := member
        simp only [checkFreevars]
        rw [checkFreevarsListEqAll, List.all_eq_true]
        intro t hmem
        simp only [List.mem_map] at hmem
        obtain ⟨p, hp, rfl⟩ := hmem
        simpa [checkFreevars] using List.contains_iff_mem.mpr hp
      have abbrevAppend : tenvAbbrevOk (nsAppend newTypes env.t) :=
        nsAllAppendHOL _ _ _ ⟨abbrevNew, hok.2.2⟩
      exact ⟨tenvValOkEmpty,
        checkCtorTenvOk (nsAppend newTypes env.t) defs ids ⟨arity.symm, valid, abbrevAppend⟩,
        abbrevNew⟩
    case refine_5 =>
      intro env tvs name t loc free names distinct hok
      refine ⟨tenvValOkEmpty, tenvCtorOkEmpty, ?_⟩
      rw [tenvAbbrevOk, nsAllNsSing]
      exact checkFreevarsTypeNameSubst tvs t 0 env.t ⟨hok.2.2, names, free⟩
    case refine_6 =>
      intro env name ts loc free names hok
      refine ⟨tenvValOkEmpty, ?_, tenvAbbrevOkEmpty⟩
      rw [tenvCtorOk, nsAllNsSing]
      intro t hmem
      simp only [List.mem_map] at hmem
      obtain ⟨s, hs, rfl⟩ := hmem
      exact checkFreevarsTypeNameSubst [] s 0 env.t
        ⟨hok.2.2, List.all_eq_true.mp names s hs, List.all_eq_true.mp free s hs⟩
    case refine_7 =>
      intro env name ds ids newEnv typed ih hok
      have h := ih hok
      simp only [tenvOk, tenvValOk, tenvCtorOk, tenvAbbrevOk, tenvLift] at h ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [nsAllLiftHOL]
        exact h.1
      · rw [nsAllLiftHOL]
        exact h.2.1
      · rw [nsAllLiftHOL]
        exact h.2.2
    case refine_8 =>
      intro env privateDs publicDs env₁ env₂ ids₁ ids₂ first second disjoint ihFirst ihSecond hok
      have h1 := ihFirst hok
      exact ihSecond (extendDecTenvOk env₁ env ⟨h1, hok⟩)
    case refine_9 =>
      intro env hok
      exact ⟨tenvValOkEmpty, tenvCtorOkEmpty, tenvAbbrevOkEmpty⟩
    case refine_10 =>
      intro env d ds env₁ env₂ ids₁ ids₂ head tail disjoint ihHead ihTail hok
      have h1 := ihHead hok
      have h2 := ihTail (extendDecTenvOk env₁ env ⟨h1, hok⟩)
      exact extendDecTenvOk env₂ env₁ ⟨h2, h1⟩

/-- Extending a declaration's environment preserves well-formedness. -/
@[hol "cakeml/semantics/proofs/typeSysPropsScript.sml" "type_d_tenv_ok"]
theorem typeDTenvOk (check : Bool) (tenv : TypeEnv) (d : Dec) (tdecs : TypeIds) (tenv' : TypeEnv)
    (h : TypeD check tenv d tdecs tenv' ∧ tenvOk tenv) :
    tenvOk (extendDecTenv tenv' tenv) :=
  extendDecTenvOk tenv' tenv
    ⟨typeDTenvOkHelper.1 check tenv d tdecs tenv' h.1 h.2, h.2⟩

end Flapjack.TypeSysProps
