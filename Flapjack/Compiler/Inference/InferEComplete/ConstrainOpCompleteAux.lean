module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferEComplete.Extend
public import Flapjack.Compiler.Inference.Infer.Constraint
public import Flapjack.Compiler.Inference.Infer.Operations
public import Flapjack.Compiler.Inference.Infer.Primitive
public import Flapjack.Compiler.Inference.InferProps.CheckVars
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify
public import Flapjack.HOL.Unification.UnifDef
public import Flapjack.FiniteMap.Exact.Submap

@[expose] public section

/-! Reusable operator-completeness checks and shape facts for
`constrain_op_complete` and the later inference-completeness proofs. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.AstHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.EnvRel
  Flapjack.HOL.Unification
  Flapjack.Misc.Location
  Flapjack.Basis.Pure.MlString
  Flapjack.Translator.Monadic.MonadBase

theorem typeOf_eq_app_tNumOf (p : PrimType) :
    typeOf p = .app [] (Core.tNumOf p) := by
  cases p with
  | boolT => rfl
  | intT => rfl
  | charT => rfl
  | strT => rfl
  | wordT w =>
    cases w
    all_goals rfl
  | float64T => rfl

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem simpleTypeOpSpec {op : Op} {args : List InferT} {res : InferT}
    (hsimple : Core.opSimpleConstraints op = (true, args, res))
    {ts : List SemanticT} {t : SemanticT} (hop : typeOp op ts t) :
    ts = args.map convertT ∧ t = convertT res := by
  cases op
  case arith a p =>
    simp only [Core.opSimpleConstraints] at hsimple
    cases hsup : supportedArith a p with
    | none => simp [hsup] at hsimple
    | some arity =>
      simp [hsup] at hsimple
      rcases hsimple with ⟨rfl, rfl⟩
      unfold typeOp at hop
      simp only at hop
      rcases hop with ⟨harg, ht, hsup'⟩
      have har : arity = ts.length := by
        rw [hsup] at hsup'
        exact Option.some.inj hsup'
      constructor
      · have hts : ts = List.replicate ts.length (typeOf p) :=
          List.eq_replicate_length.mpr harg
        rw [hts, ← har]
        simp only [List.map_replicate]
        simp [convertTEqn.2, typeOf_eq_app_tNumOf]
      · simp [ht, convertTEqn.2, typeOf_eq_app_tNumOf]
  all_goals simp [Core.opSimpleConstraints] at hsimple
  all_goals
    unfold typeOp at hop
    repeat split at hop
    all_goals simp_all [convertTEqn.2, typeOf_eq_app_tNumOf, Core.wordTc]
    all_goals
      try (rcases hsimple with ⟨hargs, hres⟩
           subst_vars
           simp_all [convertTEqn.2, typeOf_eq_app_tNumOf, Core.wordTc])
    all_goals aesop

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem simpleArgsCheck {op : Op} {args : List InferT} {res : InferT}
    (h : Core.opSimpleConstraints op = (true, args, res)) :
    ∀ (n : Nat) (t : InferT), t ∈ args → checkT n (fun _ => False) t := by
  intro n t ht
  cases op
  all_goals
    simp only [Core.opSimpleConstraints, TypeSystemHOL.supportedArith,
      TypeSystemHOL.supportedConversion, TypeSystemHOL.supportedTest] at h
  all_goals
    repeat (split at h)
  all_goals
    simp only [Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨hargs, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, hargs, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, hargs, _, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
           checkT_uvar, List.mem_replicate, List.not_mem_nil]))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem simpleResCheck {op : Op} {args : List InferT} {res : InferT}
    (h : Core.opSimpleConstraints op = (true, args, res)) :
    ∀ (n : Nat), checkT n (fun _ => False) res := by
  intro n
  cases op
  all_goals
    simp only [Core.opSimpleConstraints, TypeSystemHOL.supportedArith,
      TypeSystemHOL.supportedConversion, TypeSystemHOL.supportedTest] at h
  all_goals
    repeat (split at h)
  all_goals
    simp only [Prod.mk.injEq] at h
  all_goals
    first
    | (rcases h with ⟨_, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, _, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, _, _, hres⟩
       cases hres
       aesop (add simp [checkT_app, checkTList_cons, checkTList_nil,
         checkT_uvar, List.mem_replicate, List.not_mem_nil]))

theorem zipWalkstarEq {xs ys : List InferT}
    {s : HolFiniteMapExact Nat InferT} {n : Nat} (hw : tWfs s)
    (hmap : xs.map (fun x => convertT (tWalkstar s x)) = ys.map convertT)
    (hxs : ∀ x ∈ xs, checkT n (fun _ => False) (tWalkstar s x))
    (hys : ∀ y ∈ ys, checkT n (fun _ => False) y) :
    ∀ p ∈ xs.zip ys, tWalkstar s p.1 = tWalkstar s p.2 := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hmap
    | cons y ys =>
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hp with rfl | hp
      · have hxy := convertBiRemove (tWalkstar s x) y n n
          ⟨hmap.1, hxs x (by simp), hys y (by simp)⟩
        rw [hxy, tWalkstarNoVars n y s ⟨hw, hys y (by simp)⟩]
      · refine ih (ys := ys) hmap.2 ?_ ?_ p hp
        · intro x' hx'
          exact hxs x' (List.mem_cons.mpr (Or.inr hx'))
        · intro y' hy'
          exact hys y' (List.mem_cons.mpr (Or.inr hy'))

theorem checkTWalkstarApp
    (s : HolFiniteMapExact Nat InferT) (n : Nat) (hw : tWfs s)
    (ts : List InferT) (tc : Nat)
    (h : ∀ x ∈ ts, checkT n (fun _ => False) (tWalkstar s x)) :
    checkT n (fun _ => False) (tWalkstar s (.app ts tc)) := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2, checkT_app]
  exact (checkTListForall n (fun _ => False) (ts.map (tWalkstar s))).mpr
    (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact h a ha)

theorem checkTWalkstarAppIff
    (s : HolFiniteMapExact Nat InferT) (n : Nat) (hw : tWfs s) :
    ∀ ts tc, checkT n (fun _ => False) (tWalkstar s (.app ts tc)) ↔
      ∀ x ∈ ts, checkT n (fun _ => False) (tWalkstar s x) := by
  intro ts tc
  rw [(tWalkstarEqn1 s 0 ts tc hw).2, checkT_app]
  constructor
  · intro h x hx
    exact (checkTListForall n (fun _ => False) _).mp h _
      (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h
    exact (checkTListForall n (fun _ => False) _).mpr (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact h x hx)

theorem convertTWalkstarApp
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (ts : List InferT) (tc : Nat) :
    convertT (tWalkstar s (.app ts tc)) =
      .app (ts.map (fun x => convertT (tWalkstar s x))) tc := by
  rw [(tWalkstarEqn1 s 0 ts tc hw).2, convertTEqn.2]
  simp only [List.map_map, Function.comp_def]

theorem convertTWalkstarApp1
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (x : InferT) (tc : Nat) :
    convertT (tWalkstar s (.app [x] tc)) =
      .app [convertT (tWalkstar s x)] tc := by
  rw [convertTWalkstarApp s hw [x] tc]
  simp

theorem convertTWalkstarApp2
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s)
    (x y : InferT) (tc : Nat) :
    convertT (tWalkstar s (.app [x, y] tc)) =
      .app [convertT (tWalkstar s x), convertT (tWalkstar s y)] tc := by
  rw [convertTWalkstarApp s hw [x, y] tc]
  simp

theorem convertTWalkstarNil
    (s : HolFiniteMapExact Nat InferT) (hw : tWfs s) (tc : Nat) :
    convertT (tWalkstar s (.app [] tc)) = .app [] tc := by
  rw [convertTWalkstarApp s hw [] tc]
  simp

theorem vfromListShape
    (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (a : InferT) (t : SemanticT)
    (haChk : checkT n (fun _ => False) (tWalkstar s a))
    (hop : typeOp .vfromList [convertT (tWalkstar s a)] t) :
    ∃ x : InferT, tWalkstar s a = .app [x] TlistNum ∧
      t = .app [convertT x] 10 ∧
      checkT n (fun _ => False) x ∧
      checkFreevars n [] (convertT x) = true := by
  cases hta : tWalkstar s a with
  | uvar v =>
    rw [hta] at haChk
    simp at haChk
  | varDb k =>
    rw [hta] at hop
    simp [convertTEqn.1, typeOp] at hop
  | app args ctor =>
    cases args with
    | nil =>
      rw [hta] at hop
      simp [convertTEqn.2, typeOp] at hop
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hta] at hop
        simp only [convertTEqn.2, List.map_cons, List.map_nil, typeOp] at hop
        rcases hop with ⟨hctor, htEq⟩
        have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
          rw [← hta]
          exact haChk
        rw [checkT_app] at haChk'
        simp only [checkTList_cons, checkTList_nil] at haChk'
        have hxChk : checkT n (fun _ => False) x := haChk'.1
        refine ⟨x, ?_, ?_, hxChk,
          checkTToCheckFreevars n (fun _ => False) x hxChk⟩
        · rw [hctor]
        · simpa [Tvector] using htEq
      | cons y rest2 =>
        rw [hta] at hop
        simp [convertTEqn.2, typeOp] at hop

theorem vlengthShape
    (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (a : InferT) (t : SemanticT)
    (haChk : checkT n (fun _ => False) (tWalkstar s a))
    (hop : typeOp .vlength [convertT (tWalkstar s a)] t) :
    ∃ x : InferT, tWalkstar s a = .app [x] TvectorNum ∧
      t = .app [] 5 ∧
      checkT n (fun _ => False) x ∧
      checkFreevars n [] (convertT x) = true := by
  cases hta : tWalkstar s a with
  | uvar v =>
    rw [hta] at haChk
    simp at haChk
  | varDb k =>
    rw [hta] at hop
    simp [convertTEqn.1, typeOp] at hop
  | app args ctor =>
    cases args with
    | nil =>
      rw [hta] at hop
      simp [convertTEqn.2, typeOp] at hop
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hta] at hop
        simp only [convertTEqn.2, List.map_cons, List.map_nil, typeOp] at hop
        rcases hop with ⟨hctor, htEq⟩
        have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
          rw [← hta]
          exact haChk
        rw [checkT_app] at haChk'
        simp only [checkTList_cons, checkTList_nil] at haChk'
        have hxChk : checkT n (fun _ => False) x := haChk'.1
        refine ⟨x, ?_, ?_, hxChk,
          checkTToCheckFreevars n (fun _ => False) x hxChk⟩
        · rw [hctor]
        · simpa [Tint] using htEq
      | cons y rest2 =>
        rw [hta] at hop
        simp [convertTEqn.2, typeOp] at hop

theorem alengthShape
    (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (a : InferT) (t : SemanticT)
    (haChk : checkT n (fun _ => False) (tWalkstar s a))
    (hop : typeOp .alength [convertT (tWalkstar s a)] t) :
    ∃ x : InferT, tWalkstar s a = .app [x] TarrayNum ∧
      t = .app [] 5 ∧
      checkT n (fun _ => False) x ∧
      checkFreevars n [] (convertT x) = true := by
  cases hta : tWalkstar s a with
  | uvar v =>
    rw [hta] at haChk
    simp at haChk
  | varDb k =>
    rw [hta] at hop
    simp [convertTEqn.1, typeOp] at hop
  | app args ctor =>
    cases args with
    | nil =>
      rw [hta] at hop
      simp [convertTEqn.2, typeOp] at hop
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hta] at hop
        simp only [convertTEqn.2, List.map_cons, List.map_nil, typeOp] at hop
        rcases hop with ⟨hctor, htEq⟩
        have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
          rw [← hta]
          exact haChk
        rw [checkT_app] at haChk'
        simp only [checkTList_cons, checkTList_nil] at haChk'
        have hxChk : checkT n (fun _ => False) x := haChk'.1
        refine ⟨x, ?_, ?_, hxChk,
          checkTToCheckFreevars n (fun _ => False) x hxChk⟩
        · rw [hctor]
        · simpa [Tint] using htEq
      | cons y rest2 =>
        rw [hta] at hop
        simp [convertTEqn.2, typeOp] at hop

theorem listAppendShape
    (s : HolFiniteMapExact Nat InferT) (n : Nat)
    (a b : InferT) (t : SemanticT)
    (haChk : checkT n (fun _ => False) (tWalkstar s a))
    (hop : typeOp .listAppend
      [convertT (tWalkstar s a), convertT (tWalkstar s b)] t) :
    ∃ x : InferT, tWalkstar s a = .app [x] TlistNum ∧
      convertT (tWalkstar s b) = .app [convertT x] TlistNum ∧
      t = .app [convertT x] TlistNum ∧
      checkT n (fun _ => False) x ∧
      checkFreevars n [] (convertT x) = true := by
  cases hta : tWalkstar s a with
  | uvar v =>
    rw [hta] at haChk
    simp at haChk
  | varDb k =>
    rw [hta] at hop
    simp [convertTEqn.1, typeOp] at hop
  | app args ctor =>
    cases args with
    | nil =>
      rw [hta] at hop
      simp [convertTEqn.2, typeOp] at hop
    | cons x rest =>
      cases rest with
      | nil =>
        rw [hta] at hop
        simp only [convertTEqn.2, List.map_cons, List.map_nil, typeOp] at hop
        rcases hop with ⟨hctor, hbeq, htEq⟩
        have haChk' : checkT n (fun _ => False) (.app [x] ctor) := by
          rw [← hta]
          exact haChk
        rw [checkT_app] at haChk'
        simp only [checkTList_cons, checkTList_nil] at haChk'
        have hxChk : checkT n (fun _ => False) x := haChk'.1
        rw [hctor] at hbeq
        have ht' : t = .app [convertT x] TlistNum := by
          rw [htEq, hbeq]
        refine ⟨x, ?_, hbeq, ht', hxChk,
          checkTToCheckFreevars n (fun _ => False) x hxChk⟩
        rw [hctor]
      | cons y rest2 =>
        rw [hta] at hop
        simp [convertTEqn.2, typeOp] at hop

end Flapjack.Compiler.Inference.InferEComplete
