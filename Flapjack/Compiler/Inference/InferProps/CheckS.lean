module

public import Flapjack.Compiler.Inference.InferProps.CheckT
public import Flapjack.Compiler.Inference.InferProps.UnifyCheck
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Structural
public import Flapjack.Compiler.Inference.InferProps.CheckInferTypeSubst
public import Flapjack.Compiler.Inference.InferProps.ClosedSubst
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.TypeSysProps.Environment
public import Flapjack.TypeSysProps.Abbrev
import Aesop

@[expose] public section

/-! The `check_s` invariant for pattern and expression inference. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferTDisplay
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.ConstrainOpSuccess
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Unify
  Flapjack.TypeSoundInvariants
  Flapjack.Translator.Monadic.MonadBase

noncomputable local instance instDecidableEqCheckS (α : Type) :
    DecidableEq α := Classical.typeDecidableEq α

/-- Re-exported canonical codec witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportWitness :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
    (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- A substitution checked against the first `n` unification variables and
well formed. -/
abbrev GoodSubst (tvs n : Nat) (s : HolFiniteMapExact Nat InferT) : Prop :=
  tWfs s ∧ checkS tvs (fun k => k < n) s

/-- The state-level `check_s` invariant. -/
abbrev GoodS (tvs : Nat) (s : InferState) : Prop :=
  GoodSubst tvs s.nextUvar s.subst

private theorem checkT0ToTvs {t : InferT} {tvs : Nat} {uvs : Nat → Prop}
    (h : checkT 0 uvs t) : checkT tvs uvs t := by
  have h' := checkTMore2.1 t 0 uvs h tvs
  simpa using h'

private theorem checkT_mono_le {t : InferT} {tvs n m : Nat}
    (h : checkT tvs (fun k => k < n) t) (hle : n ≤ m) :
    checkT tvs (fun k => k < m) t :=
  checkTMore4.1 t n tvs h m hle

private theorem checkT_app_intro {n : Nat} {uvs : Nat → Prop} {ts : List InferT}
    {tag : Nat} (h : checkTList n uvs ts) : checkT n uvs (.app ts tag) :=
  (checkT_app n tag uvs ts).mpr h

private theorem checkTList_cons_intro {n : Nat} {uvs : Nat → Prop} {t : InferT}
    {ts : List InferT} (h1 : checkT n uvs t) (h2 : checkTList n uvs ts) :
    checkTList n uvs (t :: ts) :=
  (checkTList_cons n uvs t ts).mpr ⟨h1, h2⟩

private theorem checkTList_nil_intro {n : Nat} {uvs : Nat → Prop} :
    checkTList n uvs ([] : List InferT) :=
  (checkTList_nil n uvs).mpr trivial

private theorem checkT_uvar_intro {tvs n v : Nat} (h : v < n) :
    checkT tvs (fun k => k < n) (.uvar v) :=
  (checkT_uvar tvs v (fun k => k < n)).mpr h

private theorem range_eq_countList : ∀ n : Nat, List.range n = Flapjack.countList n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, range_eq_countList n, Flapjack.countList]

private theorem inferTypeSubstFreshCheck
    (env : Namespace MlString MlString
      (List MlString × List SemanticT × Nat))
    (name : Ident MlString MlString) (tvsList : List MlString)
    (expected : List SemanticT) (tid : Nat) (fresh : List InferT)
    (s : InferState) (hctor : tenvCtorOk env)
    (hlook : @nsLookup MlString MlString
        (List MlString × List SemanticT × Nat)
        Flapjack.Basis.Pure.MlString.instDecidableEqMlString
        Flapjack.Basis.Pure.MlString.instDecidableEqMlString env name =
      some (tvsList, expected, tid))
    (hshape : ∃ base, fresh =
      (List.range tvsList.length).map (fun k => InferT.uvar (base + k)) ∧
      base + tvsList.length = s.nextUvar) :
    CheckTsPre (expected.map (inferTypeSubst (tvsList.zip fresh))) s := by
  rcases hshape with ⟨base, hfresh, hbound⟩
  intro t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨orig, horig, rfl⟩
  have hlook' : @nsLookup MlString MlString
      (List MlString × List SemanticT × Nat)
      (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
      (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString) env name =
      some (tvsList, expected, tid) := by
    have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
      (V := List MlString × List SemanticT × Nat)
      Flapjack.Basis.Pure.MlString.instDecidableEqMlString
      (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString)
      Flapjack.Basis.Pure.MlString.instDecidableEqMlString
      (Flapjack.TypeSysProps.instDecidableEq_flapjack MlString) env name
    rw [hlook] at irrel
    exact irrel.symm
  have hall := Flapjack.TypeSysProps.tenvCtorOk_lookup env name tvsList
    expected tid ⟨hctor, hlook'⟩
  have hfree : checkFreevars 0 tvsList orig = true :=
    List.all_eq_true.mp hall orig horig
  have hci := checkInferTypeSubst.1 orig tvsList base hfree
  have hfresh' : tvsList.zip fresh =
      tvsList.zip ((Flapjack.countList tvsList.length).map
        (fun n => InferT.uvar (base + n))) := by
    rw [hfresh, range_eq_countList]
  rw [hfresh']
  have hbound' : tvsList.length + base = s.nextUvar := by omega
  simpa [hbound'] using hci

private theorem tWfs_step {s s' : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some s') (hw : tWfs s) : tWfs s' :=
  tUnifyWfs s a b s' ⟨hw, huni⟩

private theorem checkS_step {tvs n : Nat}
    {s s' : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some s') (hw : tWfs s)
    (hcs : checkS tvs (fun k => k < n) s)
    (ha : checkT 0 (fun k => k < n) a) (hb : checkT 0 (fun k => k < n) b) :
    checkS tvs (fun k => k < n) s' :=
  tUnifyCheckS s tvs (fun k => k < n) a b s'
    ⟨huni, hw, hcs, checkT0ToTvs (tvs := tvs) ha,
      checkT0ToTvs (tvs := tvs) hb⟩

private theorem checkS_grow {tvs n m : Nat}
    {s : HolFiniteMapExact Nat InferT}
    (h : checkS tvs (fun k => k < n) s) (hle : n ≤ m) :
    checkS tvs (fun k => k < m) s :=
  checkSMore2 s n tvs h m hle

private theorem checkS_lift_succ {tvs n : Nat}
    {s : HolFiniteMapExact Nat InferT}
    (h : checkS tvs (fun k => k < n) s) :
    checkS tvs (fun k => k < n + 1) s :=
  checkSMore2 s n tvs h (n + 1) (Nat.le_succ n)

private theorem tWfs_pureAddConstraints_step
    {s1 s2 : HolFiniteMapExact Nat InferT} {ts : List (InferT × InferT)}
    (hp : pureAddConstraints s1 ts s2) (hw : tWfs s1) : tWfs s2 :=
  Flapjack.Compiler.Inference.InferProps.Constraints.pureAddConstraintsWfs
    s1 ts s2 ⟨hp, hw⟩

private theorem checkS_pureAddConstraints_step {tvs n : Nat}
    {s1 s2 : HolFiniteMapExact Nat InferT} {ts : List (InferT × InferT)}
    (hp : pureAddConstraints s1 ts s2) (hw : tWfs s1)
    (hcs : checkS tvs (fun k => k < n) s1)
    (hevery : ∀ p ∈ ts, checkT tvs (fun k => k < n) p.1 ∧
      checkT tvs (fun k => k < n) p.2) :
    checkS tvs (fun k => k < n) s2 :=
  pureAddConstraintsCheckS s1 tvs n ts s2 ⟨hp, hw, hevery, hcs⟩

private theorem checkT_plus_one0 {t : InferT} {n : Nat}
    (h : checkT 0 (fun k => k < n) t) :
    checkT 0 (fun k => k < n + 1) t :=
  checkTMore4.1 t n 0 h (n + 1) (Nat.le_succ n)

private theorem checkS_step_same {tvs n : Nat}
    {s s' : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some s') (hw : tWfs s)
    (hcs : checkS tvs (fun k => k < n) s)
    (ha : checkT 0 (fun k => k < n) a) (hb : checkT 0 (fun k => k < n) b) :
    checkS tvs (fun k => k < n) s' :=
  checkS_step huni hw hcs ha hb

private theorem checkS_step_grow {tvs n : Nat}
    {s s' : HolFiniteMapExact Nat InferT} {a b : InferT}
    (huni : tUnifyModel s a b = some s') (hw : tWfs s)
    (hcs : checkS tvs (fun k => k < n) s)
    (ha : checkT 0 (fun k => k < n + 1) a)
    (hb : checkT 0 (fun k => k < n + 1) b) :
    checkS tvs (fun k => k < n + 1) s' := by
  have hcs' := checkSMore2 s n tvs hcs (n + 1) (Nat.le_succ n)
  exact checkS_step huni hw hcs' ha hb

private theorem goodSubst_step {tvs n : Nat}
    {s s' : HolFiniteMapExact Nat InferT} {a b : InferT}
    (hgood : GoodSubst tvs n s) (huni : tUnifyModel s a b = some s')
    (ha : checkT 0 (fun k => k < n) a) (hb : checkT 0 (fun k => k < n) b) :
    GoodSubst tvs n s' := by
  have hw : tWfs s' := tUnifyWfs s a b s' ⟨hgood.1, huni⟩
  have hcs : checkS tvs (fun k => k < n) s' :=
    tUnifyCheckS s tvs (fun k => k < n) a b s'
      ⟨huni, hgood.1, hgood.2, checkT0ToTvs (tvs := tvs) ha,
        checkT0ToTvs (tvs := tvs) hb⟩
  exact ⟨hw, hcs⟩

private theorem goodSubst_grow {tvs n m : Nat}
    {s : HolFiniteMapExact Nat InferT} (hle : n ≤ m)
    (hgood : GoodSubst tvs n s) : GoodSubst tvs m s :=
  ⟨hgood.1, checkSMore2 s n tvs hgood.2 m hle⟩

private theorem goodSubst_pureAddConstraints {tvs n : Nat}
    {s1 s2 : HolFiniteMapExact Nat InferT} {ts : List (InferT × InferT)}
    (hp : pureAddConstraints s1 ts s2) (hgood : GoodSubst tvs n s1)
    (every : ∀ p ∈ ts, checkT tvs (fun k => k < n) p.1 ∧
      checkT tvs (fun k => k < n) p.2) :
    GoodSubst tvs n s2 := by
  constructor
  · exact Flapjack.Compiler.Inference.InferProps.Constraints.pureAddConstraintsWfs
      s1 ts s2 ⟨hp, hgood.1⟩
  · exact pureAddConstraintsCheckS s1 tvs n ts s2 ⟨hp, hgood.1, every, hgood.2⟩

private theorem checkZip {tvs n : Nat} {ts1 ts2 : List InferT}
    (h1 : ∀ x ∈ ts1, checkT tvs (fun k => k < n) x)
    (h2 : ∀ y ∈ ts2, checkT tvs (fun k => k < n) y) :
    ∀ p ∈ ts1.zip ts2,
      checkT tvs (fun k => k < n) p.1 ∧ checkT tvs (fun k => k < n) p.2 := by
  induction ts1 generalizing ts2 with
  | nil =>
    intro p hp
    simp at hp
  | cons a as ih =>
    intro p hp
    cases ts2 with
    | nil => simp at hp
    | cons b bs =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨h1 a (by simp), h2 b (by simp)⟩
      · exact ih (fun x hx => h1 x (by simp [hx]))
          (fun y hy => h2 y (by simp [hy])) p hp

/-- An operation that additionally preserves the `check_s` state invariant.
`Pre` only contains state predicates monotone in `nextUvar`. The `GoodS`
component is threaded separately. -/
private def YieldsS (tvs : Nat) (Pre : InferState → Prop) {α ε : Type}
    (op : M InferState α ε) (Post : α → InferState → Prop) : Prop :=
  ∀ s x s', op s = (.success x, s') → GoodS tvs s → Pre s →
    s.nextUvar ≤ s'.nextUvar ∧ GoodS tvs s' ∧ Post x s'

private theorem yieldsSRet {tvs : Nat} {Pre : InferState → Prop} {α ε : Type}
    {Post : α → InferState → Prop} (x : α)
    (hpost : ∀ s, Pre s → Post x s) :
    YieldsS tvs Pre (ret (state := InferState) (exception := ε) x) Post := by
  intro s x' s' hrun hgood hPre
  rcases (retSuccess (state := InferState) (exception := ε) x s x' s').1 hrun with
    ⟨rfl, rfl⟩
  exact ⟨le_refl _, hgood, hpost s hPre⟩

private theorem yieldsSFailwith {tvs : Nat} {Pre : InferState → Prop}
    {α error : Type} {Post : α → InferState → Prop} (l : LocErrInfo) (msg : error) :
    YieldsS tvs Pre (failwith (state := InferState) (value := α) l msg) Post := by
  intro s x s' hrun _ _
  simp [failwith] at hrun

private theorem yieldsSGuard {tvs : Nat} {Pre : InferState → Prop}
    {error : Type} {Post : Unit → InferState → Prop} (p : Bool) (l : LocErrInfo)
    (msg : error) (hpost : ∀ s, Pre s → Post () s) :
    YieldsS tvs Pre (guard (state := InferState) p l msg) Post := by
  intro s x s' hrun hgood hPre
  rcases (guardSuccess p l msg s x s').1 hrun with ⟨_, rfl, rfl⟩
  exact ⟨le_refl _, hgood, hpost s hPre⟩

private theorem yieldsSLookupStEx {tvs : Nat} {Pre : InferState → Prop}
    {α : Type} {Post : α → InferState → Prop} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString α)
    (hpost : ∀ s v, Pre s → nsLookup env id = some v → Post v s) :
    YieldsS tvs Pre (lookupStEx (state := InferState) l kind id env) Post := by
  intro s v s' hrun hgood hPre
  rcases (lookupStExSuccess l kind id env s v s').1 hrun with ⟨hlook, rfl⟩
  exact ⟨le_refl _, hgood, hpost s v hPre hlook⟩

private theorem yieldsSFreshUvar {tvs : Nat} {Pre : InferState → Prop}
    {ε : Type} {Post : InferT → InferState → Prop}
    (hpost : ∀ s, Pre s →
      Post (.uvar s.nextUvar) { s with nextUvar := s.nextUvar + 1 }) :
    YieldsS tvs Pre (freshUvar (ε := ε)) Post := by
  intro s t s' hrun hgood hPre
  rcases (freshUvarSuccess (ε := ε) s t s').1 hrun with ⟨rfl, rfl⟩
  have hcs : checkS tvs (fun k => k < s.nextUvar + 1) s.subst :=
    checkSMore s.subst tvs s.nextUvar hgood.2
  exact ⟨Nat.le_succ _, ⟨hgood.1, hcs⟩, hpost s hPre⟩

private theorem yieldsSFreshUvars {tvs : Nat} {Pre : InferState → Prop}
    {ε : Type} (n : Nat) {Post : List InferT → InferState → Prop}
    (hpost : ∀ s, Pre s →
      Post ((List.range n).map (fun k => InferT.uvar (s.nextUvar + k)))
        { s with nextUvar := s.nextUvar + n }) :
    YieldsS tvs Pre (freshUvars (ε := ε) n) Post := by
  intro s ts s' hrun hgood hPre
  rcases (nFreshUvarSuccess (ε := ε) n s ts s').1 hrun with ⟨rfl, rfl⟩
  have hcs : checkS tvs (fun k => k < s.nextUvar + n) s.subst :=
    checkSMore2 s.subst s.nextUvar tvs hgood.2 (s.nextUvar + n)
      (Nat.le_add_right _ _)
  exact ⟨Nat.le_add_right _ _, ⟨hgood.1, hcs⟩, hpost s hPre⟩

private theorem yieldsSAddConstraintModel {tvs : Nat} (l : LocErrInfo)
    (a b : InferT) :
    YieldsS tvs
      (fun s => checkT 0 (fun k => k < s.nextUvar) a ∧
        checkT 0 (fun k => k < s.nextUvar) b)
      (addConstraintModel l a b) (fun (_ : Unit) (_ : InferState) => True) := by
  intro s x s' hrun hgood hpre
  rcases (addConstraintSuccess l a b s s' x).1 hrun with ⟨rfl, s1, huni, rfl⟩
  have hstep := goodSubst_step hgood huni hpre.1 hpre.2
  exact ⟨le_refl _, hstep, trivial⟩

private theorem yieldsSAddConstraintsModel {tvs : Nat} (l : LocErrInfo)
    (ts1 ts2 : List InferT) :
    YieldsS tvs (fun s => CheckTsPre ts1 s ∧ CheckTsPre ts2 s)
      (addConstraintsModel l ts1 ts2) (fun (_ : Unit) (_ : InferState) => True) := by
  intro s x s' hrun hgood hpre
  rcases (addConstraintsSuccess l ts1 ts2 s s' x).1 hrun with
    ⟨_, rfl, hnu, _, hpure⟩
  have h1 : ∀ a ∈ ts1, checkT tvs (fun k => k < s.nextUvar) a :=
    fun a ha => checkT0ToTvs (tvs := tvs) (hpre.1 a ha)
  have h2 : ∀ b ∈ ts2, checkT tvs (fun k => k < s.nextUvar) b :=
    fun b hb => checkT0ToTvs (tvs := tvs) (hpre.2 b hb)
  have every := checkZip h1 h2
  have hstep : GoodSubst tvs s.nextUvar s'.subst :=
    goodSubst_pureAddConstraints hpure hgood every
  refine ⟨le_of_eq hnu, ?_, trivial⟩
  show GoodSubst tvs s'.nextUvar s'.subst
  rw [← hnu]
  exact hstep

private theorem yieldsSBind {tvs : Nat} {Pre : InferState → Prop}
    {α β ε : Type} {op : M InferState α ε} {next : α → M InferState β ε}
    {Post1 : α → InferState → Prop} {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre) (hop : YieldsS tvs Pre op Post1)
    (hnext : ∀ a, YieldsS tvs (fun s => Pre s ∧ Post1 a s) (next a) Post2) :
    YieldsS tvs Pre (bind op next) Post2 := by
  intro s x s' hrun hgood hPre
  rw [bindSuccess] at hrun
  rcases hrun with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hgood hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext a s1 x s' hnextRun h1.2.1 ⟨hPre1, h1.2.2⟩
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

private theorem yieldsSIgnoreBind {tvs : Nat} {Pre : InferState → Prop}
    {α β ε : Type} {op : M InferState α ε} {next : M InferState β ε}
    {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre) (hop : YieldsS tvs Pre op (fun _ _ => True))
    (hnext : YieldsS tvs Pre next Post2) :
    YieldsS tvs Pre (ignoreBind op next) Post2 := by
  intro s x s' hrun hgood hPre
  rw [ignoreBindSuccess] at hrun
  rcases hrun with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hgood hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext s1 x s' hnextRun h1.2.1 hPre1
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

private theorem yieldsSSkip {tvs : Nat} {Pre : InferState → Prop}
    {α β ε : Type} {op : M InferState α ε} {next : M InferState β ε}
    {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre) (hop : YieldsS tvs Pre op (fun _ _ => True))
    (hnext : YieldsS tvs Pre next Post2) :
    YieldsS tvs Pre (bind op (fun (_ : α) => next)) Post2 := by
  intro s x s' hrun hgood hPre
  rw [bindSuccess] at hrun
  rcases hrun with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hgood hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext s1 x s' hnextRun h1.2.1 hPre1
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

private theorem yieldsSStrengthenPre {tvs : Nat} {P Q : InferState → Prop}
    {α ε : Type} {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : YieldsS tvs P op Post) : YieldsS tvs (fun s => P s ∧ Q s) op Post := by
  intro s x s' hrun hgood hpre
  exact h s x s' hrun hgood hpre.1

private theorem yieldsSWeakenPre {tvs : Nat} {P Q : InferState → Prop}
    {α ε : Type} {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : YieldsS tvs P op Post) (himp : ∀ s, Q s → P s) :
    YieldsS tvs Q op Post := by
  intro s x s' hrun hgood hq
  exact h s x s' hrun hgood (himp s hq)

private theorem preMonoConst {P : Prop} :
    PreMono (fun _ : InferState => P) := by
  intro _ _ _ h
  exact h

private theorem preMonoPatBindings (bindings : PatternBindings) :
    PreMono (fun s : InferState => ∀ entry ∈ bindings,
      checkT 0 (fun k => k < s.nextUvar) entry.2) := by
  intro s s' hle h entry hentry
  exact preMonoCheckT entry.2 s s' hle (h entry hentry)

macro "pre_mono_s" : tactic =>
  `(tactic| (
    all_goals repeat' (first
      | apply preMonoAnd
      | apply preMonoIenv
      | apply preMonoCheckTs
      | apply preMonoCheckTAt
      | apply preMonoCheckT
      | apply preMonoPatBindings
      | apply preMonoTrue
      | apply preMonoConst
      | (intro s s' hle h
         first
         | exact h
         | exact h.1
         | exact h.2
         | exact h.1.1
         | exact h.1.2
         | exact h.2.1
         | exact h.2.2))))

private theorem yieldsSRetAppNil {tvs : Nat} {Pre : InferState → Prop}
    {ε : Type} (tag : Nat) :
    YieldsS tvs Pre
      (ret (state := InferState) (exception := ε) (.app ([] : List InferT) tag))
      CheckTPost := by
  apply yieldsSRet
  intro s _
  simp

private theorem yieldsSFreshUvarCheckT {tvs : Nat} {Pre : InferState → Prop} :
    YieldsS tvs Pre (freshUvar (ε := Option Locs × MlString)) CheckTPost := by
  apply yieldsSFreshUvar
  intro s _
  simp

private theorem yieldsSFreshUvarsCheckTs {tvs : Nat} {Pre : InferState → Prop}
    (n : Nat) :
    YieldsS tvs Pre (freshUvars (ε := Option Locs × MlString) n) CheckTsPre := by
  apply yieldsSFreshUvars
  intro s _ t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨k, hk, rfl⟩
  have hk' := List.mem_range.mp hk
  simp only [checkT_uvar]
  omega

private theorem yieldsSFreshUvarsRangeCheckTs {tvs : Nat} {Pre : InferState → Prop}
    (n : Nat) :
    YieldsS tvs Pre (freshUvars (ε := Option Locs × MlString) n)
      (fun fresh s' => CheckTsPre fresh s' ∧
        ∃ base, fresh = (List.range n).map (fun k => InferT.uvar (base + k)) ∧
          base + n = s'.nextUvar) := by
  apply yieldsSFreshUvars
  intro s _
  refine ⟨?_, s.nextUvar, rfl, rfl⟩
  intro t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨k, hk, rfl⟩
  have hk' := List.mem_range.mp hk
  simp only [checkT_uvar]
  omega

private theorem yieldsSFreshUvarsLenCheckTs {tvs : Nat} {Pre : InferState → Prop}
    (n : Nat) :
    YieldsS tvs Pre (freshUvars (ε := Option Locs × MlString) n)
      (fun fresh s' => fresh.length = n ∧ CheckTsPre fresh s') := by
  apply yieldsSFreshUvars
  intro s _
  constructor
  · simp
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    have hk' : k < n := List.mem_range.mp hk
    show checkT 0 (fun j => j < s.nextUvar + n) (.uvar (s.nextUvar + k))
    simp only [checkT_uvar]
    omega

private theorem yieldsSCheckDups {tvs : Nat} {Pre : InferState → Prop}
    {α error : Type} {Post : Unit → InferState → Prop}
    (l : LocErrInfo) (f : α → error) (xs : List α)
    (hpost : ∀ s, Pre s → Post () s) :
    YieldsS tvs Pre (checkDups (state := InferState) (error := error) l f xs) Post := by
  intro s x s' hrun hgood hPre
  rcases (checkDups_success l f xs s x s').1 hrun with ⟨hstate, _⟩
  rw [hstate]
  exact ⟨le_refl _, hgood, hpost s hPre⟩

private theorem yieldsSTypeNameCheckSubst {tvs : Nat} {Pre : InferState → Prop}
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (typ : AstT) :
    YieldsS tvs Pre
      (typeNameCheckSubst (state := InferState) l f env fvs typ)
      (fun r _ => r = typeNameSubst env typ ∧ checkFreevarsAst fvs typ = true ∧
        checkTypeNames env typ = true) := by
  intro s r s' hrun hgood hPre
  have hstate := typeNameCheckPreservesState l f env fvs typ s
  rw [hrun] at hstate
  simp only at hstate
  rcases (typeNameCheckSubstThm.1 typ l f env fvs s r s' hrun) with
    ⟨hfree, hnames, hr⟩
  rw [hstate]
  exact ⟨le_refl _, hgood, hr, hfree, hnames⟩

set_option linter.unusedTactic false in
private theorem opSimpleArgsCheck {op : Op} {args : List InferT} {res : InferT}
    (h : Core.opSimpleConstraints op = (true, args, res)) :
    ∀ uvs, ∀ t ∈ args, checkT 0 uvs t := by
  intro uvs t ht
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
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil, checkT_uvar,
           List.mem_replicate, List.not_mem_nil]))
    | (rcases h with ⟨_, hargs, _⟩
       cases hargs
       all_goals
         aesop (add simp [checkT_app, checkTList_cons, checkTList_nil, checkT_uvar,
           List.mem_replicate, List.not_mem_nil]))

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
private theorem constrainOpGoodS (l : LocErrInfo) (tvs : Nat) (op : Op)
    (ts : List InferT) (t : InferT) (st st' : InferState)
    (h : constrainOpModel l op ts st =
        ((.success t : Exc InferT (Option Locs × MlString)), st') ∧
      tWfs st.subst ∧
      (∀ x ∈ ts, checkT 0 (fun k => k < st.nextUvar) x) ∧
      checkS tvs (fun k => k < st.nextUvar) st.subst) :
    tWfs st'.subst ∧ checkS tvs (fun k => k < st'.nextUvar) st'.subst := by
  rcases h with ⟨hrun, hw, hts, hcs⟩
  have hgood' : tWfs st'.subst ∧ checkS tvs (fun k => k < st'.nextUvar) st'.subst := by
    rw [constrainOpSuccess l op ts st t st'] at hrun
    rcases hrun with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨a, p, hop, heq⟩
      cases hsupp : TypeSystemHOL.supportedArith a p with
      | none =>
        simp [hsupp, failwith] at heq
      | some arity =>
        by_cases hlen : ts.length = arity
        · simp [hsupp, hlen] at heq
          rw [bindSuccess] at heq
          rcases heq with ⟨u, st1, hadd, hret⟩
          rcases (retSuccess (state := InferState)
              (exception := Option Locs × MlString)
              (.app [] (Core.tNumOf p)) st1 t st').1 hret with ⟨_, hst1⟩
          have hargs : CheckTsPre
              (List.replicate arity (.app [] (Core.tNumOf p))) st := by
            intro x hx
            rw [List.mem_replicate] at hx
            rcases hx with ⟨_, rfl⟩
            simp
          have hy := yieldsSAddConstraintsModel (tvs := tvs) l ts
            (List.replicate arity (.app [] (Core.tNumOf p))) st u st1 hadd
            ⟨hw, hcs⟩ ⟨hts, hargs⟩
          rcases hy with ⟨_, hgood1, _⟩
          rw [hst1] at hgood1
          exact hgood1
        · simp [hsupp, hlen, failwith] at heq
    all_goals
      repeat (rcases h with ⟨w, h⟩)
      have hts1 : ∀ x ∈ ts, checkT 0 (fun k => k < st.nextUvar + 1) x := by
        intro x hx
        exact checkTMore4.1 x st.nextUvar 0 (hts x hx) (st.nextUvar + 1)
          (Nat.le_succ _)
      try simp_all only [checkT_app, checkT_uvar, checkTList_cons,
        checkTList_nil, List.mem_cons, List.mem_replicate, List.not_mem_nil,
        freshUvarSuccess]
      all_goals constructor
      all_goals
        repeat' (first
          | assumption
          | trivial
          | apply checkT_app_intro
          | apply checkTList_cons_intro
          | apply checkTList_nil_intro
          | (apply checkT_uvar_intro
             exact Nat.lt_succ_self _)
          | (apply hts
             simp only [or_false, true_or, or_true]
             done)
          | (apply hts1
             simp only [or_false, true_or, or_true]
             done)
          | (refine tWfs_step (by assumption) ?_)
          | (refine checkS_step_same (by assumption) ?_ ?_ ?_ ?_)
          | (refine checkS_lift_succ ?_))
  exact hgood'

/-- Original `constrain_op_check_s`: successful primitive-operator constraints
preserve the checked-type predicate of the substitution.
The underlying inference model definition is equal to HOL's definition for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 49 lines from the Theorem line through QED (1880-1928);
the Lean total is 1544 lines in CheckS.lean shared across all three check_s
theorems and helpers, combined HOL 508 lines (3.0x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "constrain_op_check_s"
  (fmap_as_finite_support := [subst])]
theorem constrainOpCheckS (l : LocErrInfo) (tvs : Nat) (op : Op)
    (ts : List InferT) (t : InferT) (st st' : InferState) :
    constrainOpModel l op ts st =
        ((.success t : Exc InferT (Option Locs × MlString)), st') ∧
      tWfs st.subst ∧
      (∀ x ∈ ts, checkT 0 (fun k => k < st.nextUvar) x) ∧
      checkS tvs (fun k => k < st.nextUvar) st.subst →
    checkS tvs (fun k => k < st'.nextUvar) st'.subst := by
  rintro h
  exact (constrainOpGoodS l tvs op ts t st st' h).2

private theorem yieldsSConstrainOpModel (tvs : Nat) (l : LocErrInfo)
    (op : Op) (ts : List InferT) :
    YieldsS tvs (CheckTsPre ts) (constrainOpModel l op ts) CheckTPost := by
  intro s t s' hrun hgood hpre
  have hg := constrainOpGoodS l tvs op ts t s s' ⟨hrun, hgood.1, hpre, hgood.2⟩
  exact ⟨constrainOpNextUvarMono l op ts s t s' hrun, ⟨hg.1, hg.2⟩,
    constrainOpCheckT l () op ts t s s' ⟨hrun, hpre⟩⟩

private abbrev CtorPreGood (cenv : Flapjack.Compiler.Inference.Infer.Env)
    (name : Ident MlString MlString) (ctorTvs : List MlString)
    (expected : List SemanticT) (tid : Nat)
    (r : List InferT × PatternBindings) (fresh : List InferT)
    (s : InferState) : Prop :=
  (True ∧ nsLookup cenv.infC name = some (ctorTvs, expected, tid)) ∧
    PatsPost r s ∧ CheckTsPre fresh s ∧
      CheckTsPre (expected.map (inferTypeSubst (ctorTvs.zip fresh))) s

private theorem preMonoCtorPreGood {cenv : Flapjack.Compiler.Inference.Infer.Env}
    {name : Ident MlString MlString} {ctorTvs : List MlString}
    {expected : List SemanticT} {tid : Nat}
    {r : List InferT × PatternBindings} {fresh : List InferT} :
    PreMono (CtorPreGood cenv name ctorTvs expected tid r fresh) := by
  intro s s' hle h
  rcases h with ⟨hlook, hpat, hfresh, hexp⟩
  exact ⟨hlook, preMonoPats r s s' hle hpat,
    preMonoCheckTs fresh s s' hle hfresh,
    preMonoCheckTs _ s s' hle hexp⟩

private abbrev ExpCtorPreGood (env : Flapjack.Compiler.Inference.Infer.Env)
    (name : Ident MlString MlString) (ctorTvs : List MlString)
    (expected : List SemanticT) (tid : Nat) (actual fresh : List InferT)
    (s : InferState) : Prop :=
  ((IenvPre env s ∧ nsLookup env.infC name = some (ctorTvs, expected, tid)) ∧
      CheckTsPre actual s) ∧
    CheckTsPre fresh s ∧
      CheckTsPre (expected.map (inferTypeSubst (ctorTvs.zip fresh))) s

private theorem preMonoExpCtorPreGood {env : Flapjack.Compiler.Inference.Infer.Env}
    {name : Ident MlString MlString} {ctorTvs : List MlString}
    {expected : List SemanticT} {tid : Nat} {actual fresh : List InferT} :
    PreMono (ExpCtorPreGood env name ctorTvs expected tid actual fresh) := by
  intro s s' hle h
  rcases h with ⟨⟨⟨hval, hlook⟩, hactual⟩, hfresh, hexp⟩
  exact ⟨⟨⟨preMonoIenv env s s' hle hval, hlook⟩,
      preMonoCheckTs actual s s' hle hactual⟩,
    preMonoCheckTs fresh s s' hle hfresh,
    preMonoCheckTs _ s s' hle hexp⟩

private theorem yieldsSRetPatNil {tvs : Nat} (tag : Nat) :
    YieldsS tvs (fun _ : InferState => True)
      (ret (state := InferState) (exception := Option Locs × MlString)
        (.app ([] : List InferT) tag, ([] : PatternBindings))) PatPost := by
  apply yieldsSRet
  intro s _
  simp [PatPost]

mutual
private theorem yieldsSInferPatternModel (tvs : Nat) (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk cenv.infC)
    (habbrev : tenvAbbrevOk cenv.infT) (p : Pat) :
    YieldsS tvs (fun _ : InferState => True) (inferPatternModel l cenv p) PatPost := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · apply yieldsSFreshUvar
      intro s _
      simp
    · intro t
      apply yieldsSRet
      intro s hpre
      rcases hpre with ⟨_, ht⟩
      refine ⟨?_, ht⟩
      intro entry hentry
      simp only [List.mem_singleton] at hentry
      rw [hentry]
      exact ht
  | pany =>
    simp only [inferPatternModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · apply yieldsSFreshUvar
      intro s _
      simp
    · intro t
      apply yieldsSRet
      intro s hpre
      rcases hpre with ⟨_, ht⟩
      exact ⟨fun entry he => by simp at he, ht⟩
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel]
      exact yieldsSRetPatNil 5
    | char _ =>
      simp only [inferPatternModel]
      exact yieldsSRetPatNil 2
    | strLit _ =>
      simp only [inferPatternModel]
      exact yieldsSRetPatNil 8
    | word8 _ =>
      simp only [inferPatternModel]
      exact yieldsSRetPatNil 12
    | word64 _ =>
      simp only [inferPatternModel]
      exact yieldsSRetPatNil 11
    | float64 _ =>
      simp only [inferPatternModel]
      exact yieldsSFailwith l (ofString "Floats cannot be used in patterns")
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := PatsPost)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSInferPatternsModel tvs l cenv hctor habbrev ps
      · intro r
        rcases r with ⟨ts, bindings⟩
        apply yieldsSRet
        intro s hpre
        rcases hpre with ⟨_, henv, hts⟩
        refine ⟨henv, ?_⟩
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hts
    | some name =>
      simp only [inferPatternModel]
      refine yieldsSBind (Pre := fun _ : InferState => True)
        (Post1 := fun (v : List MlString × List SemanticT × Nat) (_ : InferState) =>
          nsLookup cenv.infC name = some v) (by pre_mono_s) ?_ ?_
      · apply yieldsSLookupStEx
        intro s v _ hlook
        exact hlook
      · intro p1
        rcases p1 with ⟨ctorTvs, expected, tid⟩
        refine yieldsSBind (Post1 := PatsPost) (by pre_mono_s) ?_ ?_
        · exact yieldsSWeakenPre
            (yieldsSInferPatternsModel tvs l cenv hctor habbrev ps)
            (fun _ _ => trivial)
        · intro p2
          rcases p2 with ⟨actual, bindings⟩
          refine yieldsSBind
            (Post1 := fun fresh s => CheckTsPre fresh s ∧
              ∃ base, fresh = (List.range ctorTvs.length).map
                (fun k => InferT.uvar (base + k)) ∧
                base + ctorTvs.length = s.nextUvar)
            (by pre_mono_s) ?_ ?_
          · exact yieldsSFreshUvarsRangeCheckTs ctorTvs.length
          · intro fresh
            refine yieldsSWeakenPre
              (P := CtorPreGood cenv name ctorTvs expected tid
                (actual, bindings) fresh) ?_ ?_
            · refine yieldsSIgnoreBind
                (Pre := CtorPreGood cenv name ctorTvs expected tid
                  (actual, bindings) fresh)
                (by exact preMonoCtorPreGood) ?_ ?_
              · exact yieldsSGuard
                  (Post := fun (_ : Unit) (_ : InferState) => True)
                  (decide (actual.length = expected.length)) l
                  (MlString.concat [ofString "Constructor ", idToString name,
                    ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                    ofString " arguments, but expected ",
                    .implode (Flapjack.holNumToDecString expected.length)])
                  (fun _ _ => trivial)
              · refine yieldsSIgnoreBind
                  (Pre := CtorPreGood cenv name ctorTvs expected tid
                    (actual, bindings) fresh)
                  (by exact preMonoCtorPreGood) ?_ ?_
                · refine yieldsSWeakenPre (yieldsSAddConstraintsModel
                    (tvs := tvs) l actual
                    (expected.map (inferTypeSubst (ctorTvs.zip fresh)))) ?_
                  intro s h
                  rcases h with ⟨_, hpat, _, hexp⟩
                  exact ⟨hpat.2, hexp⟩
                · apply yieldsSRet
                  intro s h
                  rcases h with ⟨_, hpat, hfresh, _⟩
                  refine ⟨hpat.1, ?_⟩
                  rw [checkT_app]
                  exact (checkTListForall 0
                    (fun k => k < s.nextUvar) fresh).mpr hfresh
            · intro s h
              rcases h with ⟨⟨⟨_, hlook⟩, hpat⟩, hfresh, base,
                hfreshEq, hbaseEq⟩
              refine ⟨⟨trivial, hlook⟩, hpat, hfresh, ?_⟩
              exact inferTypeSubstFreshCheck cenv.infC name ctorTvs expected
                tid fresh s hctor hlook ⟨base, hfreshEq, hbaseEq⟩
  | pref p =>
    simp only [inferPatternModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferPatternModel tvs l cenv hctor habbrev p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsSRet
      intro s hpre
      rcases hpre with ⟨_, henv, ht⟩
      exact ⟨henv, by simpa [checkT] using ht⟩
  | pas p name =>
    simp only [inferPatternModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferPatternModel tvs l cenv hctor habbrev p
    · intro r
      rcases r with ⟨t, bindings⟩
      apply yieldsSRet
      intro s hpre
      rcases hpre with ⟨_, henvPat, ht⟩
      refine ⟨?_, ht⟩
      intro entry hentry
      simp only [List.mem_append, List.mem_singleton] at hentry
      rcases hentry with hb | rfl
      · exact henvPat entry hb
      · exact ht
  | ptannot p typ =>
    simp only [inferPatternModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferPatternModel tvs l cenv hctor habbrev p
    · intro r
      rcases r with ⟨t, bindings⟩
      refine yieldsSBind
        (Post1 := fun (typ' : SemanticT) (_ : InferState) =>
          typ' = typeNameSubst cenv.infT typ ∧
            checkFreevarsAst [] typ = true ∧ checkTypeNames cenv.infT typ = true)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSTypeNameCheckSubst l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          cenv.infT [] typ
      · intro typ'
        refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
        · refine yieldsSWeakenPre (yieldsSAddConstraintModel
            (tvs := tvs) l t (inferTypeSubst [] typ')) ?_
          intro s h
          rcases h with ⟨⟨_, hpat⟩, htypEq, hfree, hnames⟩
          refine ⟨hpat.2, ?_⟩
          rw [htypEq]
          have hfree' := Flapjack.TypeSysProps.checkFreevarsTypeNameSubst
            [] typ 0 cenv.infT ⟨habbrev, hnames, hfree⟩
          have hempty := inferTypeSubstEmptyCheck.1
            (typeNameSubst cenv.infT typ) hfree'
          exact checkTMore.1 (inferTypeSubst [] (typeNameSubst cenv.infT typ))
            0 hempty (fun k => k < s.nextUvar)
        · apply yieldsSRet
          intro s h
          rcases h with ⟨⟨_, hpat⟩, _⟩
          exact hpat
termination_by sizeOf p

private theorem yieldsSInferPatternsModel (tvs : Nat) (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk cenv.infC)
    (habbrev : tenvAbbrevOk cenv.infT) (ps : List Pat) :
    YieldsS tvs (fun _ : InferState => True) (inferPatternsModel l cenv ps) PatsPost := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel]
    apply yieldsSRet
    intro s _
    exact ⟨fun entry he => by simp at he, fun t ht => by simp at ht⟩
  | cons p ps =>
    simp only [inferPatternsModel]
    refine yieldsSBind (Pre := fun _ : InferState => True) (Post1 := PatPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferPatternModel tvs l cenv hctor habbrev p
    · intro r
      rcases r with ⟨t, bindings⟩
      refine yieldsSBind (Post1 := PatsPost) (by pre_mono_s) ?_ ?_
      · exact yieldsSWeakenPre
          (yieldsSInferPatternsModel tvs l cenv hctor habbrev ps)
          (fun _ _ => trivial)
      · intro r2
        rcases r2 with ⟨ts, rest⟩
        apply yieldsSRet
        intro s hpre
        rcases hpre with ⟨hpre1, henvRest, htsRest⟩
        rcases hpre1 with ⟨_, henvPat, ht⟩
        refine ⟨?_, ?_⟩
        · intro entry hentry
          simp only [List.mem_append] at hentry
          rcases hentry with hrest | hbind
          · exact henvRest entry hrest
          · exact henvPat entry hbind
        · intro ty hty
          simp only [List.mem_cons] at hty
          rcases hty with rfl | hts
          · exact ht
          · exact htsRest ty hts
termination_by sizeOf ps
end

/-- Original `infer_p_check_s`: successful pattern inference preserves the
checked-type predicate of the substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 70 lines from the Theorem line through QED (1577-1646);
the Lean total is 1544 lines in CheckS.lean shared across all three check_s
theorems and helpers, combined HOL 508 lines (3.0x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_p_check_s"
  (fmap_as_finite_support := [subst])]
theorem inferPatternCheckS :
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (p : Pat) (st : InferState) (t : InferT) (env : PatternBindings)
      (st' : InferState) (tvs : Nat),
      inferPatternModel l cenv p st = (.success (t, env), st') ∧
        tWfs st.subst ∧ tenvCtorOk cenv.infC ∧ tenvAbbrevOk cenv.infT ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst) ∧
    (∀ (l : LocErrInfo) (cenv : Flapjack.Compiler.Inference.Infer.Env)
      (ps : List Pat) (st : InferState) (ts : List InferT)
      (env : PatternBindings) (st' : InferState) (tvs : Nat),
      inferPatternsModel l cenv ps st = (.success (ts, env), st') ∧
        tWfs st.subst ∧ tenvCtorOk cenv.infC ∧ tenvAbbrevOk cenv.infT ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst) := by
  constructor
  · intro l cenv p st t env st' tvs h
    rcases h with ⟨hrun, hw, hctor, habbrev, hcs⟩
    have hy := yieldsSInferPatternModel tvs l cenv hctor habbrev p
      st (t, env) st' hrun ⟨hw, hcs⟩ trivial
    exact hy.2.1.2
  · intro l cenv ps st ts env st' tvs h
    rcases h with ⟨hrun, hw, hctor, habbrev, hcs⟩
    have hy := yieldsSInferPatternsModel tvs l cenv hctor habbrev ps
      st (ts, env) st' hrun ⟨hw, hcs⟩ trivial
    exact hy.2.1.2

mutual
private theorem yieldsSInferExpModel (tvs : Nat) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk env.infC)
    (habbrev : tenvAbbrevOk env.infT) (e : AstHOL.Exp) :
    YieldsS tvs (IenvPre env) (inferExpModel l env e) CheckTPost := by
  cases e with
  | raise e =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e
    · intro t2
      refine yieldsSSkip (by pre_mono_s) ?_ ?_
      · refine yieldsSWeakenPre
          (yieldsSAddConstraintModel (tvs := tvs) l t2 (.app [] 3)) ?_
        intro s h
        exact ⟨h.2, checkT_app_intro (ts := []) (tag := 3) checkTList_nil_intro⟩
      · refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
        · exact yieldsSFreshUvarCheckT
        · intro t1
          apply yieldsSRet
          intro s hpre
          exact hpre.2
  | handle e pes =>
    simp only [inferExpModel]
    by_cases hpes : pes = []
    · simp only [hpes, ite_true]
      exact yieldsSFailwith l (ofString "No patterns in handle")
    · simp only [hpes, ite_false]
      refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSInferExpModel tvs l env hctor habbrev e
      · intro t1
        refine yieldsSSkip (by pre_mono_s) ?_ ?_
        · refine yieldsSWeakenPre
            (yieldsSInferPesModel tvs l env hctor habbrev pes (.app [] 3) t1) ?_
          intro s h
          exact ⟨h.1, checkT_app_intro (ts := []) (tag := 3) checkTList_nil_intro,
            h.2⟩
        · apply yieldsSRet
          intro s hpre
          exact hpre.2
  | lit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 5
    | char _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 2
    | strLit _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 8
    | word8 _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 12
    | word64 _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 11
    | float64 _ =>
      simp only [inferExpModel]
      exact yieldsSRetAppNil 14
  | var id =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env)
      (Post1 := fun v s => checkT v.1 (fun k => k < s.nextUvar) v.2)
      (by pre_mono_s) ?_ ?_
    · apply yieldsSLookupStEx
      intro s v hpre hlook
      unfold IenvPre ienvValOk at hpre
      have irrel := nsLookup_decEq_irrel (M := MlString) (N := MlString)
        Flapjack.Basis.Pure.MlString.instDecidableEqMlString
        (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack MlString)
        Flapjack.Basis.Pure.MlString.instDecidableEqMlString
        (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack MlString)
        env.infV id
      rw [irrel] at hlook
      exact hpre id v hlook
    · intro p1
      rcases p1 with ⟨tvsN, t⟩
      refine yieldsSBind
        (Post1 := fun uvs s => uvs.length = tvsN ∧ CheckTsPre uvs s)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSFreshUvarsLenCheckTs tvsN
      · intro uvs
        apply yieldsSRet
        intro s hpre
        rcases hpre with ⟨⟨_, ht⟩, hlen, huvars⟩
        apply checkTInferDeBruijnSubst uvs t 0 (fun k => k < s.nextUvar)
        constructor
        · simpa [hlen] using ht
        · exact huvars
  | con cn es =>
    cases cn with
    | none =>
      simp only [inferExpModel]
      refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTsPre)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSInferExpListModel tvs l env hctor habbrev es
      · intro ts
        apply yieldsSRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        exact (checkTListForall 0 (fun k => k < s.nextUvar) ts).mpr hpre.2
    | some name =>
      simp only [inferExpModel]
      refine yieldsSBind (Pre := IenvPre env)
        (Post1 := fun (v : List MlString × List SemanticT × Nat) (_ : InferState) =>
          nsLookup env.infC name = some v) (by pre_mono_s) ?_ ?_
      · apply yieldsSLookupStEx
        intro s v _ hlook
        exact hlook
      · intro p1
        rcases p1 with ⟨ctorTvs, expected, tid⟩
        refine yieldsSBind (Post1 := CheckTsPre) (by pre_mono_s) ?_ ?_
        · exact yieldsSWeakenPre
            (yieldsSInferExpListModel tvs l env hctor habbrev es)
            (fun s h => h.1)
        · intro actual
          refine yieldsSBind
            (Post1 := fun fresh s => CheckTsPre fresh s ∧
              ∃ base, fresh = (List.range ctorTvs.length).map
                (fun k => InferT.uvar (base + k)) ∧
                base + ctorTvs.length = s.nextUvar)
            (by pre_mono_s) ?_ ?_
          · exact yieldsSFreshUvarsRangeCheckTs ctorTvs.length
          · intro fresh
            refine yieldsSWeakenPre
              (P := ExpCtorPreGood env name ctorTvs expected tid actual fresh) ?_ ?_
            · refine yieldsSIgnoreBind
                (Pre := ExpCtorPreGood env name ctorTvs expected tid actual fresh)
                (by exact preMonoExpCtorPreGood) ?_ ?_
              · exact yieldsSGuard (Post := fun (_ : Unit) (_ : InferState) => True)
                  (decide (actual.length = expected.length)) l
                  (MlString.concat [ofString "Constructor ", idToString name,
                    ofString " given ", .implode (Flapjack.holNumToDecString actual.length),
                    ofString " arguments, but expected ",
                    .implode (Flapjack.holNumToDecString expected.length)])
                  (fun _ _ => trivial)
              · refine yieldsSIgnoreBind
                  (Pre := ExpCtorPreGood env name ctorTvs expected tid actual fresh)
                  (by exact preMonoExpCtorPreGood) ?_ ?_
                · refine yieldsSWeakenPre (yieldsSAddConstraintsModel
                    (tvs := tvs) l actual
                    (expected.map (inferTypeSubst (ctorTvs.zip fresh)))) ?_
                  intro s h
                  rcases h with ⟨⟨⟨_, _⟩, hactual⟩, _, hexp⟩
                  exact ⟨hactual, hexp⟩
                · apply yieldsSRet
                  intro s h
                  rcases h with ⟨⟨⟨_, _⟩, _⟩, hfresh, _⟩
                  simp only [CheckTPost]
                  rw [checkT_app]
                  exact (checkTListForall 0 (fun k => k < s.nextUvar)
                    fresh).mpr hfresh
            · intro s h
              rcases h with ⟨⟨⟨hval, hlook⟩, hactual⟩, hfresh,
                base, hfreshEq, hbaseEq⟩
              refine ⟨⟨⟨hval, hlook⟩, hactual⟩, hfresh, ?_⟩
              exact inferTypeSubstFreshCheck env.infC name ctorTvs expected
                tid fresh s hctor hlook ⟨base, hfreshEq, hbaseEq⟩
  | fn x e =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSFreshUvarCheckT
    · intro t1
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, t1) env.infV }
      have hWeak : YieldsS tvs (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsSWeakenPre (yieldsSInferExpModel tvs l env' hctor habbrev e)
          (fun s h => by
            simpa [env', IenvPre, CheckTPost] using
              ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x t1
                ⟨h.1, h.2⟩)
      refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
      · exact hWeak
      · intro t2
        apply yieldsSRet
        intro s hpre
        simp only [CheckTPost]
        rw [checkT_app]
        simp only [checkTList_cons, checkTList_nil, and_true]
        exact ⟨hpre.1.2, hpre.2⟩
  | app op es =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTsPre)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpListModel tvs l env hctor habbrev es
    · intro ts
      refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
      · refine yieldsSWeakenPre (yieldsSConstrainOpModel tvs l op ts) ?_
        intro s h
        exact h.2
      · intro t
        apply yieldsSRet
        intro s hpre
        exact hpre.2
  | log _ e1 e2 =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e1
    · intro t1
      refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
      · exact yieldsSWeakenPre
          (yieldsSInferExpModel tvs l env hctor habbrev e2)
          (fun s h => h.1)
      · intro t2
        refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
        · refine yieldsSWeakenPre
            (yieldsSAddConstraintModel (tvs := tvs) l t1 (.app [] 1)) ?_
          intro s h
          exact ⟨h.1.2, checkT_app_intro (ts := []) (tag := 1) checkTList_nil_intro⟩
        · refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
          · refine yieldsSWeakenPre
              (yieldsSAddConstraintModel (tvs := tvs) l t2 (.app [] 1)) ?_
            intro s h
            exact ⟨h.2, checkT_app_intro (ts := []) (tag := 1) checkTList_nil_intro⟩
          · apply yieldsSRet
            intro s _
            exact checkT_app_intro (ts := []) (tag := 1) checkTList_nil_intro
  | if_ e1 e2 e3 =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e1
    · intro t1
      refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
      · refine yieldsSWeakenPre
          (yieldsSAddConstraintModel (tvs := tvs) l t1 (.app [] 1)) ?_
        intro s h
        exact ⟨h.2, checkT_app_intro (ts := []) (tag := 1) checkTList_nil_intro⟩
      · refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
        · exact yieldsSWeakenPre
            (yieldsSInferExpModel tvs l env hctor habbrev e2)
            (fun s h => h.1)
        · intro t2
          refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
          · exact yieldsSWeakenPre
              (yieldsSInferExpModel tvs l env hctor habbrev e3)
              (fun s h => h.1.1)
          · intro t3
            refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
            · refine yieldsSWeakenPre
                (yieldsSAddConstraintModel (tvs := tvs) l t2 t3) ?_
              intro s h
              exact ⟨h.1.2, h.2⟩
            · apply yieldsSRet
              intro s hpre
              exact hpre.1.2
  | mat e pes =>
    simp only [inferExpModel]
    by_cases hpes : pes = []
    · simp only [hpes, ite_true]
      exact yieldsSFailwith l (ofString "No patterns in case")
    · simp only [hpes, ite_false]
      refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSInferExpModel tvs l env hctor habbrev e
      · intro t1
        refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
        · exact yieldsSFreshUvarCheckT
        · intro t2
          refine yieldsSSkip (by pre_mono_s) ?_ ?_
          · refine yieldsSWeakenPre
              (yieldsSInferPesModel tvs l env hctor habbrev pes t1 t2) ?_
            intro s h
            rcases h with ⟨⟨hval, ht1⟩, ht2⟩
            exact ⟨hval, ht1, ht2⟩
          · apply yieldsSRet
            intro s hpre
            exact hpre.2
  | let_ x e1 e2 =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e1
    · intro t1
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsOptBind x (0, t1) env.infV }
      have hWeak : YieldsS tvs (fun s => IenvPre env s ∧ CheckTPost t1 s)
          (inferExpModel l env' e2) CheckTPost :=
        yieldsSWeakenPre (yieldsSInferExpModel tvs l env' hctor habbrev e2)
          (fun s h => by
            simpa [env', IenvPre, CheckTPost] using
              ienvValOk_nsOptBind (fun k => k < s.nextUvar) env.infV x t1
                ⟨h.1, h.2⟩)
      refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
      · exact hWeak
      · intro t2
        apply yieldsSRet
        intro s hpre
        exact hpre.2
  | letrec funs e =>
    simp only [inferExpModel]
    refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
    · exact yieldsSCheckDups (Pre := IenvPre env) (Post := fun _ _ => True) l
        (fun n => MlString.concat [ofString "Duplicate function name ", n,
          ofString " in mutually recursive function definition"])
        (funs.map Prod.fst) (fun _ _ => trivial)
    · refine yieldsSBind (Post1 := CheckTsPre) (by pre_mono_s) ?_ ?_
      · exact yieldsSFreshUvarsCheckTs funs.length
      · intro uvars
        refine yieldsSBind
          (Post1 := fun env' s => IenvPre { env with infV := env' } s)
          (by pre_mono_s) ?_ ?_
        · apply yieldsSRet
          intro s hpre
          simpa [IenvPre] using
            ienvValOk_appendZipWith (fun k => k < s.nextUvar) funs uvars
              env.infV ⟨hpre.1, hpre.2⟩
        · intro env'
          refine yieldsSBind (Post1 := CheckTsPre) (by pre_mono_s) ?_ ?_
          · exact yieldsSWeakenPre
              (yieldsSInferFunsModel tvs l { env with infV := env' }
                hctor habbrev funs)
              (fun s h => h.2)
          · intro funsTs
            refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
            · refine yieldsSWeakenPre
                (yieldsSAddConstraintsModel (tvs := tvs) l uvars funsTs) ?_
              intro s h
              rcases h with ⟨⟨⟨_, huvars⟩, _⟩, hfuns⟩
              exact ⟨huvars, hfuns⟩
            · refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
              · exact yieldsSWeakenPre
                  (yieldsSInferExpModel tvs l { env with infV := env' }
                    hctor habbrev e)
                  (fun s h => h.1.2)
              · intro t
                apply yieldsSRet
                intro s hpre
                exact hpre.2
  | tannot e typ =>
    simp only [inferExpModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e
    · intro t'
      refine yieldsSBind
        (Post1 := fun (typ' : SemanticT) (_ : InferState) =>
          typ' = typeNameSubst env.infT typ ∧
            checkFreevarsAst [] typ = true ∧ checkTypeNames env.infT typ = true)
        (by pre_mono_s) ?_ ?_
      · exact yieldsSTypeNameCheckSubst l (fun tv => MlString.concat
          [ofString "Type variable ", tv,
            ofString " found in type annotation. ",
            ofString "Type variables are not supported in type annotations."])
          env.infT [] typ
      · intro typ'
        refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
        · refine yieldsSWeakenPre
            (yieldsSAddConstraintModel (tvs := tvs) l t'
              (inferTypeSubst [] typ')) ?_
          intro s h
          rcases h with ⟨⟨_, ht'⟩, htypEq, hfree, hnames⟩
          refine ⟨ht', ?_⟩
          rw [htypEq]
          have hfree' := Flapjack.TypeSysProps.checkFreevarsTypeNameSubst
            [] typ 0 env.infT ⟨habbrev, hnames, hfree⟩
          have hempty := inferTypeSubstEmptyCheck.1
            (typeNameSubst env.infT typ) hfree'
          exact checkTMore.1 (inferTypeSubst [] (typeNameSubst env.infT typ))
            0 hempty (fun k => k < s.nextUvar)
        · apply yieldsSRet
          intro s h
          rcases h with ⟨⟨_, ht'⟩, _⟩
          exact ht'
  | lannot e newLoc =>
    simp only [inferExpModel]
    exact yieldsSInferExpModel tvs { l with loc := some newLoc }
      env hctor habbrev e
termination_by sizeOf e

private theorem yieldsSInferExpListModel (tvs : Nat) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk env.infC)
    (habbrev : tenvAbbrevOk env.infT) (es : List AstHOL.Exp) :
    YieldsS tvs (IenvPre env) (inferExpListModel l env es) CheckTsPre := by
  cases es with
  | nil =>
    simp only [inferExpListModel]
    apply yieldsSRet
    intro s _ t ht
    simp at ht
  | cons e es =>
    simp only [inferExpListModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSInferExpModel tvs l env hctor habbrev e
    · intro t
      refine yieldsSBind (Post1 := CheckTsPre) (by pre_mono_s) ?_ ?_
      · exact yieldsSWeakenPre
          (yieldsSInferExpListModel tvs l env hctor habbrev es)
          (fun s h => h.1)
      · intro ts
        apply yieldsSRet
        intro s hpre x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hts
        · exact hpre.1.2
        · exact hpre.2 x hts
termination_by sizeOf es

private theorem yieldsSInferPesModel (tvs : Nat) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk env.infC)
    (habbrev : tenvAbbrevOk env.infT) (pes : List (Pat × AstHOL.Exp))
    (t1 t2 : InferT) :
    YieldsS tvs (fun s => IenvPre env s ∧ CheckTPost t1 s ∧ CheckTPost t2 s)
      (inferPesModel l env pes t1 t2) (fun (_ : Unit) (_ : InferState) => True) := by
  cases pes with
  | nil =>
    simp only [inferPesModel]
    apply yieldsSRet
    intro s _
    trivial
  | cons pe pes =>
    rcases pe with ⟨p, e⟩
    simp only [inferPesModel]
    refine yieldsSBind
      (Pre := fun s => IenvPre env s ∧ CheckTPost t1 s ∧ CheckTPost t2 s)
      (Post1 := PatPost) (by pre_mono_s) ?_ ?_
    · exact yieldsSWeakenPre
        (yieldsSInferPatternModel tvs l env hctor habbrev p)
        (fun _ _ => trivial)
    · intro r
      rcases r with ⟨t1', bindings⟩
      refine yieldsSIgnoreBind (by pre_mono_s) ?_ ?_
      · exact yieldsSCheckDups (Post := fun _ _ => True) l
          (fun n => MlString.concat [ofString "Duplicate variable ", n,
            ofString " in pattern"]) (bindings.map Prod.fst)
          (fun _ _ => trivial)
      · refine yieldsSSkip (by pre_mono_s) ?_ ?_
        · refine yieldsSWeakenPre
            (yieldsSAddConstraintModel (tvs := tvs) l t1 t1') ?_
          intro s h
          rcases h with ⟨hpre, hpat⟩
          exact ⟨hpre.2.1, hpat.2⟩
        · let env' : Flapjack.Compiler.Inference.Infer.Env :=
            { env with infV := nsAppend (alistToNs (bindings.map
                (fun entry => (entry.1, (0, entry.2))))) env.infV }
          have hWeak : YieldsS tvs
              (fun s => (fun s => IenvPre env s ∧ CheckTPost t1 s ∧
                  CheckTPost t2 s) s ∧ PatPost (t1', bindings) s)
              (inferExpModel l env' e) CheckTPost :=
            yieldsSWeakenPre (yieldsSInferExpModel tvs l env' hctor habbrev e)
              (fun s h => by
                simpa [env', IenvPre] using
                  ienvValOk_nsAppendBindings (fun k => k < s.nextUvar)
                    env.infV bindings ⟨h.1.1, h.2.1⟩)
          refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
          · exact hWeak
          · intro t2'
            refine yieldsSSkip (by pre_mono_s) ?_ ?_
            · refine yieldsSWeakenPre
                (yieldsSAddConstraintModel (tvs := tvs) l t2 t2') ?_
              intro s h
              rcases h with ⟨hpre1, ht2'⟩
              exact ⟨hpre1.1.2.2, ht2'⟩
            · refine yieldsSSkip (by pre_mono_s) ?_ ?_
              · exact yieldsSWeakenPre
                  (yieldsSInferPesModel tvs l env hctor habbrev pes t1 t2)
                  (fun s h => h.1.1)
              · apply yieldsSRet
                intro s _
                trivial
termination_by sizeOf pes

private theorem yieldsSInferFunsModel (tvs : Nat) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (hctor : tenvCtorOk env.infC)
    (habbrev : tenvAbbrevOk env.infT)
    (funs : List (VarN × VarN × AstHOL.Exp)) :
    YieldsS tvs (IenvPre env) (inferFunsModel l env funs) CheckTsPre := by
  cases funs with
  | nil =>
    simp only [inferFunsModel]
    apply yieldsSRet
    intro s _ t ht
    simp at ht
  | cons entry funs =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel]
    refine yieldsSBind (Pre := IenvPre env) (Post1 := CheckTPost)
      (by pre_mono_s) ?_ ?_
    · exact yieldsSFreshUvarCheckT
    · intro uvar
      let env' : Flapjack.Compiler.Inference.Infer.Env :=
        { env with infV := nsBind x (0, uvar) env.infV }
      have hWeak : YieldsS tvs (fun s => IenvPre env s ∧ CheckTPost uvar s)
          (inferExpModel l env' e) CheckTPost :=
        yieldsSWeakenPre (yieldsSInferExpModel tvs l env' hctor habbrev e)
          (fun s h => by
            simpa [env', IenvPre, CheckTPost] using
              ienvValOk_nsBind (fun k => k < s.nextUvar) env.infV x uvar
                ⟨h.1, h.2⟩)
      refine yieldsSBind (Post1 := CheckTPost) (by pre_mono_s) ?_ ?_
      · exact hWeak
      · intro t
        refine yieldsSBind (Post1 := CheckTsPre) (by pre_mono_s) ?_ ?_
        · exact yieldsSWeakenPre
            (yieldsSInferFunsModel tvs l env hctor habbrev funs)
            (fun s h => h.1.1)
        · intro ts
          apply yieldsSRet
          intro s hpre z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hts
          · rw [checkT_app]
            simp only [checkTList_cons, checkTList_nil, and_true]
            exact ⟨hpre.1.1.2, hpre.1.2⟩
          · exact hpre.2 z hts
termination_by sizeOf funs
end

/-- Original `infer_e_check_s`: successful expression inference preserves the
checked-type predicate of the substitution.
The underlying inference model definitions are equal to HOL's definitions for
well-formed substitutions only. Outside t_wfs HOL leaves t_unify/t_walkstar
unspecified and Lean makes a choice.
Length note: HOL is 389 lines from the Theorem line through QED (1944-2332);
the Lean total is 1544 lines in CheckS.lean shared across all three check_s
theorems and helpers, combined HOL 508 lines (3.0x). -/
@[hol "cakeml/compiler/inference/inferPropsScript.sml" "infer_e_check_s"
  (fmap_as_finite_support := [subst])]
theorem inferExpCheckS :
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (e : AstHOL.Exp) (st st' : InferState) (t : InferT) (tvs : Nat),
      inferExpModel l ienv e st = (.success t, st') ∧
        tWfs st.subst ∧ ienvOk (fun k => k < st.nextUvar) ienv ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (es : List AstHOL.Exp) (st st' : InferState) (ts : List InferT) (tvs : Nat),
      inferExpListModel l ienv es st = (.success ts, st') ∧
        tWfs st.subst ∧ ienvOk (fun k => k < st.nextUvar) ienv ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst) ∧
    (∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (pes : List (Pat × AstHOL.Exp)) (t1 t2 : InferT)
      (st st' : InferState) (tvs : Nat),
      inferPesModel l ienv pes t1 t2 st = (.success (), st') ∧
        tWfs st.subst ∧ ienvOk (fun k => k < st.nextUvar) ienv ∧
        checkT 0 (fun k => k < st.nextUvar) t1 ∧
        checkT 0 (fun k => k < st.nextUvar) t2 ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst) ∧
    ∀ (l : LocErrInfo) (ienv : Flapjack.Compiler.Inference.Infer.Env)
      (funs : List (VarN × VarN × AstHOL.Exp)) (st st' : InferState)
      (ts' : List InferT) (tvs : Nat),
      inferFunsModel l ienv funs st = (.success ts', st') ∧
        tWfs st.subst ∧ ienvOk (fun k => k < st.nextUvar) ienv ∧
        checkS tvs (fun k => k < st.nextUvar) st.subst →
      checkS tvs (fun k => k < st'.nextUvar) st'.subst := by
  constructor
  · intro l ienv e st st' t tvs h
    rcases h with ⟨hrun, hw, hienv, hcs⟩
    unfold ienvOk at hienv
    rcases hienv with ⟨hval, hctor, habbrev⟩
    have hy := yieldsSInferExpModel tvs l ienv hctor habbrev e
      st t st' hrun ⟨hw, hcs⟩ hval
    exact hy.2.1.2
  constructor
  · intro l ienv es st st' ts tvs h
    rcases h with ⟨hrun, hw, hienv, hcs⟩
    unfold ienvOk at hienv
    rcases hienv with ⟨hval, hctor, habbrev⟩
    have hy := yieldsSInferExpListModel tvs l ienv hctor habbrev es
      st ts st' hrun ⟨hw, hcs⟩ hval
    exact hy.2.1.2
  constructor
  · intro l ienv pes t1 t2 st st' tvs h
    rcases h with ⟨hrun, hw, hienv, ht1, ht2, hcs⟩
    unfold ienvOk at hienv
    rcases hienv with ⟨hval, hctor, habbrev⟩
    have hy := yieldsSInferPesModel tvs l ienv hctor habbrev pes t1 t2
      st () st' hrun ⟨hw, hcs⟩ ⟨hval, ht1, ht2⟩
    exact hy.2.1.2
  · intro l ienv funs st st' ts' tvs h
    rcases h with ⟨hrun, hw, hienv, hcs⟩
    unfold ienvOk at hienv
    rcases hienv with ⟨hval, hctor, habbrev⟩
    have hy := yieldsSInferFunsModel tvs l ienv hctor habbrev funs
      st ts' st' hrun ⟨hw, hcs⟩ hval
    exact hy.2.1.2

end Flapjack.Compiler.Inference.InferProps
