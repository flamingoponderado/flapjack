module

public import Flapjack.Compiler.Inference.Infer.Expression
public import Flapjack.Compiler.Inference.Infer.TypeNameCheckState
public import Flapjack.Compiler.Inference.Infer.TypeDefinitions
public import Flapjack.Compiler.Inference.Infer.EnvironmentInvariant
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.EnvMonotone
public import Flapjack.Compiler.Inference.InferProps.Success
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.InstanceIrrelevance
public import Flapjack.Translator.Monadic.MonadBase

@[expose] public section

/-! Shared state-relation walk over the source inference monad operations. -/
namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.NamespaceHOL
  Flapjack.Basis.Pure.MlString Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Primitive
  Flapjack.Compiler.Inference.Infer.Pattern
  Flapjack.Compiler.Inference.Infer.Expression
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.TypeDefinitions
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- A state predicate is monotone when the fresh-variable counter grows. -/
abbrev PreMono (P : InferState → Prop) : Prop :=
  ∀ s s', s.nextUvar ≤ s'.nextUvar → P s → P s'

abbrev CheckTPost (t : InferT) (s : InferState) : Prop :=
  Flapjack.Compiler.Inference.Infer.checkT 0 (fun k => k < s.nextUvar) t

abbrev CheckTsPre (ts : List InferT) (s : InferState) : Prop :=
  ∀ x ∈ ts, Flapjack.Compiler.Inference.Infer.checkT 0 (fun k => k < s.nextUvar) x

abbrev PatPost (r : InferT × PatternBindings) (s : InferState) : Prop :=
  (∀ entry ∈ r.2, Flapjack.Compiler.Inference.Infer.checkT 0
      (fun k => k < s.nextUvar) entry.2) ∧
    Flapjack.Compiler.Inference.Infer.checkT 0 (fun k => k < s.nextUvar) r.1

abbrev PatsPost (r : List InferT × PatternBindings) (s : InferState) : Prop :=
  (∀ entry ∈ r.2, Flapjack.Compiler.Inference.Infer.checkT 0
      (fun k => k < s.nextUvar) entry.2) ∧
    ∀ t ∈ r.1, Flapjack.Compiler.Inference.Infer.checkT 0
      (fun k => k < s.nextUvar) t

abbrev IenvPre (env : Flapjack.Compiler.Inference.Infer.Env) (s : InferState) : Prop :=
  Flapjack.Compiler.Inference.Infer.ienvValOk (fun k => k < s.nextUvar) env.infV

theorem checkTListForall (n : Nat) (uvars : Nat → Prop) (ts : List InferT) :
    Flapjack.Compiler.Inference.Infer.checkTList n uvars ts ↔
      ∀ t ∈ ts, Flapjack.Compiler.Inference.Infer.checkT n uvars t := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [ih]

theorem preMonoAnd {P Q : InferState → Prop} (hp : PreMono P) (hq : PreMono Q) :
    PreMono (fun s => P s ∧ Q s) := by
  intro s s' hle h
  exact ⟨hp s s' hle h.1, hq s s' hle h.2⟩

theorem preMonoTrue : PreMono (fun _ : InferState => True) := by
  intro s s' _ _
  trivial

theorem preMonoCheckT (t : InferT) : PreMono (CheckTPost t) := by
  intro s s' hle h
  exact checkTMore4.1 t s.nextUvar 0 h s'.nextUvar hle

theorem preMonoCheckTAt (tvs : Nat) (t : InferT) :
    PreMono (fun s => Flapjack.Compiler.Inference.Infer.checkT tvs
      (fun k => k < s.nextUvar) t) := by
  intro s s' hle h
  exact checkTMore4.1 t s.nextUvar tvs h s'.nextUvar hle

theorem preMonoCheckTs (ts : List InferT) : PreMono (CheckTsPre ts) := by
  intro s s' hle h t ht
  exact checkTMore4.1 t s.nextUvar 0 (h t ht) s'.nextUvar hle

theorem preMonoIenv (env : Flapjack.Compiler.Inference.Infer.Env) :
    PreMono (IenvPre env) := by
  intro s s' hle h
  exact ienvValOk_more env.infV s.nextUvar h s'.nextUvar hle

theorem preMonoPat (r : InferT × PatternBindings) : PreMono (PatPost r) := by
  intro s s' hle h
  rcases h with ⟨henv, ht⟩
  exact ⟨fun entry he => checkTMore4.1 entry.2 s.nextUvar 0 (henv entry he)
      s'.nextUvar hle,
    checkTMore4.1 r.1 s.nextUvar 0 ht s'.nextUvar hle⟩

theorem preMonoPats (r : List InferT × PatternBindings) : PreMono (PatsPost r) := by
  intro s s' hle h
  rcases h with ⟨henv, hts⟩
  exact ⟨fun entry he => checkTMore4.1 entry.2 s.nextUvar 0 (henv entry he)
      s'.nextUvar hle,
    fun t ht => checkTMore4.1 t s.nextUvar 0 (hts t ht) s'.nextUvar hle⟩

macro "pre_mono" : tactic =>
  `(tactic| (
    all_goals repeat (apply preMonoAnd)
    all_goals first
      | apply preMonoTrue
      | apply preMonoIenv
      | apply preMonoCheckTAt
      | apply preMonoCheckT
      | apply preMonoCheckTs
      | apply preMonoPat
      | apply preMonoPats
      | (intro s s' hle h
         first
         | exact h
         | exact h.1
         | exact h.2)))

/-- Sufficient closure facts for a relation on inference states. -/
structure InferStep (R : InferState → InferState → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ a b c, R a b → R b c → R a c
  fresh : ∀ s, R s { s with nextUvar := s.nextUvar + 1 }
  unify : ∀ s t1 t2 m, tUnifyModel s.subst t1 t2 = some m →
    R s { s with subst := m }

/-- A monadic operation keeps `R` on every successful run. -/
def Keeps (R : InferState → InferState → Prop) {α ε : Type}
    (op : M InferState α ε) : Prop :=
  ∀ s x s', op s = (.success x, s') → R s s'

theorem keepsRet (step : InferStep R) {α ε : Type} (x : α) :
    Keeps R (ret x : M InferState α ε) := by
  intro s x' s' h
  simp only [ret] at h
  cases h
  exact step.refl s

theorem keepsFailwith (_step : InferStep R) {α error : Type} (l : LocErrInfo)
    (msg : error) :
    Keeps R (failwith (state := InferState) (value := α) l msg) := by
  intro s x s' h
  simp [failwith] at h

theorem keepsGuard (step : InferStep R) {error : Type} (p : Bool) (l : LocErrInfo)
    (msg : error) :
    Keeps R (Flapjack.Compiler.Inference.Infer.Operations.guard
      (state := InferState) (error := error) p l msg) := by
  intro s x s' h
  cases p with
  | true =>
    simp only [Flapjack.Compiler.Inference.Infer.Operations.guard] at h
    cases h
    exact step.refl s
  | false =>
    simp [Flapjack.Compiler.Inference.Infer.Operations.guard, failwith] at h

theorem keepsBind (step : InferStep R) {α β ε : Type}
    (op : M InferState α ε) (next : α → M InferState β ε)
    (h : Keeps R op) (hn : ∀ a, Keeps R (next a)) :
    Keeps R (bind op next) := by
  intro s x s' hb
  cases eq : op s with
  | mk result st =>
    cases result with
    | success a =>
      have hst : R s st := h s a st eq
      have hnext : next a st = (.success x, s') := by
        simpa [Flapjack.Translator.Monadic.MonadBase.bind, eq] using hb
      exact step.trans s st s' hst (hn a st x s' hnext)
    | failure err =>
      simp only [Flapjack.Translator.Monadic.MonadBase.bind, eq] at hb
      simp at hb

theorem keepsIgnoreBind (step : InferStep R) {α β ε : Type}
    (op : M InferState α ε) (next : M InferState β ε)
    (h : Keeps R op) (hn : Keeps R next) :
    Keeps R (ignoreBind op next) := by
  intro s x s' hb
  cases eq : op s with
  | mk result st =>
    cases result with
    | success a =>
      have hst : R s st := h s a st eq
      have hnext : next st = (.success x, s') := by
        simpa [Flapjack.Translator.Monadic.MonadBase.ignoreBind, eq] using hb
      exact step.trans s st s' hst (hn st x s' hnext)
    | failure err =>
      simp only [Flapjack.Translator.Monadic.MonadBase.ignoreBind, eq] at hb
      simp at hb

/-- A state-relation outcome for a monadic operation: on every successful run
from a state satisfying `Pre`, the fresh-variable counter does not decrease and
`Post` holds. -/
def Yields (Pre : InferState → Prop) {α ε : Type} (op : M InferState α ε)
    (Post : α → InferState → Prop) : Prop :=
  ∀ s x s', op s = (.success x, s') → Pre s →
    s.nextUvar ≤ s'.nextUvar ∧ Post x s'

theorem yieldsRet {Pre : InferState → Prop} {α ε : Type}
    {Post : α → InferState → Prop} (x : α)
    (hpost : ∀ s, Pre s → Post x s) :
    Yields Pre (ret (state := InferState) (exception := ε) x) Post := by
  intro s x' s' h hPre
  have h' := (retSuccess (state := InferState) (exception := ε) x s x' s').1 h
  rcases h' with ⟨rfl, rfl⟩
  exact ⟨le_refl _, hpost s hPre⟩

theorem yieldsFailwith {Pre : InferState → Prop} {α error : Type}
    {Post : α → InferState → Prop} (l : LocErrInfo) (msg : error) :
    Yields Pre (failwith (state := InferState) (value := α) l msg) Post := by
  intro s x s' h _
  simp [failwith] at h

theorem yieldsGuard {Pre : InferState → Prop} {error : Type}
    {Post : Unit → InferState → Prop} (p : Bool) (l : LocErrInfo) (msg : error)
    (hpost : ∀ s, Pre s → Post () s) :
    Yields Pre (guard (state := InferState) p l msg) Post := by
  intro s x s' h hPre
  have h' := (guardSuccess p l msg s x s').1 h
  rcases h' with ⟨_, hx, rfl⟩
  cases hx
  exact ⟨le_refl _, hpost s hPre⟩

theorem yieldsLookupStEx {Pre : InferState → Prop} {α : Type}
    {Post : α → InferState → Prop} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString α)
    (hpost : ∀ s v, Pre s → nsLookup env id = some v → Post v s) :
    Yields Pre (lookupStEx (state := InferState) l kind id env) Post := by
  intro s v s' h hPre
  have h' := (lookupStExSuccess l kind id env s v s').1 h
  rcases h' with ⟨hlook, rfl⟩
  exact ⟨le_refl _, hpost s v hPre hlook⟩

theorem yieldsFreshUvar {Pre : InferState → Prop} {ε : Type}
    {Post : InferT → InferState → Prop}
    (hpost : ∀ s, Pre s →
      Post (.uvar s.nextUvar) { s with nextUvar := s.nextUvar + 1 }) :
    Yields Pre (freshUvar (ε := ε)) Post := by
  intro s t s' h hPre
  have h' := (freshUvarSuccess (ε := ε) s t s').1 h
  rcases h' with ⟨rfl, rfl⟩
  exact ⟨Nat.le_succ _, hpost s hPre⟩

theorem yieldsFreshUvars {Pre : InferState → Prop} {ε : Type} (n : Nat)
    {Post : List InferT → InferState → Prop}
    (hpost : ∀ s, Pre s →
      Post ((List.range n).map (fun k => InferT.uvar (s.nextUvar + k)))
        { s with nextUvar := s.nextUvar + n }) :
    Yields Pre (freshUvars (ε := ε) n) Post := by
  intro s ts s' h hPre
  have h' := (nFreshUvarSuccess (ε := ε) n s ts s').1 h
  rcases h' with ⟨rfl, rfl⟩
  exact ⟨Nat.le_add_right _ _, hpost s hPre⟩

theorem yieldsAddConstraintModel {Pre : InferState → Prop}
    {Post : Unit → InferState → Prop} (l : LocErrInfo) (a b : InferT)
    (hpost : ∀ s s', Pre s → s'.nextUvar = s.nextUvar → Post () s') :
    Yields Pre (addConstraintModel l a b) Post := by
  intro s x s' h hPre
  have h' := (addConstraintSuccess l a b s s' x).1 h
  rcases h' with ⟨rfl, subst, _, hst⟩
  rw [hst]
  exact ⟨le_refl _, hpost s { s with subst := subst } hPre rfl⟩

theorem yieldsAddConstraintsModel {Pre : InferState → Prop}
    {Post : Unit → InferState → Prop} (l : LocErrInfo) (ts1 ts2 : List InferT)
    (hpost : ∀ s s', Pre s → s'.nextUvar = s.nextUvar → Post () s') :
    Yields Pre (addConstraintsModel l ts1 ts2) Post := by
  intro s x s' h hPre
  have h' := (addConstraintsSuccess l ts1 ts2 s s' x).1 h
  rcases h' with ⟨_, _, hnu, _, _⟩
  exact ⟨le_of_eq hnu, hpost s s' hPre hnu.symm⟩

theorem yieldsBind {Pre : InferState → Prop} {α β ε : Type}
    {op : M InferState α ε} {next : α → M InferState β ε}
    {Post1 : α → InferState → Prop} {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre := by pre_mono)
    (hop : Yields Pre op Post1)
    (hnext : ∀ a, Yields (fun s => Pre s ∧ Post1 a s) (next a) Post2) :
    Yields Pre (bind op next) Post2 := by
  intro s x s' hb hPre
  rw [bindSuccess] at hb
  rcases hb with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext a s1 x s' hnextRun ⟨hPre1, h1.2⟩
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

theorem yieldsIgnoreBind {Pre : InferState → Prop} {α β ε : Type}
    {op : M InferState α ε} {next : M InferState β ε}
    {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre := by pre_mono)
    (hop : Yields Pre op (fun _ _ => True)) (hnext : Yields Pre next Post2) :
    Yields Pre (ignoreBind op next) Post2 := by
  intro s x s' hb hPre
  rw [ignoreBindSuccess] at hb
  rcases hb with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext s1 x s' hnextRun hPre1
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

theorem yieldsSkip {Pre : InferState → Prop} {α β ε : Type}
    {op : M InferState α ε} {next : M InferState β ε}
    {Post2 : β → InferState → Prop}
    (hpre : PreMono Pre := by pre_mono)
    (hop : Yields Pre op (fun _ _ => True))
    (hnext : Yields Pre next Post2) :
    Yields Pre (bind op (fun (_ : α) => next)) Post2 := by
  intro s x s' hb hPre
  rw [bindSuccess] at hb
  rcases hb with ⟨a, s1, hopRun, hnextRun⟩
  have h1 := hop s a s1 hopRun hPre
  have hPre1 : Pre s1 := hpre s s1 h1.1 hPre
  have h2 := hnext s1 x s' hnextRun hPre1
  exact ⟨le_trans h1.1 h2.1, h2.2⟩

theorem yieldsStrengthenPre {P Q : InferState → Prop} {α ε : Type}
    {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : Yields P op Post) : Yields (fun s => P s ∧ Q s) op Post := by
  intro s x s' hr hpre
  exact h s x s' hr hpre.1

theorem yieldsWeakenPre {P Q : InferState → Prop} {α ε : Type}
    {op : M InferState α ε} {Post : α → InferState → Prop}
    (h : Yields P op Post) (himp : ∀ s, Q s → P s) : Yields Q op Post := by
  intro s x s' hr hq
  exact h s x s' hr (himp s hq)

theorem yieldsAddConstraintUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (a b : InferT) :
    Yields Pre (addConstraintModel l a b) (fun (_ : Unit) (_ : InferState) => True) :=
  yieldsAddConstraintModel l a b (Post := fun _ _ => True)
    (hpost := fun _ _ _ _ => trivial)

theorem yieldsAddConstraintsUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (ts1 ts2 : List InferT) :
    Yields Pre (addConstraintsModel l ts1 ts2) (fun (_ : Unit) (_ : InferState) => True) :=
  yieldsAddConstraintsModel l ts1 ts2 (Post := fun _ _ => True)
    (hpost := fun _ _ _ _ => trivial)

theorem yieldsGuardUnit {Pre : InferState → Prop} {error : Type}
    (p : Bool) (l : LocErrInfo) (msg : error) :
    Yields Pre (guard (state := InferState) p l msg)
      (fun (_ : Unit) (_ : InferState) => True) := by
  apply yieldsGuard
  intro s _
  trivial

theorem yieldsFreshUvarCheckT {Pre : InferState → Prop} :
    Yields Pre (freshUvar (ε := Option Locs × MlString)) CheckTPost := by
  apply yieldsFreshUvar
  intro s _
  simp

theorem yieldsFreshUvarsCheckTs {Pre : InferState → Prop} (n : Nat) :
    Yields Pre (freshUvars (ε := Option Locs × MlString) n) CheckTsPre := by
  apply yieldsFreshUvars
  intro s _ t ht
  rw [List.mem_map] at ht
  rcases ht with ⟨k, hk, rfl⟩
  have hk' : k < n := List.mem_range.mp hk
  show Flapjack.Compiler.Inference.Infer.checkT 0
    (fun j => j < s.nextUvar + n) (.uvar (s.nextUvar + k))
  simp only [Flapjack.Compiler.Inference.Infer.checkT_uvar]
  omega

theorem yieldsRetAppNil {Pre : InferState → Prop} {ε : Type} (tag : Nat) :
    Yields Pre (ret (state := InferState) (exception := ε) (.app [] tag)) CheckTPost := by
  apply yieldsRet
  intro s _
  simp

noncomputable section
open Flapjack.Compiler.Inference.Infer

theorem ienvValOk_nsBind {M N : Type} (uvs : Nat → Prop)
    (env : Namespace M N (Nat × InferT)) (x : N) (t : InferT)
    (h : ienvValOk uvs env ∧ checkT 0 uvs t) :
    ienvValOk uvs (nsBind x (0, t) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsBind
  exact ⟨by simpa using h.2, h.1⟩

theorem ienvValOk_nsOptBind {M N : Type} (uvs : Nat → Prop)
    (env : Namespace M N (Nat × InferT)) (x : Option N) (t : InferT)
    (h : ienvValOk uvs env ∧ checkT 0 uvs t) :
    ienvValOk uvs (nsOptBind x (0, t) env) := by
  unfold ienvValOk at h ⊢
  refine @nsAll_nsOptBind M N (Nat × InferT)
    (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack M)
    (Flapjack.Compiler.Inference.Infer.instDecidableEq_flapjack N)
    (fun _ entry => checkT entry.1 uvs entry.2) x (0, t) env ?_
  refine ⟨?_, h.1⟩
  cases x with
  | none => exact Or.inl rfl
  | some n => exact Or.inr ⟨n, rfl, by simpa using h.2⟩

theorem ienvValOk_nsAppendBindings {M N : Type}
    (uvs : Nat → Prop) (env : Namespace M N (Nat × InferT))
    (bindings : List (N × InferT))
    (h : ienvValOk uvs env ∧ ∀ entry ∈ bindings, checkT 0 uvs entry.2) :
    ienvValOk uvs
      (nsAppend (alistToNs (bindings.map
        (fun entry => (entry.1, (0, entry.2))))) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsAppend
  constructor
  · apply nsAllAlistToNs
    intro entry hentry
    simp only [List.mem_map] at hentry
    rcases hentry with ⟨orig, horig, rfl⟩
    simpa using h.2 orig horig
  · exact h.1

theorem memZipWithPair {α β γ : Type} (f : α → β → γ) (xs : List α) :
    ∀ (ys : List β) (z : γ), z ∈ List.zipWith f xs ys →
      ∃ x ∈ xs, ∃ y ∈ ys, z = f x y := by
  induction xs with
  | nil =>
    intro ys z hz
    simp at hz
  | cons x xs ih =>
    intro ys z hz
    cases ys with
    | nil => simp at hz
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, by simp, y, by simp, rfl⟩
      · rcases ih ys z hz with ⟨x', hx', y', hy', rfl⟩
        exact ⟨x', by simp [hx'], y', by simp [hy'], rfl⟩

theorem ienvValOk_appendZipWith
    (uvs : Nat → Prop) (funs : List (VarN × VarN × AstHOL.Exp))
    (uvars : List InferT) (env : Namespace MlString MlString (Nat × InferT))
    (h : ienvValOk uvs env ∧ ∀ y ∈ uvars, checkT 0 uvs y) :
    ienvValOk uvs
      (nsAppend (alistToNs (List.zipWith
        (fun entry uvar => (entry.1, (0, uvar))) funs uvars)) env) := by
  unfold ienvValOk at h ⊢
  apply nsAll_nsAppend
  constructor
  · apply nsAllAlistToNs
    intro entry hentry
    obtain ⟨x, _, y, hy, hz⟩ := memZipWithPair
      (fun entry uvar => (entry.1, (0, uvar))) funs uvars entry hentry
    rw [hz]
    simpa using h.2 y hy
  · exact h.1

end

theorem keepsLookupStEx (step : InferStep R) {α : Type} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString α) :
    Keeps R (lookupStEx (state := InferState) l kind id env) := by
  intro s v s' h
  have h' := (lookupStExSuccess l kind id env s v s').1 h
  rcases h' with ⟨_, rfl⟩
  exact step.refl s

private theorem checkDupsSndExec {α error : Type} [DecidableEq α]
    (l : LocErrInfo) (f : α → error) (xs : List α) :
    ∀ s : InferState, (checkDupsExec (state := InferState) (error := error) l f xs s).2 = s := by
  induction xs with
  | nil =>
    intro s
    simp [checkDupsExec, ret]
  | cons x xs ih =>
    intro s
    by_cases h : x ∈ xs
    · simp [checkDupsExec, h, failwith]
    · simp [checkDupsExec, h]
      exact ih s

theorem keepsCheckDups (step : InferStep R) {α error : Type} (l : LocErrInfo)
    (f : α → error) (xs : List α) :
    Keeps R (checkDups (state := InferState) (error := error) l f xs) := by
  intro s x s' h
  let : DecidableEq α := Classical.typeDecidableEq α
  have hc : checkDups (state := InferState) (error := error) l f xs =
      checkDupsExec (state := InferState) (error := error) l f xs :=
    checkDups_eq (state := InferState) (error := error) l f xs
  rw [hc] at h
  have heq := checkDupsSndExec l f xs s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact step.refl s

theorem keepsTypeNameCheckSubst (step : InferStep R)
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (t : AstT) :
    Keeps R (typeNameCheckSubst (state := InferState) l f env fvs t) := by
  intro s v s' h
  have heq := typeNameCheckPreservesState (σ := InferState) l f env fvs t s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact step.refl s

theorem yieldsTypeNameCheckSubst {Pre : InferState → Prop}
    {Post : SemanticT → InferState → Prop} (l : LocErrInfo)
    (f : MlString → MlString) (env : TenvAbbrev) (fvs : List MlString) (t : AstT)
    (hpost : ∀ s v, Pre s → Post v s) :
    Yields Pre (typeNameCheckSubst (state := InferState) l f env fvs t) Post := by
  intro s v s' h hPre
  have heq := typeNameCheckPreservesState (σ := InferState) l f env fvs t s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact ⟨le_refl _, hpost s v hPre⟩

theorem keepsFreshUvar (step : InferStep R) {ε : Type} :
    Keeps R (freshUvar (ε := ε) : M InferState InferT ε) := by
  intro s x s' h
  simp only [freshUvar] at h
  cases h
  exact step.fresh s

private theorem freshManyRel (step : InferStep R) :
    ∀ (n : Nat) (s : InferState),
      R s { s with nextUvar := s.nextUvar + n } := by
  intro n
  induction n with
  | zero =>
    intro s
    have hs : ({ s with nextUvar := s.nextUvar + 0 } : InferState) = s := by
      simp
    rw [hs]
    exact step.refl s
  | succ n ih =>
    intro s
    have hstep := step.fresh s
    have hrec := ih { s with nextUvar := s.nextUvar + 1 }
    have hfinal : ({ { s with nextUvar := s.nextUvar + 1 } with
        nextUvar := ({ s with nextUvar := s.nextUvar + 1 } : InferState).nextUvar + n }) =
        { s with nextUvar := s.nextUvar + (n + 1) } := by
      simp [Nat.add_comm, Nat.add_left_comm]
    rw [hfinal] at hrec
    exact step.trans s { s with nextUvar := s.nextUvar + 1 }
      { s with nextUvar := s.nextUvar + (n + 1) } hstep hrec

theorem keepsFreshUvars (step : InferStep R) {ε : Type} (n : Nat) :
    Keeps R (freshUvars (ε := ε) n) := by
  intro s ts s' h
  have h' := (nFreshUvarSuccess (ε := ε) n s ts s').1 h
  rcases h' with ⟨_, rfl⟩
  exact freshManyRel step n s

theorem keepsAddConstraintModel (step : InferStep R) (l : LocErrInfo) (a b : InferT) :
    Keeps R (addConstraintModel l a b) := by
  intro s x s' h
  have h' := (addConstraintSuccess l a b s s' x).1 h
  rcases h' with ⟨_, subst, huni, hst⟩
  rw [hst]
  exact step.unify s a b subst huni

theorem keepsAddConstraintsModel (step : InferStep R) (l : LocErrInfo) :
    ∀ ts1 ts2, Keeps R (addConstraintsModel l ts1 ts2) := by
  intro ts1
  induction ts1 with
  | nil =>
    intro ts2
    cases ts2 with
    | nil =>
      simp only [addConstraintsModel]
      exact keepsRet step _
    | cons b bs =>
      simp only [addConstraintsModel]
      exact keepsFailwith step _ _
  | cons a as ih =>
    intro ts2
    cases ts2 with
    | nil =>
      simp only [addConstraintsModel]
      exact keepsFailwith step _ _
    | cons b bs =>
      simp only [addConstraintsModel]
      exact keepsBind step _ _ (keepsAddConstraintModel step l a b)
        (fun _ => keepsBind step _ _ (ih bs) (fun _ => keepsRet step _))

theorem keepsApplySubstList (step : InferStep R) {ε : Type} (ts : List InferT) :
    Keeps R (Flapjack.Compiler.Inference.Infer.Operations.applySubstList (error := ε) ts) := by
  unfold Flapjack.Compiler.Inference.Infer.Operations.applySubstList
  apply keepsBind step
  · intro s x s' h
    unfold Flapjack.Compiler.Inference.Infer.Operations.read at h
    cases h
    exact step.refl s
  · intro st
    exact keepsRet step _

theorem keepsTypeNameCheckSubstList (step : InferStep R)
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (ts : List AstT) :
    Keeps R (typeNameCheckSubstList (state := InferState) l f env fvs ts) := by
  intro s v s' h
  have heq := typeNameChecksPreserveState (σ := InferState) l f env fvs ts s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact step.refl s

theorem yieldsTypeNameCheckSubstList {Pre : InferState → Prop}
    {Post : List SemanticT → InferState → Prop} (l : LocErrInfo)
    (f : MlString → MlString) (env : TenvAbbrev) (fvs : List MlString)
    (ts : List AstT) (hpost : ∀ s v, Pre s → Post v s) :
    Yields Pre (typeNameCheckSubstList (state := InferState) l f env fvs ts) Post := by
  intro s v s' h hPre
  have heq := typeNameChecksPreserveState (σ := InferState) l f env fvs ts s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact ⟨le_refl _, hpost s v hPre⟩

theorem yieldsCheckDups {Pre : InferState → Prop} {α error : Type}
    {Post : Unit → InferState → Prop} (l : LocErrInfo) (f : α → error)
    (xs : List α) (hpost : ∀ s, Pre s → Post () s) :
    Yields Pre (checkDups (state := InferState) (error := error) l f xs) Post := by
  intro s x s' h hPre
  let : DecidableEq α := Classical.typeDecidableEq α
  have hc : checkDups (state := InferState) (error := error) l f xs =
      checkDupsExec (state := InferState) (error := error) l f xs :=
    checkDups_eq (state := InferState) (error := error) l f xs
  rw [hc] at h
  have heq := checkDupsSndExec l f xs s
  rw [h] at heq
  simp only at heq
  rw [heq]
  cases x
  exact ⟨le_refl _, hpost s hPre⟩

theorem keepsCheckDupsExec (step : InferStep R) {α error : Type} [DecidableEq α]
    (l : LocErrInfo) (f : α → error) (xs : List α) :
    Keeps R (checkDupsExec (state := InferState) (error := error) l f xs) := by
  intro s x s' h
  have heq := checkDupsSndExec l f xs s
  rw [h] at heq
  simp only at heq
  rw [heq]
  exact step.refl s

private theorem keepsCheckCtorTypes (step : InferStep R) (l : LocErrInfo)
    (env : TenvAbbrev) (tvs : List MlString) :
    ∀ ctors, Keeps R (checkCtorTypes (state := InferState) l env tvs ctors) := by
  intro ctors
  induction ctors with
  | nil =>
    simp only [checkCtorTypes]
    exact keepsRet step _
  | cons entry ctors ih =>
    rcases entry with ⟨name, ts⟩
    simp only [checkCtorTypes]
    exact keepsIgnoreBind step _ _
      (keepsTypeNameCheckSubstList step _ _ _ _ _) ih

private theorem keepsCheckCtors (step : InferStep R) (l : LocErrInfo)
    (env : TenvAbbrev) :
    ∀ defs, Keeps R (checkCtors (state := InferState) l env defs) := by
  intro defs
  induction defs with
  | nil =>
    simp only [checkCtors]
    exact keepsRet step _
  | cons entry defs ih =>
    rcases entry with ⟨tvs, name, ctors⟩
    simp only [checkCtors]
    apply keepsIgnoreBind step
    · exact keepsCheckDupsExec step _ _ _
    · apply keepsIgnoreBind step
      · exact keepsCheckDupsExec step _ _ _
      · apply keepsIgnoreBind step
        · exact keepsCheckCtorTypes step l env tvs ctors
        · exact ih

theorem keepsCheckTypeDefinition (step : InferStep R) (l : LocErrInfo)
    (env : TenvAbbrev) (defs : TypeDef) :
    Keeps R (checkTypeDefinition (state := InferState) l env defs) := by
  simp only [checkTypeDefinition]
  apply keepsIgnoreBind step
  · exact keepsCheckDupsExec step _ _ _
  · exact keepsCheckCtors step l env defs

mutual
/-- The shared relation walk for pattern inference. -/
theorem keepsInferPatternModel (step : InferStep R) (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env)
    (p : Pat) : Keeps R (inferPatternModel l cenv p) := by
  cases p with
  | pvar name =>
    simp only [inferPatternModel]
    exact keepsBind step _ _ (keepsFreshUvar step) (fun _ => keepsRet step _)
  | pany =>
    simp only [inferPatternModel]
    exact keepsBind step _ _ (keepsFreshUvar step) (fun _ => keepsRet step _)
  | plit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferPatternModel]
      exact keepsRet step _
    | char _ =>
      simp only [inferPatternModel]
      exact keepsRet step _
    | strLit _ =>
      simp only [inferPatternModel]
      exact keepsRet step _
    | word8 _ =>
      simp only [inferPatternModel]
      exact keepsRet step _
    | word64 _ =>
      simp only [inferPatternModel]
      exact keepsRet step _
    | float64 _ =>
      simp only [inferPatternModel]
      exact keepsFailwith step _ _
  | pcon cn ps =>
    cases cn with
    | none =>
      simp only [inferPatternModel]
      exact keepsBind step _ _
        (keepsInferPatternsModel step l cenv ps)
        (fun _ => keepsRet step _)
    | some name =>
      simp only [inferPatternModel]
      apply keepsBind step
      · exact keepsLookupStEx step _ _ _ _
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        apply keepsBind step
        · exact keepsInferPatternsModel step l cenv ps
        · intro p2
          rcases p2 with ⟨actual, bindings⟩
          apply keepsBind step
          · exact keepsFreshUvars step _
          · intro fresh
            apply keepsIgnoreBind step
            · exact keepsGuard step _ _ _
            · apply keepsIgnoreBind step
              · exact keepsAddConstraintsModel step _ _ _
              · exact keepsRet step _
  | pref p =>
    simp only [inferPatternModel]
    exact keepsBind step _ _
      (keepsInferPatternModel step l cenv p)
      (fun _ => keepsRet step _)
  | pas p name =>
    simp only [inferPatternModel]
    exact keepsBind step _ _
      (keepsInferPatternModel step l cenv p)
      (fun _ => keepsRet step _)
  | ptannot p typ =>
    simp only [inferPatternModel]
    apply keepsBind step
    · exact keepsInferPatternModel step l cenv p
    · intro p1
      rcases p1 with ⟨t, bindings⟩
      apply keepsBind step
      · exact keepsTypeNameCheckSubst step _ _ _ _ _
      · intro typ'
        apply keepsIgnoreBind step
        · exact keepsAddConstraintModel step _ _ _
        · exact keepsRet step _
termination_by sizeOf p

/-- The list part of the shared pattern-inference walk. -/
theorem keepsInferPatternsModel (step : InferStep R) (l : LocErrInfo)
    (cenv : Flapjack.Compiler.Inference.Infer.Env)
    (ps : List Pat) : Keeps R (inferPatternsModel l cenv ps) := by
  cases ps with
  | nil =>
    simp only [inferPatternsModel]
    exact keepsRet step _
  | cons p ps =>
    simp only [inferPatternsModel]
    apply keepsBind step
    · exact keepsInferPatternModel step l cenv p
    · intro p1
      rcases p1 with ⟨t, bindings⟩
      apply keepsBind step
      · exact keepsInferPatternsModel step l cenv ps
      · intro p2
        exact keepsRet step _
termination_by sizeOf ps
end

private theorem keepsIgnoreBindConstraintRet (step : InferStep R) (l : LocErrInfo)
    (a b v : InferT) :
    Keeps R (ignoreBind (addConstraintModel l a b) (ret v)) :=
  keepsIgnoreBind step _ _ (keepsAddConstraintModel step l a b) (keepsRet step _)

private theorem keepsTwoConstraintsRet (step : InferStep R) (l : LocErrInfo)
    (a b c d v : InferT) :
    Keeps R (ignoreBind (addConstraintModel l a b)
      (ignoreBind (addConstraintModel l c d) (ret v))) :=
  keepsIgnoreBind step _ _ (keepsAddConstraintModel step l a b)
    (keepsIgnoreBind step _ _ (keepsAddConstraintModel step l c d) (keepsRet step _))

private theorem keepsFreshConstraintRet (step : InferStep R) (l : LocErrInfo)
    (a : InferT) (b v : InferT → InferT) :
    Keeps R (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
      ignoreBind (addConstraintModel l a (b r)) (ret (v r)))) :=
  keepsBind step _ _ (keepsFreshUvar step)
    (fun r => keepsIgnoreBind step _ _
      (keepsAddConstraintModel step l a (b r)) (keepsRet step _))

private theorem keepsFreshTwoConstraintsRet (step : InferStep R) (l : LocErrInfo)
    (a b : InferT) (c d v : InferT → InferT) :
    Keeps R (bind (freshUvar (ε := Option Locs × MlString)) (fun r =>
      ignoreBind (addConstraintModel l a (c r))
        (ignoreBind (addConstraintModel l b (d r)) (ret (v r))))) :=
  keepsBind step _ _ (keepsFreshUvar step)
    (fun r => keepsIgnoreBind step _ _
      (keepsAddConstraintModel step l a (c r))
      (keepsIgnoreBind step _ _
        (keepsAddConstraintModel step l b (d r)) (keepsRet step _)))

/-- The shared relation walk for primitive constraint inference. -/
theorem keepsConstrainOpModel (step : InferStep R) (l : LocErrInfo) (op : Op)
    (ts : List InferT) :
    Keeps R (constrainOpModel l op ts) := by
  intro s x s' h
  unfold constrainOpModel at h
  dsimp only at h
  split at h
  · split at h
    · simp [failwith] at h
    · exact (keepsIgnoreBind step _ _
        (keepsAddConstraintsModel step l ts
          (Flapjack.Compiler.Inference.Infer.Core.opSimpleConstraints op).2.1)
        (keepsRet step _)) s x s' h
  · split at h
    all_goals
      first
      | simp [failwith] at h
      | exact (keepsRet step _) s x s' h
      | exact (keepsIgnoreBindConstraintRet step l _ _ _) s x s' h
      | exact (keepsTwoConstraintsRet step l _ _ _ _ _) s x s' h
      | exact (keepsFreshConstraintRet step l _ _ _) s x s' h
      | exact (keepsFreshTwoConstraintsRet step l _ _ _ _ _) s x s' h

private def NextUvarLe (s s' : InferState) : Prop := s.nextUvar ≤ s'.nextUvar

private theorem nextUvarLeStep : InferStep NextUvarLe where
  refl := by
    intro s
    exact le_refl _
  trans := by
    intro a b c h1 h2
    exact le_trans h1 h2
  fresh := by
    intro s
    exact Nat.le_succ _
  unify := by
    intro s t1 t2 m _
    exact le_refl _

theorem constrainOpNextUvarMono (l : LocErrInfo) (op : Op) (ts : List InferT)
    (st : InferState) (t : InferT) (st' : InferState)
    (h : constrainOpModel l op ts st = (.success t, st')) :
    st.nextUvar ≤ st'.nextUvar :=
  keepsConstrainOpModel nextUvarLeStep l op ts st t st' h

mutual
/-- The shared relation walk for expression inference. -/
theorem keepsInferExpModel (step : InferStep R) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env) (e : Flapjack.AstHOL.Exp) :
    Keeps R (inferExpModel l env e) := by
  cases e with
  | raise e =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e
    · intro t2
      apply keepsBind step
      · exact keepsAddConstraintModel step l t2 (.app [] 3)
      · intro u
        cases u
        apply keepsBind step
        · exact keepsFreshUvar step
        · intro t1
          exact keepsRet step _
  | handle e pes =>
    by_cases hpes : pes = []
    · simp only [inferExpModel, hpes, ite_true]
      exact keepsFailwith step _ _
    · simp only [inferExpModel, hpes, ite_false]
      apply keepsBind step
      · exact keepsInferExpModel step l env e
      · intro t1
        apply keepsBind step
        · exact keepsInferPesModel step l env pes (.app [] 3) t1
        · intro u
          cases u
          exact keepsRet step _
  | lit lit =>
    cases lit with
    | intLit _ =>
      simp only [inferExpModel]
      exact keepsRet step _
    | char _ =>
      simp only [inferExpModel]
      exact keepsRet step _
    | strLit _ =>
      simp only [inferExpModel]
      exact keepsRet step _
    | word8 _ =>
      simp only [inferExpModel]
      exact keepsRet step _
    | word64 _ =>
      simp only [inferExpModel]
      exact keepsRet step _
    | float64 _ =>
      simp only [inferExpModel]
      exact keepsRet step _
  | var id =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsLookupStEx step _ _ _ _
    · intro p1
      rcases p1 with ⟨tvs, t⟩
      apply keepsBind step
      · exact keepsFreshUvars step tvs
      · intro uvs
        exact keepsRet step _
  | con cn es =>
    cases cn with
    | none =>
      simp only [inferExpModel]
      exact keepsBind step _ _
        (keepsInferExpListModel step l env es) (fun _ => keepsRet step _)
    | some name =>
      simp only [inferExpModel]
      apply keepsBind step
      · exact keepsLookupStEx step _ _ _ _
      · intro p1
        rcases p1 with ⟨tvs, expected, tid⟩
        apply keepsBind step
        · exact keepsInferExpListModel step l env es
        · intro actual
          apply keepsBind step
          · exact keepsFreshUvars step tvs.length
          · intro fresh
            apply keepsIgnoreBind step
            · exact keepsGuard step _ _ _
            · apply keepsIgnoreBind step
              · exact keepsAddConstraintsModel step _ _ _
              · exact keepsRet step _
  | fn x e =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsFreshUvar step
    · intro t1
      apply keepsBind step
      · exact keepsInferExpModel step l _ e
      · intro t2
        exact keepsRet step _
  | app op es =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpListModel step l env es
    · intro ts
      apply keepsBind step
      · exact keepsConstrainOpModel step l op ts
      · intro t
        exact keepsRet step _
  | log _ e1 e2 =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e1
    · intro t1
      apply keepsBind step
      · exact keepsInferExpModel step l env e2
      · intro t2
        apply keepsIgnoreBind step
        · exact keepsAddConstraintModel step l t1 (.app [] 1)
        · apply keepsIgnoreBind step
          · exact keepsAddConstraintModel step l t2 (.app [] 1)
          · exact keepsRet step _
  | if_ e1 e2 e3 =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e1
    · intro t1
      apply keepsIgnoreBind step
      · exact keepsAddConstraintModel step l t1 (.app [] 1)
      · apply keepsBind step
        · exact keepsInferExpModel step l env e2
        · intro t2
          apply keepsBind step
          · exact keepsInferExpModel step l env e3
          · intro t3
            apply keepsIgnoreBind step
            · exact keepsAddConstraintModel step l t2 t3
            · exact keepsRet step _
  | mat e pes =>
    by_cases hpes : pes = []
    · simp only [inferExpModel, hpes, ite_true]
      exact keepsFailwith step _ _
    · simp only [inferExpModel, hpes, ite_false]
      apply keepsBind step
      · exact keepsInferExpModel step l env e
      · intro t1
        apply keepsBind step
        · exact keepsFreshUvar step
        · intro t2
          apply keepsBind step
          · exact keepsInferPesModel step l env pes t1 t2
          · intro u
            cases u
            exact keepsRet step _
  | let_ x e1 e2 =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e1
    · intro t1
      apply keepsBind step
      · exact keepsInferExpModel step l _ e2
      · intro t2
        exact keepsRet step _
  | letrec funs e =>
    simp only [inferExpModel]
    apply keepsIgnoreBind step
    · exact keepsCheckDups step _ _ _
    · apply keepsBind step
      · exact keepsFreshUvars step funs.length
      · intro uvars
        apply keepsBind step
        · exact keepsRet step _
        · intro env'
          apply keepsBind step
          · exact keepsInferFunsModel step l _ funs
          · intro funsTs
            apply keepsIgnoreBind step
            · exact keepsAddConstraintsModel step _ _ _
            · apply keepsBind step
              · exact keepsInferExpModel step l _ e
              · intro t
                exact keepsRet step _
  | tannot e t =>
    simp only [inferExpModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e
    · intro t1
      apply keepsBind step
      · exact keepsTypeNameCheckSubst step _ _ _ _ _
      · intro t2
        apply keepsIgnoreBind step
        · exact keepsAddConstraintModel step _ _ _
        · exact keepsRet step _
  | lannot e newLoc =>
    simp only [inferExpModel]
    exact keepsInferExpModel step _ env e
termination_by sizeOf e

/-- The expression-list part of the shared expression-inference walk. -/
theorem keepsInferExpListModel (step : InferStep R) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env)
    (es : List Flapjack.AstHOL.Exp) :
    Keeps R (inferExpListModel l env es) := by
  cases es with
  | nil =>
    simp only [inferExpListModel]
    exact keepsRet step _
  | cons e es =>
    simp only [inferExpListModel]
    apply keepsBind step
    · exact keepsInferExpModel step l env e
    · intro t
      apply keepsBind step
      · exact keepsInferExpListModel step l env es
      · intro ts
        exact keepsRet step _
termination_by sizeOf es

/-- The pattern-expression list part of the shared expression-inference walk. -/
theorem keepsInferPesModel (step : InferStep R) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env)
    (pes : List (Pat × Flapjack.AstHOL.Exp))
    (t1 t2 : InferT) :
    Keeps R (inferPesModel l env pes t1 t2) := by
  cases pes with
  | nil =>
    simp only [inferPesModel]
    exact keepsRet step _
  | cons pe pes =>
    rcases pe with ⟨p, e⟩
    simp only [inferPesModel]
    apply keepsBind step
    · exact keepsInferPatternModel step l env p
    · intro p1
      rcases p1 with ⟨t1', bindings⟩
      apply keepsIgnoreBind step
      · exact keepsCheckDups step _ _ _
      · apply keepsBind step
        · exact keepsAddConstraintModel step l t1 t1'
        · intro u
          cases u
          apply keepsBind step
          · exact keepsInferExpModel step l _ e
          · intro t2'
            apply keepsBind step
            · exact keepsAddConstraintModel step l t2 t2'
            · intro u2
              cases u2
              apply keepsBind step
              · exact keepsInferPesModel step l env pes t1 t2
              · intro u3
                cases u3
                exact keepsRet step _
termination_by sizeOf pes

/-- The function-list part of the shared expression-inference walk. -/
theorem keepsInferFunsModel (step : InferStep R) (l : LocErrInfo)
    (env : Flapjack.Compiler.Inference.Infer.Env)
    (funs : List (VarN × VarN × Flapjack.AstHOL.Exp)) :
    Keeps R (inferFunsModel l env funs) := by
  cases funs with
  | nil =>
    simp only [inferFunsModel]
    exact keepsRet step _
  | cons entry funs =>
    rcases entry with ⟨f, x, e⟩
    simp only [inferFunsModel]
    apply keepsBind step
    · exact keepsFreshUvar step
    · intro uvar
      apply keepsBind step
      · exact keepsInferExpModel step l _ e
      · intro t
        apply keepsBind step
        · exact keepsInferFunsModel step l env funs
        · intro ts
          exact keepsRet step _
termination_by sizeOf funs
end

theorem yieldsTypeNameCheckSubstUnit {Pre : InferState → Prop}
    (l : LocErrInfo) (f : MlString → MlString) (env : TenvAbbrev)
    (fvs : List MlString) (t : AstT) :
    Yields Pre (typeNameCheckSubst (state := InferState) l f env fvs t)
      (fun (_ : SemanticT) (_ : InferState) => True) := by
  apply yieldsTypeNameCheckSubst
  intro s v _
  trivial

theorem yieldsCheckDupsUnit {Pre : InferState → Prop} {α error : Type}
    (l : LocErrInfo) (f : α → error) (xs : List α) :
    Yields Pre (checkDups (state := InferState) (error := error) l f xs)
      (fun (_ : Unit) (_ : InferState) => True) := by
  apply yieldsCheckDups
  intro s _
  trivial

end Flapjack.Compiler.Inference.InferProps
