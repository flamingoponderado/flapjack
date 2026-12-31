module

public import Flapjack.Compiler.Inference.InferProps.InfTidsUnify
public import Flapjack.Compiler.Inference.InferProps.SuccessEqns
public import Flapjack.Compiler.Inference.InferProps.NameBounds
public import Flapjack.Compiler.Inference.InferProps.TypeNameCheckState
public import Flapjack.NamespaceProps.All
public import Flapjack.NamespaceProps.Bind
public import Flapjack.NamespaceProps.Mono
public import Flapjack.NamespaceProps.InstanceIrrelevance

@[expose] public section

/-! A result-and-state walk for identifier-set preservation in inference. -/

namespace Flapjack.Compiler.Inference.InferProps
open Flapjack.AstHOL Flapjack.Misc.Location Flapjack.Basis.Pure.MlString
  Flapjack.NamespaceHOL Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.Infer.Operations
  Flapjack.Compiler.Inference.Infer.Constraint
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.TypeNameCheck
  Flapjack.Compiler.Inference.Infer.Duplicates
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Success
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Unify
  Flapjack.Translator.Monadic.MonadBase

/-- A unification variable carries no type identifiers. -/
theorem infSetTidsSubsetUvar (tids : Nat → Prop) (v : Nat) :
    infSetTidsSubset tids (.uvar v) := by
  intro id hid
  simp [infSetTids] at hid

/-- A de Bruijn variable carries no type identifiers. -/
theorem infSetTidsSubsetVarDb (tids : Nat → Prop) (n : Nat) :
    infSetTidsSubset tids (.varDb n) := by
  intro id hid
  simp [infSetTids] at hid

/-- An application is inside `tids` exactly when its tag and all argument
types are. -/
theorem infSetTidsSubsetApp (tids : Nat → Prop) (ts : List InferT) (tc : Nat) :
    infSetTidsSubset tids (.app ts tc) ↔
      tids tc ∧ ∀ t ∈ ts, infSetTidsSubset tids t := by
  constructor
  · intro h
    constructor
    · exact h tc (by simp [infSetTids])
    · intro t ht id hid
      refine h id ?_
      simp only [infSetTids]
      exact Or.inr ((infSetTidsList_iff ts id).mpr ⟨t, ht, hid⟩)
  · rintro ⟨htc, hts⟩ id hid
    simp only [infSetTids] at hid
    rcases hid with rfl | hlistid
    · exact htc
    · obtain ⟨t, ht, hit⟩ := (infSetTidsList_iff ts id).mp hlistid
      exact hts t ht id hit

/-- Every primitive type identifier belongs to a positive primitive set. -/
theorem primTidsOfMem {tids : Nat → Prop} (h : primTids true tids) {n : Nat}
    (hn : n ∈ TlistNum :: TboolNum :: primTypeNums) : tids n :=
  (h n hn).mpr rfl

/-- A primitive nullary application is inside the identifier set. -/
theorem primTidsAppSubset {tids : Nat → Prop} (h : primTids true tids) {n : Nat}
    (hn : n ∈ TlistNum :: TboolNum :: primTypeNums) :
    infSetTidsSubset tids (.app [] n) := by
  rw [infSetTidsSubsetApp]
  exact ⟨primTidsOfMem h hn, by simp⟩

/-- A source type substitution preserves the identifier set when every
substituted type and every source type is inside it. -/
theorem typeSubstListSubsetOf {tids : Nat → Prop}
    (subst : List (MlString × InferT)) (ts : List SemanticT)
    (hsubst : ∀ p ∈ subst, infSetTidsSubset tids p.2)
    (hset : ∀ t ∈ ts, infSetTidsSubset tids (unconvertT t)) :
    ∀ t ∈ ts.map (inferTypeSubst subst), infSetTidsSubset tids t := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
  intro id hid
  rcases infSetTidsInferTypeSubstSubset subst orig id hid with h1 | ⟨s, hs, hid'⟩
  · exact hset orig horig id (by simpa [infSetTidsUnconvert] using h1)
  · rcases List.mem_map.mp hs with ⟨p, hp, rfl⟩
    exact hsubst p hp id hid'

/-- A de Bruijn substitution preserves the identifier set when every
substituted type and the original type are inside it. -/
theorem inferDeBruijnSubstSubsetOf {tids : Nat → Prop} (subst : List InferT)
    (t : InferT) (hsubst : ∀ s ∈ subst, infSetTidsSubset tids s)
    (ht : infSetTidsSubset tids t) :
    infSetTidsSubset tids (inferDeBruijnSubst subst t) := by
  intro id hid
  rcases infSetTidsInferDeBruijnSubstSubset subst t id hid with h | ⟨s, hs, hids⟩
  · exact ht id h
  · exact hsubst s hs id hids

/-- Widening the identifier-set predicate preserves the environment bound. -/
theorem infSetTidsIenvMono {tids tids' : Nat → Prop} {env : Infer.Env}
    (hsub : ∀ id, tids id → tids' id) (h : infSetTidsIenv tids env) :
    infSetTidsIenv tids' env := by
  rcases h with ⟨ht, hc, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro id entry found id' hid
    exact hsub id' (ht id entry found id' hid)
  · intro id entry found
    rcases hc id entry found with ⟨hall, ht2⟩
    exact ⟨fun t mem id' hid => hsub id' (hall t mem id' hid), hsub _ ht2⟩
  · intro id entry found id' hid
    exact hsub id' (hv id entry found id' hid)

/-- Every element of a `zipWith` comes from a pair of list members. -/
theorem zipWithMember {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β) {z : γ}, z ∈ xs.zipWith f ys →
      ∃ x y, x ∈ xs ∧ y ∈ ys ∧ f x y = z := by
  intro xs
  induction xs with
  | nil =>
    intro ys z hz
    simp [List.zipWith] at hz
  | cons x xs ih =>
    intro ys z hz
    cases ys with
    | nil => simp [List.zipWith] at hz
    | cons y ys =>
      simp only [List.zipWith, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨x, y, by simp, by simp, rfl⟩
      · obtain ⟨x', y', hx', hy', hf⟩ := ih ys hz
        exact ⟨x', y', by simp [hx'], by simp [hy'], hf⟩

/-- The identifier-set substitution invariant: every range value satisfies
`tids` and the substitution is well formed. -/
abbrev TidsInv (tids : Nat → Prop) (s : InferState) : Prop :=
  infSetTidsSubst tids s.subst ∧ tWfs s.subst

/-- A monadic operation carries the identifier-set invariant and returns a type
or value satisfying a value-only postcondition. -/
def YieldsT (tids : Nat → Prop) (Pre : Prop) {α ε : Type}
    (op : M InferState α ε) (Post : α → Prop) : Prop :=
  ∀ s x s', op s = (.success x, s') → Pre → TidsInv tids s →
    Post x ∧ TidsInv tids s'

theorem yieldsTWeakenPre {tids : Nat → Prop} {P Q : Prop} {α ε : Type}
    {op : M InferState α ε} {Post : α → Prop}
    (h : YieldsT tids P op Post) (hqp : Q → P) :
    YieldsT tids Q op Post := by
  intro s x s' hrun hq hinv
  exact h s x s' hrun (hqp hq) hinv

theorem yieldsTRet {tids : Nat → Prop} {Pre : Prop} {α ε : Type}
    {Post : α → Prop} (x : α) (hpost : Pre → Post x) :
    YieldsT tids Pre (ret (state := InferState) (exception := ε) x) Post := by
  intro s x' s' hrun hpre hinv
  rcases (retSuccess (state := InferState) (exception := ε) x s x' s').1 hrun
    with ⟨rfl, rfl⟩
  exact ⟨hpost hpre, hinv⟩

theorem yieldsTFailwith {tids : Nat → Prop} {Pre : Prop} {α error : Type}
    {Post : α → Prop} (l : LocErrInfo) (msg : error) :
    YieldsT tids Pre
      (failwith (state := InferState) (value := α) l msg) Post := by
  intro s x s' hrun _ _
  simp [failwith] at hrun

theorem yieldsTGuard {tids : Nat → Prop} {Pre : Prop} {Post : Unit → Prop}
    {error : Type} (p : Bool) (l : LocErrInfo) (msg : error)
    (hpost : p = true → Pre → Post ()) :
    YieldsT tids Pre (guard (state := InferState) p l msg) Post := by
  intro s x s' hrun hpre hinv
  rcases (guardSuccess p l msg s x s').1 hrun with ⟨hp, rfl, rfl⟩
  exact ⟨hpost hp hpre, hinv⟩

theorem yieldsTLookupStEx {tids : Nat → Prop} {Pre : Prop} {α : Type}
    {Post : α → Prop} (l : LocErrInfo) (kind : MlString)
    (id : Ident MlString MlString) (env : Namespace MlString MlString α)
    (hpost : ∀ v, Pre → nsLookup env id = some v → Post v) :
    YieldsT tids Pre (lookupStEx (state := InferState) l kind id env) Post := by
  intro s v s' hrun hpre hinv
  rcases (lookupStExSuccess l kind id env s v s').1 hrun with ⟨hlook, rfl⟩
  exact ⟨hpost v hpre hlook, hinv⟩

theorem yieldsTFreshUvar {tids : Nat → Prop} {Pre : Prop} {ε : Type}
    {Post : InferT → Prop}
    (hpost : ∀ (s : InferState), Pre → Post (.uvar s.nextUvar)) :
    YieldsT tids Pre (freshUvar (ε := ε)) Post := by
  intro s t s' hrun hpre hinv
  rcases (freshUvarSuccess (ε := ε) s t s').1 hrun with ⟨rfl, rfl⟩
  refine ⟨hpost s hpre, ?_⟩
  simpa [TidsInv] using hinv

theorem yieldsTFreshUvars {tids : Nat → Prop} {Pre : Prop} {ε : Type} (n : Nat)
    {Post : List InferT → Prop}
    (hpost : ∀ (s : InferState), Pre →
      Post ((List.range n).map (fun k => InferT.uvar (s.nextUvar + k)))) :
    YieldsT tids Pre (freshUvars (ε := ε) n) Post := by
  intro s ts s' hrun hpre hinv
  rcases (nFreshUvarSuccess (ε := ε) n s ts s').1 hrun with ⟨rfl, rfl⟩
  refine ⟨hpost s hpre, ?_⟩
  simpa [TidsInv] using hinv

theorem yieldsTFreshUvarsSubset {tids : Nat → Prop} {Pre : Prop} {ε : Type}
    (n : Nat) :
    YieldsT tids Pre (freshUvars (ε := ε) n)
      (fun ts => ∀ t ∈ ts, infSetTidsSubset tids t) := by
  apply yieldsTFreshUvars
  intro s _ t ht
  rcases List.mem_map.mp ht with ⟨k, _, rfl⟩
  exact infSetTidsSubsetUvar tids _

theorem yieldsTAddConstraintModel {tids : Nat → Prop} {Pre : Prop}
    {Post : Unit → Prop} (l : LocErrInfo) (a b : InferT)
    (ha : Pre → infSetTidsSubset tids a)
    (hb : Pre → infSetTidsSubset tids b)
    (hpost : Pre → Post ()) :
    YieldsT tids Pre (addConstraintModel l a b) Post := by
  intro s x s' hrun hpre hinv
  rcases (addConstraintSuccess l a b s s' x).1 hrun with ⟨hx, subst, huni, hst⟩
  cases hx
  rw [hst]
  refine ⟨hpost hpre, ?_⟩
  exact ⟨(tUnifySetTids tids).1 s.subst a b hinv.2 subst
      ⟨hinv.1, ha hpre, hb hpre, huni⟩,
    tUnifyWfs s.subst a b subst ⟨hinv.2, huni⟩⟩

theorem yieldsTAddConstraintsModel {tids : Nat → Prop} {Pre : Prop}
    {Post : Unit → Prop} (l : LocErrInfo) (ts1 ts2 : List InferT)
    (h1 : Pre → ∀ t ∈ ts1, infSetTidsSubset tids t)
    (h2 : Pre → ∀ t ∈ ts2, infSetTidsSubset tids t)
    (hpost : Pre → Post ()) :
    YieldsT tids Pre (addConstraintsModel l ts1 ts2) Post := by
  intro s x s' hrun hpre hinv
  rcases (addConstraintsSuccess l ts1 ts2 s s' x).1 hrun with
    ⟨_, hx, _, _, hpure⟩
  cases hx
  have everyZip1 : ∀ t ∈ (ts1.zip ts2).map Prod.fst, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact h1 hpre p.1 (List.of_mem_zip hp).1
  have everyZip2 : ∀ t ∈ (ts1.zip ts2).map Prod.snd, infSetTidsSubset tids t := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact h2 hpre p.2 (List.of_mem_zip hp).2
  refine ⟨hpost hpre, ?_⟩
  exact ⟨pureAddConstraintsSetTids s.subst (ts1.zip ts2) s'.subst tids
      ⟨hinv.2, everyZip1, everyZip2, hinv.1, hpure⟩,
    pureAddConstraintsWfs s.subst (ts1.zip ts2) s'.subst ⟨hpure, hinv.2⟩⟩

theorem applySubstListSuccess {ε : Type} (ts : List InferT)
    (s : InferState) (v : List InferT) (s' : InferState) :
    (Operations.applySubstList (error := ε) ts s = (.success v, s')) ↔
      s' = s ∧ v = ts.map (tWalkstar s.subst) := by
  simp only [Operations.applySubstList, Flapjack.Translator.Monadic.MonadBase.bind,
    Flapjack.Translator.Monadic.MonadBase.ret, Operations.read]
  constructor
  · intro h
    simp only [Prod.mk.injEq, Exc.success.injEq] at h
    exact ⟨h.2.symm, h.1.symm⟩
  · rintro ⟨hs', hv⟩
    rw [← hv, ← hs']

theorem yieldsTApplySubstList {tids : Nat → Prop} {Pre : Prop}
    {ε : Type} (ts : List InferT)
    (hts : Pre → ∀ t ∈ ts, infSetTidsSubset tids t) :
    YieldsT tids Pre (Operations.applySubstList (error := ε) ts)
      (fun ts' => ∀ t ∈ ts', infSetTidsSubset tids t) := by
  intro s x s' hrun hpre hinv
  rcases (applySubstListSuccess ts s x s').1 hrun with ⟨hs', hv⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [hv] at ht
    rcases List.mem_map.mp ht with ⟨orig, horig, rfl⟩
    exact tWalkstarSetTids s.subst orig (tWalkstar s.subst orig) tids
      ⟨hinv.2, hinv.1, hts hpre orig horig, rfl⟩
  · rw [hs']
    exact hinv

theorem yieldsTCheckDups {tids : Nat → Prop} {Pre : Prop} {α error : Type}
    (l : LocErrInfo) (f : α → error) (ls : List α) :
    YieldsT tids Pre (checkDups (state := InferState) (error := error) l f ls)
      (fun _ => True) := by
  intro s x s' hrun _ hinv
  rcases (checkDups_success l f ls s x s').1 hrun with ⟨hs', _⟩
  rw [hs']
  exact ⟨trivial, hinv⟩

private theorem nsAllBindAny {M N V : Type} [DecidableEq M] [DecidableEq N]
    (P : Ident M N → V → Prop) (x : N) (v : V) (e : Namespace M N V)
    (h : P (.short x) v ∧ nsAll P e) : nsAll P (nsBind x v e) := by
  intro id value found
  by_cases same : id = .short x
  · subst id
    rw [nsLookup_nsBind.1 x v e] at found
    cases found
    exact h.1
  · rw [nsLookup_nsBind.2 id x v e same] at found
    exact h.2 id value found

theorem nsAllAppendAny {M N V : Type} [DecidableEq M] [DecidableEq N]
    (P : Ident M N → V → Prop) (e1 e2 : Namespace M N V)
    (h : nsAll P e1 ∧ nsAll P e2) : nsAll P (nsAppend e1 e2) := by
  intro id value found
  cases e1 with
  | bind vs1 ms1 =>
    cases e2 with
    | bind vs2 ms2 =>
      cases id with
      | short name =>
        cases hlook : vs1.lookup name with
        | none =>
          apply h.2 (.short name) value
          simpa [nsAppend, nsLookup, List.lookup_append, hlook] using found
        | some v =>
          apply h.1 (.short name) value
          simpa [nsAppend, nsLookup, List.lookup_append, hlook] using found
      | long name rest =>
        cases hlook : ms1.lookup name with
        | none =>
          apply h.2 (.long name rest) value
          simpa [nsAppend, nsLookup, List.lookup_append, hlook] using found
        | some env =>
          apply h.1 (.long name rest) value
          simpa [nsAppend, nsLookup, List.lookup_append, hlook] using found

theorem nsAllAlistToNsAny {M N V : Type} [DecidableEq M] [DecidableEq N]
    (R : Ident M N → V → Prop) (l : List (N × V)) :
    (∀ entry ∈ l, R (.short entry.1) entry.2) → nsAll R (alistToNs l) := by
  intro all id v found
  cases id with
  | long mod rest => simp [alistToNs, nsLookup] at found
  | short name =>
    simp only [alistToNs, nsLookup] at found
    induction l with
    | nil => simp at found
    | cons entry entries ih =>
      rcases entry with ⟨key, value⟩
      by_cases same : name = key
      · subst key
        simp [List.lookup] at found
        subst v
        exact all (name, value) (by simp)
      · have ne : (name == key) = false := by simp [same]
        simp [List.lookup, ne] at found
        apply ih ?_ found
        intro entry member
        exact all entry (by simp [member])

theorem infSetTidsIenvInfT {tids : Nat → Prop} {env : Infer.Env}
    (h : infSetTidsIenv tids env) :
    nsAll (fun _ entry => setTidsSubset tids entry.2) env.infT := by
  unfold infSetTidsIenv at h
  refine nsAll_mono _ _ ?_ env.infT h.1
  intro id entry hentry id' hid
  exact hentry id' (by simpa [infSetTidsUnconvert] using hid)

theorem infSetTidsIenvLookupV {tids : Nat → Prop} {env : Infer.Env}
    {id : Ident MlString MlString} {v : Nat × InferT}
    (h : infSetTidsIenv tids env) (hlook : nsLookup env.infV id = some v) :
    infSetTidsSubset tids v.2 := by
  unfold infSetTidsIenv at h
  exact h.2.2 id v hlook

theorem infSetTidsIenvLookupC {tids : Nat → Prop} {env : Infer.Env}
    {id : Ident MlString MlString}
    {entry : List MlString × List SemanticT × Nat}
    (h : infSetTidsIenv tids env) (hlook : nsLookup env.infC id = some entry) :
    (∀ t ∈ entry.2.1, infSetTidsSubset tids (unconvertT t)) ∧ tids entry.2.2 := by
  unfold infSetTidsIenv at h
  exact h.2.1 id entry hlook

theorem infSetTidsIenvLookupT {tids : Nat → Prop} {env : Infer.Env}
    {id : Ident MlString MlString} {entry : List MlString × SemanticT}
    (h : infSetTidsIenv tids env) (hlook : nsLookup env.infT id = some entry) :
    infSetTidsSubset tids (unconvertT entry.2) := by
  unfold infSetTidsIenv at h
  exact h.1 id entry hlook

theorem infSetTidsIenvBindV {tids : Nat → Prop} {env : Infer.Env}
    (h : infSetTidsIenv tids env) (name : MlString) (entry : Nat × InferT)
    (hentry : infSetTidsSubset tids entry.2) :
    infSetTidsIenv tids { env with infV := nsBind name entry env.infV } := by
  unfold infSetTidsIenv at h ⊢
  refine ⟨h.1, h.2.1, ?_⟩
  exact nsAllBindAny (fun _ e => infSetTidsSubset tids e.2) name entry env.infV
    ⟨hentry, h.2.2⟩

theorem infSetTidsIenvOptBindV {tids : Nat → Prop} {env : Infer.Env}
    (h : infSetTidsIenv tids env) (o : Option MlString) (entry : Nat × InferT)
    (hentry : infSetTidsSubset tids entry.2) :
    infSetTidsIenv tids { env with infV := nsOptBind o entry env.infV } := by
  unfold infSetTidsIenv at h ⊢
  refine ⟨h.1, h.2.1, ?_⟩
  apply nsAll_nsOptBind
  constructor
  · cases o with
    | none => exact Or.inl rfl
    | some n => exact Or.inr ⟨n, rfl, hentry⟩
  · exact h.2.2

theorem infSetTidsIenvAppendV {tids : Nat → Prop} {env new : Infer.Env}
    (hnew : nsAll (fun _ entry => infSetTidsSubset tids entry.2) new.infV)
    (h : infSetTidsIenv tids env) :
    infSetTidsIenv tids { env with infV := nsAppend new.infV env.infV } := by
  unfold infSetTidsIenv at h ⊢
  refine ⟨h.1, h.2.1, ?_⟩
  exact nsAllAppendAny (fun _ entry => infSetTidsSubset tids entry.2)
    new.infV env.infV ⟨hnew, h.2.2⟩

theorem infSetTidsIenvAlistV {tids : Nat → Prop} {env : Infer.Env}
    (h : infSetTidsIenv tids env)
    (l : List (MlString × (Nat × InferT)))
    (hl : ∀ entry ∈ l, infSetTidsSubset tids entry.2.2) :
    infSetTidsIenv tids
      { env with infV := nsAppend (alistToNs l) env.infV } := by
  have hnew : nsAll (fun _ entry => infSetTidsSubset tids entry.2) (alistToNs l) :=
    nsAllAlistToNsAny (M := MlString) (fun _ entry => infSetTidsSubset tids entry.2) l
      (fun entry hentry => hl entry hentry)
  exact infSetTidsIenvAppendV (new := { env with infV := alistToNs l }) hnew h

private theorem typeNameSubstInferSubstSetTids {tids : Nat → Prop}
    {cenv : Infer.Env} (hprim : primTids true tids)
    (hienv : infSetTidsIenv tids cenv) (typ : AstT) :
    infSetTidsSubset tids (inferTypeSubst [] (typeNameSubst cenv.infT typ)) := by
  have hset : setTidsSubset tids (typeNameSubst cenv.infT typ) :=
    setTidsSubsetTypeNameSubst cenv.infT typ tids
      ⟨hprim, infSetTidsIenvInfT hienv⟩
  intro id hid
  rcases infSetTidsInferTypeSubstSubset [] (typeNameSubst cenv.infT typ) id hid
    with hset' | witness
  · exact hset id hset'
  · rcases witness with ⟨s, hs, _⟩
    simp at hs

theorem yieldsTTypeNameCheckSubst {tids : Nat → Prop} {Pre : Prop}
    (l : LocErrInfo) (f : MlString → MlString) (cenv : Infer.Env)
    (fvs : List MlString) (typ : AstT)
    (hpre : Pre → primTids true tids ∧ infSetTidsIenv tids cenv) :
    YieldsT tids Pre
      (typeNameCheckSubst (state := InferState) l f cenv.infT fvs typ)
      (fun styp => infSetTidsSubset tids (inferTypeSubst [] styp)) := by
  intro s styp s' hrun hP hinv
  rcases (typeNameCheckSubstSuccess.1 typ l f cenv.infT fvs styp s s').1 hrun with
    ⟨hs, hr, _, _⟩
  rcases hpre hP with ⟨hprim, hienv⟩
  refine ⟨?_, ?_⟩
  · rw [hr]
    exact typeNameSubstInferSubstSetTids hprim hienv typ
  · rw [← hs]
    exact hinv

theorem yieldsTTypeNameCheckSubstList {tids : Nat → Prop} {Pre : Prop}
    (l : LocErrInfo) (f : MlString → MlString) (cenv : Infer.Env)
    (fvs : List MlString) (types : List AstT)
    (hpre : Pre → primTids true tids ∧ infSetTidsIenv tids cenv) :
    YieldsT tids Pre
      (typeNameCheckSubstList (state := InferState) l f cenv.infT fvs types)
      (fun styps => ∀ styp ∈ styps, infSetTidsSubset tids (inferTypeSubst [] styp)) := by
  intro s styps s' hrun hP hinv
  rcases (typeNameCheckSubstSuccess.2 types l f cenv.infT fvs styps s s').1 hrun with
    ⟨hs, hr, _, _⟩
  rcases hpre hP with ⟨hprim, hienv⟩
  refine ⟨?_, ?_⟩
  · intro styp hstyp
    rw [hr] at hstyp
    rcases List.mem_map.mp hstyp with ⟨orig, horig, rfl⟩
    exact typeNameSubstInferSubstSetTids hprim hienv orig
  · rw [← hs]
    exact hinv

theorem yieldsTRetBind {tids : Nat → Prop} {Pre : Prop} {α β ε : Type}
    {v : α} {next : α → M InferState β ε} {Post : β → Prop}
    (hnext : YieldsT tids Pre (next v) Post) :
    YieldsT tids Pre
      (bind (ret (state := InferState) (exception := ε) v) next) Post := by
  intro s x s' hrun hpre hinv
  exact hnext s x s' hrun hpre hinv

theorem yieldsTBind {tids : Nat → Prop} {Pre : Prop} {α β ε : Type}
    {op : M InferState α ε} {next : α → M InferState β ε}
    {Post1 : α → Prop} {Post2 : β → Prop}
    (hop : YieldsT tids Pre op Post1)
    (hnext : ∀ a, YieldsT tids (Pre ∧ Post1 a) (next a) Post2) :
    YieldsT tids Pre (bind op next) Post2 := by
  intro s x s' hrun hpre hinv
  rcases (bindSuccess op next s x s').1 hrun with ⟨a, s1, h1, h2⟩
  rcases hop s a s1 h1 hpre hinv with ⟨hpost1, hinv1⟩
  exact hnext a s1 x s' h2 ⟨hpre, hpost1⟩ hinv1

theorem yieldsTIgnoreBind {tids : Nat → Prop} {Pre : Prop} {α β ε : Type}
    {op : M InferState α ε} {next : M InferState β ε} {Post2 : β → Prop}
    (hop : YieldsT tids Pre op (fun _ => True))
    (hnext : YieldsT tids Pre next Post2) :
    YieldsT tids Pre (ignoreBind op next) Post2 := by
  intro s x s' hrun hpre hinv
  rcases (ignoreBindSuccess op next s x s').1 hrun with ⟨a, s1, h1, h2⟩
  rcases hop s a s1 h1 hpre hinv with ⟨_, hinv1⟩
  exact hnext s1 x s' h2 hpre hinv1

theorem yieldsTIgnoreBindWith {tids : Nat → Prop} {Pre Q : Prop} {α β ε : Type}
    {op : M InferState α ε} {next : M InferState β ε} {Post2 : β → Prop}
    (hop : YieldsT tids Pre op (fun _ => Q))
    (hnext : YieldsT tids (Pre ∧ Q) next Post2) :
    YieldsT tids Pre (ignoreBind op next) Post2 := by
  intro s x s' hrun hpre hinv
  rcases (ignoreBindSuccess op next s x s').1 hrun with ⟨a, s1, h1, h2⟩
  rcases hop s a s1 h1 hpre hinv with ⟨hq, hinv1⟩
  exact hnext s1 x s' h2 ⟨hpre, hq⟩ hinv1

end Flapjack.Compiler.Inference.InferProps
