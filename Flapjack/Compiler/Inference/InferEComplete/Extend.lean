module

public import Flapjack.Compiler.Inference.InferEComplete
public import Flapjack.Compiler.Inference.InferEComplete.PureConstraints
public import Flapjack.Compiler.Inference.InferEComplete.UnifyIgnore
public import Flapjack.Compiler.Inference.InferProps.CheckMonotone
public import Flapjack.Compiler.Inference.InferProps.Constraints
public import Flapjack.Compiler.Inference.InferProps.Keeps
public import Flapjack.Compiler.Inference.InferProps.VwalkCheck
public import Flapjack.Compiler.Inference.Unify.Compat
public import Flapjack.Compiler.Inference.Unify.Walkstar.Submap
public import Flapjack.Compiler.Inference.Unify.Walkstar.Variable
public import Flapjack.FiniteMap.AlistExact.Union
public import Flapjack.FiniteMap.DomExact
public import Flapjack.Misc.BasicFacts

@[expose] public section

/-! Grounded compatibility and substitution-extension lemmas after
`check_t_less` in `infer_eCompleteScript.sml`. -/
namespace Flapjack.Compiler.Inference.InferEComplete
open Flapjack Flapjack.TypeSystemHOL
  Flapjack.Compiler.Inference.Infer
  Flapjack.Compiler.Inference.Infer.Completion
  Flapjack.Compiler.Inference.Infer.HOLState
  Flapjack.Compiler.Inference.InferProps
  Flapjack.Compiler.Inference.InferProps.Constraints
  Flapjack.Compiler.Inference.Unify
  Flapjack.Compiler.Inference.EnvRel

local instance : Nonempty InferT := ⟨.uvar 0⟩

private theorem finiteMapWitness (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s := by
  cases s
  exact ⟨rfl, rfl, rfl⟩

/-- The canonical source-map parameter witness for `t_compat_bi_ground`. -/
theorem holFmapAsFiniteSupportParamWitness_tCompatBiGround_a
    (a : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a)).lookup key = a.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a)).finiteSupport =
        a.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad a) = a :=
  finiteMapWitness a key

/-- The canonical target-map parameter witness for `t_compat_bi_ground`. -/
theorem holFmapAsFiniteSupportParamWitness_tCompatBiGround_b
    (b : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).lookup key = b.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b)).finiteSupport =
        b.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad b) = b :=
  finiteMapWitness b key

private theorem tCompatWalkstarEq (a b : HolFiniteMapExact Nat InferT)
    (hab : tCompat a b) (hba : tCompat b a) (n : Nat)
    (h0 : ∀ uv, uv ∈ a.domain →
      checkT n (fun _ => False) (tWalkstar a (.uvar uv)))
    (hdom : a.domain = b.domain) :
    ∀ t : InferT, tWalkstar a t = tWalkstar b t := by
  rcases hab with ⟨hwA, hwB, hAB⟩
  rcases hba with ⟨_, _, hBA⟩
  intro t
  refine InferT.rec
    (motive_1 := fun t => tWalkstar a t = tWalkstar b t)
    (motive_2 := fun ts => ts.map (tWalkstar a) = ts.map (tWalkstar b))
    ?_ ?_ ?_ ?_ ?_ t
  · intro k
    rw [(tWalkstarEqn1 a k [] 0 hwA).1, (tWalkstarEqn1 b k [] 0 hwB).1]
  · intro ts tc ih
    rw [(tWalkstarEqn1 a 0 ts tc hwA).2, (tWalkstarEqn1 b 0 ts tc hwB).2, ih]
  · intro v
    by_cases hv : v ∈ a.domain
    · have hchecked := h0 v hv
      have hT := tWalkstarNoVars n (tWalkstar a (.uvar v)) b ⟨hwB, hchecked⟩
      have hcompat := hAB (.uvar v)
      rw [hT] at hcompat
      exact hcompat
    · have ha : tWalkstar a (.uvar v) = .uvar v :=
        (tWalkstarTuvarProps a v hwA).mp hv
      have hvb : v ∉ b.domain := by
        intro hmem
        have hmemA : v ∈ a.domain := by
          rw [hdom]
          exact hmem
        exact hv hmemA
      have hb : tWalkstar b (.uvar v) = .uvar v :=
        (tWalkstarTuvarProps b v hwB).mp hvb
      rw [ha, hb]
  · rfl
  · intro head tail hh ht
    simp only [List.map_cons, hh, ht]

/-- Original `t_compat_bi_ground`: two-sided compatibility with grounded types
on the source map gives grounded types on the target map, equal domains, and
pointwise and list normalization equality.  The binders a, n and b are bound in
first-occurrence order.  The compatibility and normalization models are equal
to HOL's definitions for well-formed substitutions only.  Outside t_wfs HOL
leaves t_walkstar unspecified and Lean makes a choice.  The t_compat premises
include t_wfs of both maps.  Length note: HOL is 46 lines from the Theorem line
through QED (522-567). Lean is 45 lines plus 38 lines of a private helper, 83
including helpers (about 1.8x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "t_compat_bi_ground"
  (fmap_as_finite_support_parameters := [a, b])]
theorem tCompatBiGround (a : HolFiniteMapExact Nat InferT) (n : Nat)
    (b : HolFiniteMapExact Nat InferT)
    (h : (∀ uv, uv ∈ a.domain →
      checkT n (fun _ => False) (tWalkstar a (.uvar uv))) ∧
      tCompat a b ∧ tCompat b a) :
    (∀ uv, uv ∈ b.domain →
      checkT n (fun _ => False) (tWalkstar b (.uvar uv))) ∧
    a.domain = b.domain ∧
    (∀ t : InferT, tWalkstar a t = tWalkstar b t) ∧
    ∀ ts : List InferT, ts.map (tWalkstar a) = ts.map (tWalkstar b) := by
  rcases h with ⟨h0, hab, hba⟩
  have hB : ∀ uv, uv ∈ b.domain →
      checkT n (fun _ => False) (tWalkstar b (.uvar uv)) := by
    intro uv hmemB
    have hmemA : uv ∈ a.domain := by
      by_contra hnotA
      rcases hba with ⟨hwB, hwA, hBA⟩
      have hwWalkA : tWalkstar a (.uvar uv) = .uvar uv :=
        (tWalkstarTuvarProps a uv hwA).mp hnotA
      have hAy : tWalkstar a (tWalkstar b (.uvar uv)) = .uvar uv := by
        rw [hBA (.uvar uv)]
        exact hwWalkA
      obtain ⟨k, hk, _, hkNe⟩ :=
        tWalkstarTuvarProps2 a (tWalkstar b (.uvar uv)) uv ⟨hwA, hAy⟩
      by_cases hkuv : k = uv
      · rw [hkuv] at hk
        exact ((tWalkstarTuvarProps b uv hwB).mpr hk) hmemB
      · have hkA : k ∈ a.domain := hkNe hkuv
        have hcheckA := h0 k hkA
        rw [hk] at hAy
        rw [hAy] at hcheckA
        simp at hcheckA
    exact (tCompatGround a b n hab uv ⟨hmemA, h0 uv hmemA⟩).2
  have hdom : a.domain = b.domain := by
    apply Set.ext
    intro uv
    constructor
    · intro hmemA
      exact (tCompatGround a b n hab uv ⟨hmemA, h0 uv hmemA⟩).1
    · intro hmemB
      exact (tCompatGround b a n hba uv ⟨hmemB, hB uv hmemB⟩).1
  have hEq := tCompatWalkstarEq a b hab hba n h0 hdom
  refine ⟨hB, hdom, hEq, ?_⟩
  intro ts
  exact List.map_congr_left (fun t _ => hEq t)

/-- The canonical source-map parameter witness for `t_compat_bi_ground`'s
successor theorem. -/
theorem holFmapAsFiniteSupportParamWitness_submapTWalkstarReplace_s0
    (s0 : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).lookup key = s0.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0)).finiteSupport =
        s0.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s0) = s0 :=
  finiteMapWitness s0 key

/-- The canonical smaller-map parameter witness for
`submap_t_walkstar_replace`. -/
theorem holFmapAsFiniteSupportParamWitness_submapTWalkstarReplace_s
    (s : HolFiniteMapExact Nat InferT) (key : Nat) :
    (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).lookup key = s.lookup key ∧
      (FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s)).finiteSupport =
        s.finiteSupport ∧
      FiniteMapBroad.ofBroad (FiniteMapBroad.toBroad s) = s :=
  finiteMapWitness s key

/-- Original `submap_t_walkstar_replace`: if the normalization under the
smaller map is already closed, extending the substitution by a well-formed
supermap leaves the normalized type unchanged.  The source binder `s'` is named
`s0` in Lean.  The walkstar model is equal to HOL's definition for well-formed
substitutions only.  Outside t_wfs HOL leaves t_walkstar unspecified and Lean
makes a choice.  This theorem carries t_wfs s'.  Length note: HOL is 11 lines
from the Theorem line through QED (647-657). Lean is 9 lines (about 0.8x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "submap_t_walkstar_replace"
  (fmap_as_finite_support_parameters := [s0, s])]
theorem submapTWalkstarReplace (s0 : HolFiniteMapExact Nat InferT)
    (s : HolFiniteMapExact Nat InferT) (n : Nat) (h : InferT)
    (hp : tWfs s0 ∧ s.submap s0 ∧
      checkT n (fun _ => False) (tWalkstar s h)) :
    tWalkstar s h = tWalkstar s0 h := by
  rcases hp with ⟨hws0, hsub, hcheck⟩
  have hsubeq := tWalkstarSubmap s s0 h ⟨hsub, hws0⟩
  have hclosed := tWalkstarNoVars n (tWalkstar s h) s0 ⟨hws0, hcheck⟩
  exact (hsubeq.trans hclosed).symm

/-- Same-module carrier relation witness for the `InferState.subst` field. -/
theorem holFmapAsFiniteSupportRelationWitness_InferState :
    (∀ s : InferState, ofBroad (toBroad s) = s) ∧
      (∀ s : InferStateBroad, toBroad (ofBroad s) = s) :=
  Flapjack.Compiler.Inference.Infer.HOLState.holFmapAsFiniteSupportWitness

/-- Original `extend_one_props`: adding one closed type at the fresh unification
variable extends the completed substitution and preserves well-formedness,
submap relations, domain size, normalization at the fresh variable, and the
grounded-type check for every mapped variable.  The source let `s'` is kept in
Lean.  The relation qualifier names the `InferState.subst` field and the
standalone map `s`, with the same-module carrier witness
`holFmapAsFiniteSupportRelationWitness_InferState`.  The substitution and
walkstar models are equal to HOL's definitions for well-formed substitutions
only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified and Lean makes a
choice.  The premises include t_wfs of both substitutions.  Length note: HOL is
57 lines from the Theorem line through QED (570-626). Lean is 95 lines (about
1.7x). -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "extend_one_props"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem extendOneProps (st : InferState) (s : HolFiniteMapExact Nat InferT)
    (constraints : List (InferT × InferT)) (n : Nat) (t : SemanticT)
    (h : tWfs st.subst ∧ tWfs s ∧ pureAddConstraints st.subst constraints s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT n (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      checkFreevars n [] t = true ∧ s.domain = {k : Nat | k < st.nextUvar}) :
    let s' := s.updateListEq [(st.nextUvar, unconvertT t)]
    tWfs s' ∧
    pureAddConstraints s [(.uvar st.nextUvar, unconvertT t)] s' ∧
    s.submap s' ∧
    st.subst.submap s' ∧
    pureAddConstraints st.subst
      (constraints ++ [(.uvar st.nextUvar, unconvertT t)]) s' ∧
    s'.domain = {k : Nat | k < st.nextUvar + 1} ∧
    tWalkstar s' (.uvar st.nextUvar) = unconvertT t ∧
    ∀ uv : Nat, uv ∈ s'.domain →
      checkT n (fun _ => False) (tWalkstar s' (.uvar uv)) := by
  rcases h with ⟨hwsSt, hws, hpure, huvs, hcheckFree, hdom⟩
  set u : InferT := unconvertT t with hu
  set s' : HolFiniteMapExact Nat InferT :=
    s.updateListEq [(st.nextUvar, u)] with hs'
  have huCheck : checkT n (fun _ => False) u := by
    rw [hu]
    exact checkFreevarsToCheckT n t () hcheckFree
  have hnewPure : pureAddConstraints s [(.uvar st.nextUvar, u)] s' := by
    have hexists := pureAddConstraintsExists s [t] st.nextUvar n
      ⟨hws, hdom, by simpa using hcheckFree⟩
    have hExpanded : pureAddConstraints s
        [(.uvar st.nextUvar, unconvertT t)]
        (s.updateListEq [(st.nextUvar, unconvertT t)]) := by
      simpa using hexists
    simpa [hs', hu] using hExpanded
  have hsuccessS := pureAddConstraintsSuccess s [(.uvar st.nextUvar, u)] s'
    ⟨hws, hnewPure⟩
  have hws' : tWfs s' := hsuccessS.2.2.2
  have hsubSS' : s.submap s' := hsuccessS.1
  have hsuccessSt := pureAddConstraintsSuccess st.subst constraints s ⟨hwsSt, hpure⟩
  have hsubStS' : st.subst.submap s' :=
    HolFiniteMapExact.submap_trans hsuccessSt.1 hsubSS'
  have hcombined : pureAddConstraints st.subst
      (constraints ++ [(.uvar st.nextUvar, u)]) s' :=
    (pureAddConstraintsAppend st.subst constraints s' [(.uvar st.nextUvar, u)]).mpr
      ⟨s, hpure, hnewPure⟩
  have hdomS' : s'.domain = {k : Nat | k < st.nextUvar + 1} := by
    have hdomDom : s.dom = {k : Nat | k < st.nextUvar} := by
      simpa [HolFiniteMapExact.dom, HolFiniteMapExact.domain] using hdom
    have hdomUpdate := dom_updateListEq s [(st.nextUvar, u)]
    change (s.updateListEq [(st.nextUvar, u)]).dom =
      {k : Nat | k < st.nextUvar + 1}
    rw [hdomUpdate, hdomDom]
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hlookS' : s'.lookup st.nextUvar = some u := by
    rw [hs']
    simp [HolFiniteMapExact.updateListEq, FUPDATE_LIST_HOL, FUPDATE_HOL]
  have hwalkEntry : tWalkstar s' (.uvar st.nextUvar) = u := by
    rw [walkstarEqn s' hws' (.uvar st.nextUvar), tWalkEqn.1,
      tVwalkEq s' hws' st.nextUvar, hlookS']
    cases huEq : u with
    | uvar v =>
      rw [huEq] at huCheck
      simp only [checkT_uvar] at huCheck
    | varDb k => rfl
    | app ts tc =>
      rw [huEq] at huCheck
      dsimp only
      congr 1
      apply (map_eq_id (tWalkstar s') ts).mpr
      intro a ha
      have hlist := (checkT_app n tc (fun _ => False) ts).mp huCheck
      have haCheck := (checkTListForall n (fun _ => False) ts).mp hlist a ha
      exact tWalkstarNoVars n a s' ⟨hws', haCheck⟩
  have hlast : ∀ uv : Nat, uv ∈ s'.domain →
      checkT n (fun _ => False) (tWalkstar s' (.uvar uv)) := by
    intro uv huv
    by_cases hk : uv = st.nextUvar
    · rw [hk, hwalkEntry]
      exact huCheck
    · have hlt : uv < st.nextUvar + 1 := by
        have hmem := huv
        rw [hdomS'] at hmem
        exact hmem
      have hltK : uv < st.nextUvar := by omega
      have hmemS : uv ∈ s.domain := by
        rw [hdom]
        exact hltK
      have hcheckS := huvs uv hmemS
      have hsub := tWalkstarSubmap s s' (.uvar uv) ⟨hsubSS', hws'⟩
      have hclosed := tWalkstarNoVars n (tWalkstar s (.uvar uv)) s'
        ⟨hws', hcheckS⟩
      rw [hsub, hclosed]
      exact hcheckS
  exact ⟨hws', hnewPure, hsubSS', hsubStS', hcombined, hdomS', hwalkEntry, hlast⟩

private theorem lookup_updateListEq_zip_range
    (s : HolFiniteMapExact Nat InferT) (ls : List InferT) (offset n : Nat)
    (hn : n < ls.length) :
    (s.updateListEq (((List.range ls.length).map (fun i => offset + i)).zip ls)).lookup
      (offset + n) = some (ls.get ⟨n, hn⟩) := by
  let keys := (List.range ls.length).map (fun i => offset + i)
  let entries := keys.zip ls
  have hlen : keys.length = ls.length := by simp [keys]
  have hmem : (offset + n, ls.get ⟨n, hn⟩) ∈ entries := by
    apply List.mem_iff_getElem.mpr
    refine ⟨n, ?_, ?_⟩
    · simp [entries, keys, List.length_zip, hn]
    · simp [entries, keys, List.getElem_zip, List.getElem_map, List.getElem_range]
  have hnodupKeys : keys.Nodup := by
    simp only [keys]
    rw [List.nodup_map_iff (fun a b h => by omega)]
    exact List.nodup_range
  have hkeysMap : entries.map Prod.fst = keys := by
    exact List.map_fst_zip (Nat.le_of_eq hlen)
  have hnodupEntries : (entries.map Prod.fst).Nodup := by
    rw [hkeysMap]
    exact hnodupKeys
  have hnodupRev : ((entries.reverse).map Prod.fst).Nodup := by
    simpa [List.map_reverse] using List.nodup_reverse.mpr hnodupEntries
  rw [HolFiniteMapExact.lookup_updateListEq_some]
  left
  exact holALookup_of_distinct_member entries.reverse (offset + n) (ls.get ⟨n, hn⟩)
    ⟨hnodupRev, List.mem_reverse.mpr hmem⟩

/-- Original `extend_multi_props`: adding fresh constraints for a list of closed
types at the fresh unification variables extends the completed substitution and
preserves well-formedness, submap relations, domain size, normalization at each
fresh variable, and the grounded-type check for every mapped variable.  The
source lets `tys`, `targs`, `new_constraints`, `extension` and `s'` are kept in
Lean.  The source outer binder `n` is named `bound` because HOL's inner forall
over `n` shadows it.  The relation qualifier names the `InferState.subst` field
and the standalone map `s`, with the same-module carrier witness
`holFmapAsFiniteSupportRelationWitness_InferState`.  HOL's `EL` is rendered by
`holEl`.  The source bound puts every observed index in range.  The substitution
and walkstar models are equal to HOL's definitions for well-formed
substitutions only.  Outside t_wfs HOL leaves t_unify/t_walkstar unspecified
and Lean makes a choice.  The premises include t_wfs of both substitutions.
Length note: HOL is 83 lines from the Theorem line through QED (659-741). Lean
is 148 lines plus 28 lines of a private lookup helper, 176 including helpers
(about 2.1x), disclosed over 2x. -/
@[hol "cakeml/compiler/inference/proofs/infer_eCompleteScript.sml"
  "extend_multi_props"
  (fmap_as_finite_support_relation := [InferState.subst, s])]
theorem extendMultiProps (st : InferState) (constraints : List (InferT × InferT))
    (s : HolFiniteMapExact Nat InferT) (ts : List SemanticT) (bound : Nat)
    (h : tWfs st.subst ∧ tWfs s ∧ pureAddConstraints st.subst constraints s ∧
      (∀ uv : Nat, uv ∈ s.domain →
        checkT bound (fun _ => False) (tWalkstar s (.uvar uv))) ∧
      (∀ t ∈ ts, checkFreevars bound [] t = true) ∧
      s.domain = {k : Nat | k < st.nextUvar}) :
    let tys := (List.range ts.length).map (fun i => st.nextUvar + i)
    let targs := ts.map unconvertT
    let newConstraints := (tys.map InferT.uvar).zip targs
    let extension := tys.zip targs
    let s' := s.updateListEq extension
    pureAddConstraints s newConstraints s' ∧
    pureAddConstraints st.subst (constraints ++ newConstraints) s' ∧
    tWfs s' ∧
    s.submap s' ∧
    st.subst.submap s' ∧
    s'.domain = {k : Nat | k < st.nextUvar + ts.length} ∧
    (∀ n : Nat, n < ts.length →
      tWalkstar s' (.uvar (st.nextUvar + n)) = holEl n targs) ∧
    ∀ uv : Nat, uv ∈ s'.domain →
      checkT bound (fun _ => False) (tWalkstar s' (.uvar uv)) := by
  rcases h with ⟨hwsSt, hws, hpure, huvs, hcheckTs, hdom⟩
  dsimp only
  set tys : List Nat := (List.range ts.length).map (fun i => st.nextUvar + i) with htys
  set targs : List InferT := ts.map unconvertT with htargs
  set newConstraints : List (InferT × InferT) :=
    (tys.map InferT.uvar).zip targs with hnc
  set extension : List (Nat × InferT) := tys.zip targs with hext
  set s' : HolFiniteMapExact Nat InferT := s.updateListEq extension with hs'
  have hnewPure : pureAddConstraints s newConstraints s' := by
    have hexists := pureAddConstraintsExists s ts st.nextUvar bound ⟨hws, hdom, hcheckTs⟩
    simpa [htys, htargs, hnc, hext, hs'] using hexists
  have hsuccessS := pureAddConstraintsSuccess s newConstraints s' ⟨hws, hnewPure⟩
  have hws' : tWfs s' := hsuccessS.2.2.2
  have hsubSS' : s.submap s' := hsuccessS.1
  have hsuccessSt := pureAddConstraintsSuccess st.subst constraints s ⟨hwsSt, hpure⟩
  have hsubStS' : st.subst.submap s' :=
    HolFiniteMapExact.submap_trans hsuccessSt.1 hsubSS'
  have hcombined : pureAddConstraints st.subst (constraints ++ newConstraints) s' :=
    (pureAddConstraintsAppend st.subst constraints s' newConstraints).mpr
      ⟨s, hpure, hnewPure⟩
  have hlenTys : tys.length = targs.length := by
    rw [htys, htargs]
    simp
  have hdomKeySet : {key : Nat | key ∈ extension.map Prod.fst} =
      {key : Nat | st.nextUvar ≤ key ∧ key < st.nextUvar + ts.length} := by
    have hfst : extension.map Prod.fst = tys := by
      rw [hext]
      exact List.map_fst_zip (Nat.le_of_eq hlenTys)
    rw [hfst]
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hk
      rw [htys] at hk
      simp only [List.mem_map, List.mem_range] at hk
      rcases hk with ⟨i, hi, hik⟩
      exact ⟨by omega, by omega⟩
    · intro hk
      rcases hk with ⟨hle, hlt⟩
      rw [htys]
      simp only [List.mem_map, List.mem_range]
      refine ⟨k - st.nextUvar, ?_, ?_⟩
      · omega
      · omega
  have hdomS' : s'.domain = {k : Nat | k < st.nextUvar + ts.length} := by
    have hdomDom : s.dom = {k : Nat | k < st.nextUvar} := by
      simpa [HolFiniteMapExact.dom, HolFiniteMapExact.domain] using hdom
    rw [hs']
    change (s.updateListEq extension).dom =
      {k : Nat | k < st.nextUvar + ts.length}
    rw [dom_updateListEq, hdomDom, hdomKeySet]
    ext k
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  have hcheckTarg : ∀ i, i < ts.length →
      checkT bound (fun _ => False) (holEl i targs) := by
    intro i hi
    have hiT : i < targs.length := by
      rw [htargs]
      simpa using hi
    rw [holEl_eq_getElem i targs hiT]
    simp only [htargs, List.getElem_map]
    exact checkFreevarsToCheckT bound (ts.get ⟨i, hi⟩) ()
      (hcheckTs _ (List.getElem_mem hi))
  have hlookFresh : ∀ i, i < ts.length →
      s'.lookup (st.nextUvar + i) = some (holEl i targs) := by
    intro i hi
    have hiT : i < targs.length := by
      rw [htargs]
      simpa using hi
    have htysEq : tys = (List.range targs.length).map
        (fun j => st.nextUvar + j) := by
      rw [htys, htargs]
      simp
    have hlook := lookup_updateListEq_zip_range s targs st.nextUvar i hiT
    have h' : s'.lookup (st.nextUvar + i) = some (targs.get ⟨i, hiT⟩) := by
      simpa [hs', hext, htysEq] using hlook
    simpa [holEl_eq_getElem i targs hiT] using h'
  have hwalkFresh : ∀ i : Nat, i < ts.length →
      tWalkstar s' (.uvar (st.nextUvar + i)) = holEl i targs := by
    intro i hi
    have hiT : i < targs.length := by
      rw [htargs]
      simpa using hi
    have hlook := hlookFresh i hi
    have hvalCheck := hcheckTarg i hi
    rw [walkstarEqn s' hws' (.uvar (st.nextUvar + i)), tWalkEqn.1,
      tVwalkEq s' hws' (st.nextUvar + i), hlook]
    cases hv : holEl i targs with
    | uvar v =>
      rw [hv] at hvalCheck
      simp only [checkT_uvar] at hvalCheck
    | varDb k =>
      dsimp only
    | app ts' tc =>
      rw [hv] at hvalCheck
      dsimp only
      congr 1
      apply (map_eq_id (tWalkstar s') ts').mpr
      intro a ha
      have hlist := (checkT_app bound tc (fun _ => False) ts').mp hvalCheck
      have haCheck := (checkTListForall bound (fun _ => False) ts').mp hlist a ha
      exact tWalkstarNoVars bound a s' ⟨hws', haCheck⟩
  have hlast : ∀ uv : Nat, uv ∈ s'.domain →
      checkT bound (fun _ => False) (tWalkstar s' (.uvar uv)) := by
    intro uv huv
    by_cases hmemS : uv ∈ s.domain
    · have hrep := submapTWalkstarReplace s' s bound (.uvar uv)
        ⟨hws', hsubSS', huvs uv hmemS⟩
      rw [← hrep]
      exact huvs uv hmemS
    · have hmem := huv
      rw [hdomS'] at hmem
      simp only [Set.mem_ofPred_eq] at hmem
      have hge : st.nextUvar ≤ uv := by
        by_contra hge
        have hlt : uv < st.nextUvar := by omega
        have hmemDom : uv ∈ s.domain := by
          rw [hdom]
          exact hlt
        exact hmemS hmemDom
      have hidx : uv - st.nextUvar < ts.length := by omega
      have hsum : st.nextUvar + (uv - st.nextUvar) = uv := by omega
      rw [← hsum, hwalkFresh (uv - st.nextUvar) hidx]
      exact hcheckTarg (uv - st.nextUvar) hidx
  exact ⟨hnewPure, hcombined, hws', hsubSS', hsubStS', hdomS', hwalkFresh, hlast⟩

end Flapjack.Compiler.Inference.InferEComplete
