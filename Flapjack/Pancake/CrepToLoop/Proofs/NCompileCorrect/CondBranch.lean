module

public import Flapjack.Pancake.CrepToLoop.Proofs.CompExpPreservesEval
public import Flapjack.Pancake.CrepToLoop.Proofs.NCompileCorrect.Property
public import Flapjack.Pancake.Semantics.LoopProps.CompSyntaxOkLemmas

@[expose] public section

/-!
# crep_to_loop: semantics of the compiled conditional branch

`compileHOLExact` compiles the conditions of `If` and `While` with
`condBranchBaseHOLExact`, which branches on a comparison directly
(`condTestCmpHOLExact`) instead of materialising it as 0/1 and comparing that with
zero as HOL's `compile_def` does (`condTestDefaultHOLExact`). This module proves what
the `If` and `While` cases of `ncompile_correct` need: `condBranch_eval`. Flapjack
infrastructure; no HOL originals.
-/

namespace Flapjack

open Pancake.CrepToLoop.Proofs.NCompileCorrect

/-- The `locals_rel_def` / `domain_inter` step of HOL's While case: the
locals relation survives intersection with the live set. This helper has no
standalone HOL declaration. -/
theorem locals_rel_inter {width : Nat} [NeZero width] (ctxt : CrepToLoopContextExact)
    (l : NumSet) (sl : HolFiniteMapExact Nat (HolWordLab width)) (tl : Spt (WordLocW width))
    (h : crepToLoopLocalsRelExact ctxt l sl tl) :
    crepToLoopLocalsRelExact ctxt l sl (sptInter tl l) := by
  refine ⟨h.1, h.2.1, fun k hk => ?_, fun vn val hval => ?_⟩
  · have hk' : (sptLookup k l).isSome := hk
    show (sptLookup k (sptInter tl l)).isSome
    rw [sptLookup_sptInter, ite_eq_left hk']
    exact h.2.2.1 k hk
  · obtain ⟨n, hn1, hn2, hn3⟩ := h.2.2.2 vn val hval
    have hnl : (sptLookup n l).isSome := hn2
    refine ⟨n, hn1, hn2, ?_⟩
    show sptLookup n (sptInter tl l) = _
    rw [sptLookup_sptInter, ite_eq_left hnl]
    exact hn3


section CondBranch

variable {width : Nat} [NeZero width] {σ : Type}

/-- `cut_res live` applied `n` times: the exits of `n` nested conditionals. -/
def cutResN (l : NumSet) :
    Nat → Option (LoopSemStateFiniteExact.LoopResultExact width) × LoopSemStateFiniteExact width σ →
      Option (LoopSemStateFiniteExact.LoopResultExact width) × LoopSemStateFiniteExact width σ
  | 0, x => x
  | n + 1, x => LoopSemStateFiniteExact.cutRes l (cutResN l n x)

theorem cutResN_add (l : NumSet) (m n : Nat)
    (x : Option (LoopSemStateFiniteExact.LoopResultExact width) × LoopSemStateFiniteExact width σ) :
    cutResN l m (cutResN l n x) = cutResN l (m + n) x := by
  induction m with
  | zero => simp [cutResN]
  | succ m ih => rw [Nat.succ_add]; simp only [cutResN, ih]

theorem cutResN_some (l : NumSet) (n : Nat) (r : LoopSemStateFiniteExact.LoopResultExact width)
    (s : LoopSemStateFiniteExact width σ) :
    cutResN l n (some r, s) = (some r, s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cutResN, ih, LoopSemStateFiniteExact.cutRes]

/-- The locals after `n` exits of conditionals. -/
def interN {α : Type} (l : NumSet) : Nat → Spt α → Spt α
  | 0, t => t
  | n + 1, t => sptInter (interN l n t) l

theorem locals_rel_interN (ctxt : CrepToLoopContextExact) (l : NumSet)
    (sl : HolFiniteMapExact Nat (HolWordLab width)) (tl : Spt (WordLocW width)) (n : Nat)
    (h : crepToLoopLocalsRelExact ctxt l sl tl) :
    crepToLoopLocalsRelExact ctxt l sl (interN l n tl) := by
  induction n with
  | zero => exact h
  | succ n ih => exact locals_rel_inter ctxt l sl _ ih

/-- `n` exits of conditionals from a `none` result, given `n` spare ticks. -/
theorem cutResN_none (ctxt : CrepToLoopContextExact) (l : NumSet)
    (sl : HolFiniteMapExact Nat (HolWordLab width))
    (t1 : LoopSemStateFiniteExact width σ)
    (h : crepToLoopLocalsRelExact ctxt l sl t1.locals) (n k : Nat) :
    cutResN l n (none, { t1 with clock := t1.clock + (n + k) }) =
      (none, { t1 with locals := interN l n t1.locals, clock := t1.clock + k }) := by
  induction n generalizing k with
  | zero => simp [cutResN, interN]
  | succ n ih =>
    have hk : t1.clock + (n + 1 + k) = t1.clock + (n + (k + 1)) := by omega
    simp only [cutResN, hk, ih (k + 1)]
    rw [LoopSemStateFiniteExact.cutRes]
    simp only
    rw [LoopSemStateFiniteExact.cutState_of_subset l
      { t1 with locals := interN l n t1.locals, clock := t1.clock + (k + 1) }
      (locals_rel_interN ctxt l sl _ n h).2.2.1]
    simp [LoopSemStateFiniteExact.decClock, interN]

/-- `locals_rel ctxt l` survives the write of a temporary above `vmax` into locals
related at a larger live set. -/
theorem locals_rel_insert_tmp (ctxt : CrepToLoopContextExact) (l nl : NumSet)
    (sl : HolFiniteMapExact Nat (HolWordLab width)) (tl tl' : Spt (WordLocW width))
    (hl : crepToLoopLocalsRelExact ctxt l sl tl)
    (h1l : crepToLoopLocalsRelExact ctxt nl sl tl')
    (hsub : ∀ k, sptDomain l k → sptDomain nl k) (tmp : Nat) (htmp : ctxt.vmax < tmp)
    (x : WordLocW width) :
    crepToLoopLocalsRelExact ctxt l sl (sptInsert tmp x tl') := by
  refine ⟨h1l.1, h1l.2.1, fun k hk => ?_, fun vn val hval => ?_⟩
  · exact (sptMem_sptInsert k tmp _ _).mpr (Or.inr (h1l.2.2.1 k (hsub k hk)))
  · obtain ⟨n, hn1, hn2, _⟩ := hl.2.2.2 vn val hval
    obtain ⟨n', hn1', _, hn3'⟩ := h1l.2.2.2 vn val hval
    have hnn : n' = n := Option.some.inj (hn1'.symm.trans hn1)
    subst hnn
    have hle := h1l.2.1 vn n' hn1'
    refine ⟨n', hn1', hn2, ?_⟩
    rw [sptLookup_sptInsert, ite_eq_right (by omega)]
    exact hn3'

theorem eval_setVar_above (st : LoopSemStateFiniteExact width σ) (e : HolLoopExp width)
    (n : Nat) (x : WordLocW width) (h : ∀ k, k ∈ holLoopLocalsTouched e → k < n) :
    LoopSemStateFiniteExact.eval (LoopSemStateFiniteExact.setVar n x st) e =
      LoopSemStateFiniteExact.eval st e := by
  apply LoopSemStateFiniteExact.locals_touched_eq_eval_eq st e
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun k hk => ?_⟩
  have := h k hk
  simp only [LoopSemStateFiniteExact.setVar, sptLookup_sptInsert]
  rw [ite_eq_right (by omega)]

theorem evaluate_assign_some (n : Nat) (e : HolLoopExp width)
    (s : LoopSemStateFiniteExact width σ) (x : WordLocW width)
    (h : LoopSemStateFiniteExact.eval s e = some x) :
    LoopSemStateFiniteExact.evaluate (.assign n e) s =
      (none, LoopSemStateFiniteExact.setVar n x s) := by
  simp [LoopSemStateFiniteExact.evaluate, h]

theorem evaluate_nested_seq_cons_none (p : HolLoopProg width) (ps : List (HolLoopProg width))
    (s s1 : LoopSemStateFiniteExact width σ)
    (h : LoopSemStateFiniteExact.evaluate p s = (none, s1)) :
    LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL (p :: ps)) s =
      LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL ps) s1 := by
  simp only [loopNestedSeqHOL, LoopSemStateFiniteExact.evaluate_seq, h]

theorem evaluate_nested_seq_nil (s : LoopSemStateFiniteExact width σ) :
    LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL ([] : List (HolLoopProg width))) s =
      (none, s) := by
  simp [loopNestedSeqHOL, LoopSemStateFiniteExact.evaluate]

theorem evaluate_nested_seq_singleton (p : HolLoopProg width)
    (s : LoopSemStateFiniteExact width σ) :
    LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL [p]) s =
      match LoopSemStateFiniteExact.evaluate p s with
      | (none, s1) => (none, s1)
      | (res, s1) => (res, s1) := by
  simp only [loopNestedSeqHOL, LoopSemStateFiniteExact.evaluate_seq]
  split <;> rename_i h <;> simp [h, LoopSemStateFiniteExact.evaluate]

/-- One conditional on a test whose operands are words. -/
theorem evaluate_ite_words (op : Cmp) (tmp : Nat) (ri : RegImm (BitVec width))
    (p1 p2 : HolLoopProg width) (l : NumSet) (s : LoopSemStateFiniteExact width σ)
    (a b : BitVec width) (h1 : sptLookup tmp s.locals = some (.word a))
    (h2 : LoopSemStateFiniteExact.getVarImm ri s = some (.word b)) :
    LoopSemStateFiniteExact.evaluate (.ite op tmp ri p1 p2 l) s =
      LoopSemStateFiniteExact.cutRes l (LoopSemStateFiniteExact.evaluate
        (if Compiler.Encoders.Asm.wordCmpHOL op a b = true then p1 else p2) s) := by
  rw [LoopSemStateFiniteExact.evaluate]
  simp only [h1, h2]
  split <;> rfl

/-- What the code of a test establishes: it runs to a state `st` related to the
source state as before, in which the test's operands are words whose comparison
is the truth of the condition's value `w`. -/
def CondTestOk (ctxt : CrepToLoopContextExact) (l : NumSet) (v : CrepSemHOLState width σ)
    (w : BitVec width) (t : LoopSemStateFiniteExact width σ)
    (test : List (HolLoopProg width) × Cmp × Nat × RegImm (BitVec width)) : Prop :=
  ∃ (ck : Nat) (st : LoopSemStateFiniteExact width σ) (a b : BitVec width),
    LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL test.1)
        { t with clock := t.clock + ck } = (none, st) ∧
    sptLookup test.2.2.1 st.locals = some (.word a) ∧
    LoopSemStateFiniteExact.getVarImm test.2.2.2 st = some (.word b) ∧
    Compiler.Encoders.Asm.wordCmpHOL test.2.1 a b = decide (w ≠ 0) ∧
    crepToLoopStateRelExact v st ∧
    crepToLoopMemRelHOLExact v.memory st.memory v.memaddrs ∧
    crepToLoopGlobalsRelHOLExact v.globals st.globals ∧
    crepToLoopCodeRelExact ctxt v.code st.code ∧
    crepToLoopLocalsRelExact ctxt l v.locals st.locals

theorem condTestDefault_ok (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    CondTestOk ctxt l v w t (condTestDefaultHOLExact ctxt l e) := by
  rcases hC : compileExpHOLExact ctxt (ctxt.vmax + 1) l e with ⟨np, le, tmp, nl⟩
  obtain ⟨ck, st, h1, h1v, h1s, h1m, h1g, h1c, h1l⟩ :=
    crepToLoop_comp_exp_preserves_eval v e (.word w) t ctxt (ctxt.vmax + 1) l np le tmp nl
      ⟨hev, hs, hm, hg, hc, hl, hC, Nat.lt_succ_self _⟩
  obtain ⟨hokA, htA, hlA⟩ := compile_exp_out_rel ctxt (ctxt.vmax + 1) l e np le tmp nl hC
  have hlnl : ∀ k, sptDomain l k → sptDomain nl k :=
    fun k hk => hlA ▸ cut_sets_union_domain_subset _ l hokA k hk
  have htmp : ctxt.vmax < tmp := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) htA
  simp only [condTestDefaultHOLExact, hC, CondTestOk]
  refine ⟨ck, LoopSemStateFiniteExact.setVar tmp (.word w) st, w, 0, ?_, ?_, rfl, ?_,
    h1s, h1m, h1g, h1c,
    locals_rel_insert_tmp ctxt l nl v.locals t.locals st.locals hl h1l hlnl tmp htmp _⟩
  · rw [LoopSemStateFiniteExact.evaluate_nested_seq_append_none np _ _ _ h1,
      evaluate_nested_seq_singleton,
      evaluate_assign_some tmp le st (.word w) (by simpa [wlabWlocExact] using h1v)]
  · simp [LoopSemStateFiniteExact.setVar, sptLookup_sptInsert]
  · simp only [Compiler.Encoders.Asm.wordCmpHOL]
    by_cases hw : w = 0
    · subst hw; simp
    · have hb : (w == 0) = false := by simpa using hw
      rw [hb]
      exact (decide_eq_true (show w ≠ 0 from hw)).symm

theorem wordCmpResultHOL_ne_zero (op : Cmp) (w1 w2 : BitVec width) :
    Compiler.Encoders.Asm.wordCmpHOL op w1 w2 =
      decide (Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 ≠ 0) := by
  unfold Compiler.Encoders.Asm.wordCmpResultHOL
  cases Compiler.Encoders.Asm.wordCmpHOL op w1 w2
  · simp
  · simpa using NeZero.ne width

theorem condTestCmp_ok (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (op : Cmp) (e1 e2 : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ)
    (hev : evalCrepSemHOLExp v (.cmp op e1 e2) = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    CondTestOk ctxt l v w t (condTestCmpHOLExact ctxt l op e1 e2) := by
  have hv : ctxt.vmax < ctxt.vmax + 1 := Nat.lt_succ_self _
  cases he1 : evalCrepSemHOLExp v e1 with
  | none => simp [evalCrepSemHOLExp, he1] at hev
  | some a1 =>
  cases a1 with
  | word w1 =>
  cases he2 : evalCrepSemHOLExp v e2 with
  | none => simp [evalCrepSemHOLExp, he1, he2] at hev
  | some a2 =>
  cases a2 with
  | word w2 =>
  have hvx : w = Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 := by
    simp [evalCrepSemHOLExp, he1, he2] at hev; exact hev.symm
  subst hvx
  rcases hA : compileExpHOLExact ctxt (ctxt.vmax + 1) l e1 with ⟨c1, lv, n1, l1⟩
  rcases hB : compileExpHOLExact ctxt n1 l1 e2 with ⟨c2, rv, n2, l2⟩
  obtain ⟨hokA, htA, hlA⟩ := compile_exp_out_rel ctxt (ctxt.vmax + 1) l e1 c1 lv n1 l1 hA
  obtain ⟨hokB, htB, hlB⟩ := compile_exp_out_rel ctxt n1 l1 e2 c2 rv n2 l2 hB
  obtain ⟨ck1, st1, h1, h1v, h1s, h1m, h1g, h1c, h1l⟩ :=
    crepToLoop_comp_exp_preserves_eval v e1 (.word w1) t ctxt (ctxt.vmax + 1) l c1 lv n1 l1
      ⟨he1, hs, hm, hg, hc, hl, hA, hv⟩
  obtain ⟨ck2, st2, h2, h2v, h2s, h2m, h2g, h2c, h2l⟩ :=
    crepToLoop_comp_exp_preserves_eval v e2 (.word w2) st1 ctxt n1 l1 c2 rv n2 l2
      ⟨he2, h1s, h1m, h1g, h1c, h1l, hB, Nat.lt_of_lt_of_le hv htA⟩
  have h1ck : LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL c1)
      { t with clock := t.clock + (ck1 + ck2) } =
        (none, { st1 with clock := st1.clock + ck2 }) := by
    have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ ck2 h1 (by simp)
    simpa [Nat.add_assoc] using this
  have hlv : LoopSemStateFiniteExact.eval st2 lv = some (.word w1) := by
    refine LoopSemStateFiniteExact.nested_seq_pure_evaluation c1 c2 t st2 st1 l n1 lv
      (.word w1) ck1 ck2 ⟨by rw [Nat.add_comm]; exact h1, by rw [Nat.add_comm]; exact h2,
        hokA, hlA ▸ hokB, ?_, ?_, ?_, by simpa [wlabWlocExact] using h1v⟩
    · intro n hn
      exact (comp_exp_assigned_vars_tmp_bound ctxt (ctxt.vmax + 1) l e1 c1 lv n1 l1 n ⟨hA, hn⟩).2
    · intro n hn
      exact (comp_exp_assigned_vars_tmp_bound ctxt n1 l1 e2 c2 rv n2 l2 n ⟨hB, hn⟩).1
    · intro n hn
      have := compile_exp_le_tmp_domain ctxt (ctxt.vmax + 1) l e1 c1 lv n1 l1 n
        ⟨hl.2.1, hA, hv, fun k hk => ?_, hn⟩
      · exact ⟨this.1, hlA ▸ this.2⟩
      · obtain ⟨w, hw⟩ := crepEval_some_var_cexp_local_lookup v e1 _ k ⟨he1, hk⟩
        obtain ⟨m, hm1, hm2, _⟩ := hl.2.2.2 k w hw
        exact ⟨m, hm1, hm2⟩
  have hrvt : ∀ k, k ∈ holLoopLocalsTouched rv → k < n2 + 1 := by
    intro k hk
    have := (compile_exp_le_tmp_domain ctxt n1 l1 e2 c2 rv n2 l2 k
      ⟨h1l.2.1, hB, Nat.lt_of_lt_of_le hv htA, fun x hx => by
        obtain ⟨w, hw⟩ := crepEval_some_var_cexp_local_lookup v e2 _ x ⟨he2, hx⟩
        obtain ⟨m, hm1, hm2, _⟩ := h1l.2.2.2 x w hw
        exact ⟨m, hm1, hm2⟩, hk⟩).1
    omega
  have hvm : ctxt.vmax < n1 := Nat.lt_of_lt_of_le hv htA
  have hvm2 : ctxt.vmax < n2 := Nat.lt_of_lt_of_le hvm htB
  have hll1 : ∀ k, sptDomain l k → sptDomain l1 k :=
    fun k hk => hlA ▸ cut_sets_union_domain_subset _ l hokA k hk
  have hl1l2 : ∀ k, sptDomain l1 k → sptDomain l2 k :=
    fun k hk => hlB ▸ cut_sets_union_domain_subset _ l1 hokB k hk
  have hrv : LoopSemStateFiniteExact.eval st2 rv = some (.word w2) := by
    simpa [wlabWlocExact] using h2v
  let s2 := LoopSemStateFiniteExact.setVar (n2 + 1) (.word w1) st2
  let s3 := LoopSemStateFiniteExact.setVar (n2 + 2) (.word w2) s2
  have hrv' : LoopSemStateFiniteExact.eval s2 rv = some (.word w2) := by
    rw [eval_setVar_above _ rv (n2 + 1) _ hrvt]; exact hrv
  have hloc2 : crepToLoopLocalsRelExact ctxt l v.locals s2.locals :=
    locals_rel_insert_tmp ctxt l l2 v.locals t.locals st2.locals hl h2l
      (fun k hk => hl1l2 k (hll1 k hk)) (n2 + 1) (by omega) _
  have hloc3 : crepToLoopLocalsRelExact ctxt l v.locals s3.locals :=
    locals_rel_insert_tmp ctxt l l v.locals t.locals s2.locals hl hloc2
      (fun k hk => hk) (n2 + 2) (by omega) _
  simp only [condTestCmpHOLExact, hA, hB, CondTestOk]
  refine ⟨ck1 + ck2, s3, w1, w2, ?_, ?_, ?_, wordCmpResultHOL_ne_zero op w1 w2,
    h2s, h2m, h2g, h2c, hloc3⟩
  · rw [List.append_assoc,
      LoopSemStateFiniteExact.evaluate_nested_seq_append_none c1 _ _ _ h1ck,
      LoopSemStateFiniteExact.evaluate_nested_seq_append_none c2 _ _ _ h2,
      evaluate_nested_seq_cons_none _ _ _ _ (evaluate_assign_some (n2 + 1) lv st2 _ hlv),
      evaluate_nested_seq_singleton,
      evaluate_assign_some (n2 + 2) rv _ _ hrv']
  · simp [s3, s2, LoopSemStateFiniteExact.setVar, sptLookup_sptInsert]
  · cases rv with
    | const value =>
      simp only [LoopSemStateFiniteExact.eval] at hrv
      simpa [LoopSemStateFiniteExact.getVarImm] using hrv
    | _ => simp [s3, LoopSemStateFiniteExact.getVarImm, LoopSemStateFiniteExact.setVar,
        sptLookup_sptInsert]

theorem condTestPlain_ok (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    CondTestOk ctxt l v w t (condTestPlainHOLExact ctxt l e) := by
  unfold condTestPlainHOLExact
  split
  · exact condTestCmp_ok ctxt l v _ _ _ w t hev hs hm hg hc hl
  · exact condTestDefault_ok ctxt l v _ w t hev hs hm hg hc hl

/-- The operands of a binary `&` or `|` that has a value have values. -/
theorem eval_op2 (v : CrepSemHOLState width σ) (op : BinOp) (c1 c2 : CrepExpHOL width)
    (w : BitVec width) (hev : evalCrepSemHOLExp v (.op op [c1, c2]) = some (.word w)) :
    ∃ w1 w2, evalCrepSemHOLExp v c1 = some (.word w1) ∧
      evalCrepSemHOLExp v c2 = some (.word w2) ∧ wordOpHOL op [w1, w2] = some w := by
  cases he1 : evalCrepSemHOLExp v c1 with
  | none => simp [evalCrepSemHOLExp, he1] at hev
  | some a1 =>
  cases a1 with
  | word w1 =>
  cases he2 : evalCrepSemHOLExp v c2 with
  | none => simp [evalCrepSemHOLExp, he1, he2] at hev
  | some a2 =>
  cases a2 with
  | word w2 =>
  refine ⟨w1, w2, rfl, rfl, ?_⟩
  simp [evalCrepSemHOLExp, he1, he2] at hev
  exact hev

/-- The operands of a comparison that has a value have values. -/
theorem eval_cmp2 (v : CrepSemHOLState width σ) (op : Cmp) (e1 e2 : CrepExpHOL width)
    (w : BitVec width) (hev : evalCrepSemHOLExp v (.cmp op e1 e2) = some (.word w)) :
    ∃ w1 w2, evalCrepSemHOLExp v e1 = some (.word w1) ∧
      evalCrepSemHOLExp v e2 = some (.word w2) ∧
      w = Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 := by
  cases he1 : evalCrepSemHOLExp v e1 with
  | none => simp [evalCrepSemHOLExp, he1] at hev
  | some a1 =>
  cases a1 with
  | word w1 =>
  cases he2 : evalCrepSemHOLExp v e2 with
  | none => simp [evalCrepSemHOLExp, he1, he2] at hev
  | some a2 =>
  cases a2 with
  | word w2 =>
  refine ⟨w1, w2, rfl, rfl, ?_⟩
  simp [evalCrepSemHOLExp, he1, he2] at hev
  exact hev.symm

theorem and_const_eval (v : CrepSemHOLState width σ) (x : CrepExpHOL width)
    (c w : BitVec width)
    (hev : evalCrepSemHOLExp v (.op .and [x, .const c]) = some (.word w)) :
    ∃ a, evalCrepSemHOLExp v x = some (.word a) ∧ w = a &&& c := by
  obtain ⟨w1, w2, h1, h2, hw⟩ := eval_op2 v .and x (.const c) w hev
  have h2' : c = w2 := by simpa [evalCrepSemHOLExp] using h2
  subst h2'
  refine ⟨w1, h1, ?_⟩
  simp [wordOpHOL, wordOp] at hw
  rw [← hw]
  show w1 &&& (c &&& BitVec.allOnes width) = _
  simp

/-- A bit-test pattern is sound: the machine test on the value and the mask is the
truth of the condition. -/
theorem condBitPattern_sound (v : CrepSemHOLState width σ) (e : CrepExpHOL width)
    (w : BitVec width) (op : Cmp) (x : CrepExpHOL width) (c : BitVec width)
    (hp : condBitPattern e = some (op, x, c))
    (hev : evalCrepSemHOLExp v e = some (.word w)) :
    ∃ a, evalCrepSemHOLExp v x = some (.word a) ∧
      Compiler.Encoders.Asm.wordCmpHOL op a c = decide (w ≠ 0) := by
  rcases condBitPattern_shape e op x c hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨wi, w0, hi, h0, rfl⟩ := eval_cmp2 v .equal _ _ w hev
    have h0' : 0 = w0 := by simpa [evalCrepSemHOLExp] using h0
    subst h0'
    obtain ⟨a, ha, rfl⟩ := and_const_eval v x c wi hi
    refine ⟨a, ha, ?_⟩
    rw [← wordCmpResultHOL_ne_zero]
    rfl
  · obtain ⟨wi, w0, hi, h0, rfl⟩ := eval_cmp2 v .notEqual _ _ w hev
    have h0' : 0 = w0 := by simpa [evalCrepSemHOLExp] using h0
    subst h0'
    obtain ⟨a, ha, rfl⟩ := and_const_eval v x c wi hi
    refine ⟨a, ha, ?_⟩
    rw [← wordCmpResultHOL_ne_zero]
    rfl
  · obtain ⟨a, ha, rfl⟩ := and_const_eval v x c w hev
    refine ⟨a, ha, ?_⟩
    show ((a &&& c) != 0) = decide (a &&& c ≠ 0)
    by_cases h : a &&& c = 0
    · simp [h]
    · have hb : ((a &&& c) != 0) = true := bne_iff_ne.mpr h
      exact hb.trans (decide_eq_true (show a &&& c ≠ 0 from h)).symm

theorem and_one_eq_zero_iff {w : Nat} (y : BitVec w) :
    (y &&& 1#w = 0#w) ↔ y.getLsbD 0 = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.getLsbD 0) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, BitVec.getLsbD_zero] at this
    by_cases hw : 0 < w
    · simpa [hw] using this
    · have : w = 0 := by omega
      subst this; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    by_cases h0 : i = 0
    · subst h0; simp [h]
    · simp [h0]

theorem and_shl_eq_zero_iff {w : Nat} (x : BitVec w) (k : Nat) :
    (x &&& (1#w <<< k) = 0#w) ↔ x.getLsbD k = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.getLsbD k) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
      BitVec.getLsbD_zero] at this
    by_cases hk : k < w
    · by_cases hx : x.getLsbD k = true
      · exfalso
        simp [hx, hk] at this <;> omega
      · simpa using hx
    · exact BitVec.getLsbD_of_ge x k (by omega)
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one,
      BitVec.getLsbD_zero]
    by_cases hik : i = k
    · subst hik; simp [h]
    · simp; intro _ _ _ h2; omega

theorem test_shift {w : Nat} (x : BitVec w) (k : Nat) :
    ((x >>> k) &&& 1#w = 0#w) ↔ (x &&& (1#w <<< k) = 0#w) := by
  rw [and_one_eq_zero_iff, and_shl_eq_zero_iff, BitVec.getLsbD_ushiftRight]
  simp

/-- The value and mask after `crepBitShift` give the same test. -/
theorem crepBitShift_sound (v : CrepSemHOLState width σ) (x : CrepExpHOL width)
    (c a : BitVec width) (op : Cmp) (hop : op = .test ∨ op = .notTest)
    (hx : evalCrepSemHOLExp v x = some (.word a)) :
    ∃ a', evalCrepSemHOLExp v (crepBitShift x c).1 = some (.word a') ∧
      Compiler.Encoders.Asm.wordCmpHOL op a' (crepBitShift x c).2 =
        Compiler.Encoders.Asm.wordCmpHOL op a c := by
  rcases crepBitShift_shape x c _ rfl with h | ⟨y, k, rfl, rfl, h⟩
  · rw [h]; exact ⟨a, hx, rfl⟩
  · rw [h]
    cases hy : evalCrepSemHOLExp v y with
    | none => simp [evalCrepSemHOLExp, hy] at hx
    | some b0 =>
    cases b0 with
    | word b =>
    have ha : a = b >>> k.toNat := by
      simp [evalCrepSemHOLExp, hy, wordShiftHOL] at hx
      exact hx.2.symm
    subst ha
    have hbeq : (((b >>> k.toNat) &&& 1) == 0) = ((b &&& ((1 : BitVec width) <<< k.toNat)) == 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact test_shift b k.toNat
    refine ⟨b, rfl, ?_⟩
    rcases hop with rfl | rfl
    · exact hbeq.symm
    · exact congrArg (fun z => !z) hbeq.symm

/-- The default test code leaves the value of the condition in its temporary. -/
theorem condTestDefault_run (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    ∃ (ck : Nat) (st : LoopSemStateFiniteExact width σ),
      LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL (condTestDefaultHOLExact ctxt l e).1)
          { t with clock := t.clock + ck } = (none, st) ∧
      sptLookup (condTestDefaultHOLExact ctxt l e).2.2.1 st.locals = some (.word w) ∧
      crepToLoopStateRelExact v st ∧
      crepToLoopMemRelHOLExact v.memory st.memory v.memaddrs ∧
      crepToLoopGlobalsRelHOLExact v.globals st.globals ∧
      crepToLoopCodeRelExact ctxt v.code st.code ∧
      crepToLoopLocalsRelExact ctxt l v.locals st.locals := by
  rcases hC : compileExpHOLExact ctxt (ctxt.vmax + 1) l e with ⟨np, le, tmp, nl⟩
  obtain ⟨ck, st, h1, h1v, h1s, h1m, h1g, h1c, h1l⟩ :=
    crepToLoop_comp_exp_preserves_eval v e (.word w) t ctxt (ctxt.vmax + 1) l np le tmp nl
      ⟨hev, hs, hm, hg, hc, hl, hC, Nat.lt_succ_self _⟩
  obtain ⟨hokA, htA, hlA⟩ := compile_exp_out_rel ctxt (ctxt.vmax + 1) l e np le tmp nl hC
  have hlnl : ∀ k, sptDomain l k → sptDomain nl k :=
    fun k hk => hlA ▸ cut_sets_union_domain_subset _ l hokA k hk
  have htmp : ctxt.vmax < tmp := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) htA
  simp only [condTestDefaultHOLExact, hC]
  refine ⟨ck, LoopSemStateFiniteExact.setVar tmp (.word w) st, ?_, ?_,
    h1s, h1m, h1g, h1c,
    locals_rel_insert_tmp ctxt l nl v.locals t.locals st.locals hl h1l hlnl tmp htmp _⟩
  · rw [LoopSemStateFiniteExact.evaluate_nested_seq_append_none np _ _ _ h1,
      evaluate_nested_seq_singleton,
      evaluate_assign_some tmp le st (.word w) (by simpa [wlabWlocExact] using h1v)]
  · simp [LoopSemStateFiniteExact.setVar, sptLookup_sptInsert]

theorem condTest_ok (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    CondTestOk ctxt l v w t (condTestHOLExact ctxt l e) := by
  unfold condTestHOLExact
  split
  · rename_i op x c hp
    dsimp only
    split
    · exact condTestPlain_ok ctxt l v e w t hev hs hm hg hc hl
    · obtain ⟨a, hx, hcmp⟩ := condBitPattern_sound v e w op x c hp hev
      have hop : op = .test ∨ op = .notTest := by
        rcases condBitPattern_shape e op x c hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      obtain ⟨a', hx', hcmp'⟩ := crepBitShift_sound v x c a op hop hx
      obtain ⟨ck, st, h1, ha, r1, r2, r3, r4, r5⟩ :=
        condTestDefault_run ctxt l v (crepBitShift x c).1 a' t hx' hs hm hg hc hl
      exact ⟨ck, st, a', (crepBitShift x c).2, h1, ha, rfl, hcmp'.trans hcmp,
        r1, r2, r3, r4, r5⟩
  · exact condTestPlain_ok ctxt l v e w t hev hs hm hg hc hl

/-- The compiled branch on a condition of value `w`: after `ck` ticks for the test it
runs the chosen program from a state `st` that is related to the source state as the
start state was, and then leaves `n` conditionals. -/
theorem condBranchBase_eval (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ) (p1 p2 : HolLoopProg width)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    ∃ (ck n : Nat) (st : LoopSemStateFiniteExact width σ),
      crepToLoopStateRelExact v st ∧
      crepToLoopMemRelHOLExact v.memory st.memory v.memaddrs ∧
      crepToLoopGlobalsRelHOLExact v.globals st.globals ∧
      crepToLoopCodeRelExact ctxt v.code st.code ∧
      crepToLoopLocalsRelExact ctxt l v.locals st.locals ∧
      ∀ k, LoopSemStateFiniteExact.evaluate (condBranchBaseHOLExact ctxt l e p1 p2)
          { t with clock := t.clock + (ck + k) } =
        cutResN l n (LoopSemStateFiniteExact.evaluate (if w ≠ 0 then p1 else p2)
          { st with clock := st.clock + k }) := by
  obtain ⟨ck, st, a, b, h1, ha, hb, hcmp, h1s, h1m, h1g, h1c, h1l⟩ :=
    condTest_ok ctxt l v e w t hev hs hm hg hc hl
  rcases hT : condTestHOLExact ctxt l e with ⟨code, op, tmp, ri⟩
  rw [hT] at h1 ha hb hcmp
  simp only at h1 ha hb hcmp
  refine ⟨ck, 1, st, h1s, h1m, h1g, h1c, h1l, fun k => ?_⟩
  have h1k : LoopSemStateFiniteExact.evaluate (loopNestedSeqHOL code)
      { t with clock := t.clock + (ck + k) } = (none, { st with clock := st.clock + k }) := by
    have := LoopSemStateFiniteExact.evaluate_add_clock_eq _ _ _ _ k h1 (by simp)
    simpa [Nat.add_assoc] using this
  have hb' : LoopSemStateFiniteExact.getVarImm ri { st with clock := st.clock + k } =
      some (.word b) := by
    cases ri <;> exact hb
  simp only [condBranchBaseHOLExact, hT, cutResN]
  rw [LoopSemStateFiniteExact.evaluate_nested_seq_append_none code _ _ _ h1k,
    evaluate_nested_seq_singleton,
    evaluate_ite_words op tmp ri p1 p2 l { st with clock := st.clock + k } a b ha hb', hcmp]
  by_cases hw : w = 0
  · simp only [hw, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
    split <;> rename_i h <;> exact h.symm ▸ rfl
  · simp only [ne_eq, hw, not_false_eq_true, decide_true, ite_true]
    split <;> rename_i h <;> exact h.symm ▸ rfl

theorem wordCmpResultHOL_bool (op : Cmp) (w1 w2 : BitVec width) :
    Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 = 0 ∨
      Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 = 1 := by
  unfold Compiler.Encoders.Asm.wordCmpResultHOL
  cases Compiler.Encoders.Asm.wordCmpHOL op w1 w2 <;> simp

/-- A 0/1-valued expression evaluates to 0 or 1. -/
theorem crepIsBool_eval (v : CrepSemHOLState width σ) :
    ∀ (n : Nat) (e : CrepExpHOL width) (w : BitVec width), sizeOf e ≤ n →
      crepIsBool e = true → evalCrepSemHOLExp v e = some (.word w) → w = 0 ∨ w = 1 := by
  intro n
  induction n with
  | zero => intro e w hn; cases e <;> simp at hn
  | succ n ih =>
    intro e w hn hb hev
    unfold crepIsBool at hb
    split at hb
    · rename_i op e1 e2
      cases he1 : evalCrepSemHOLExp v e1 with
      | none => simp [evalCrepSemHOLExp, he1] at hev
      | some a1 =>
      cases a1 with
      | word w1 =>
      cases he2 : evalCrepSemHOLExp v e2 with
      | none => simp [evalCrepSemHOLExp, he1, he2] at hev
      | some a2 =>
      cases a2 with
      | word w2 =>
      have hvx : w = Compiler.Encoders.Asm.wordCmpResultHOL op w1 w2 := by
        simp [evalCrepSemHOLExp, he1, he2] at hev; exact hev.symm
      rw [hvx]; exact wordCmpResultHOL_bool op w1 w2
    · rename_i a b
      simp only [Bool.and_eq_true] at hb
      obtain ⟨w1, w2, h1, h2, hw⟩ := eval_op2 v .and a b w hev
      have hs : sizeOf a ≤ n ∧ sizeOf b ≤ n := by simp at hn; omega
      have hw' : w = w1 &&& w2 := by
        simp [wordOpHOL, wordOp] at hw
        rw [← hw]
        show w1 &&& (w2 &&& BitVec.allOnes width) = _
        simp
      rcases ih a w1 hs.1 hb.1 h1 with rfl | rfl <;>
        rcases ih b w2 hs.2 hb.2 h2 with rfl | rfl <;> simp [hw']
    · rename_i a b
      simp only [Bool.and_eq_true] at hb
      obtain ⟨w1, w2, h1, h2, hw⟩ := eval_op2 v .or a b w hev
      have hs : sizeOf a ≤ n ∧ sizeOf b ≤ n := by simp at hn; omega
      have hw' : w = w1 ||| (w2 ||| 0) := by
        simp [wordOpHOL, wordOp] at hw; exact hw.symm
      rcases ih a w1 hs.1 hb.1 h1 with rfl | rfl <;>
        rcases ih b w2 hs.2 hb.2 h2 with rfl | rfl <;> simp [hw']
    · simp at hb

/-- `condBranch_eval`, by induction on a bound for the size of the condition. -/
theorem condBranch_eval_sized (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) :
    ∀ (m : Nat) (e : CrepExpHOL width) (w : BitVec width)
      (t : LoopSemStateFiniteExact width σ) (p1 p2 : HolLoopProg width), sizeOf e ≤ m →
    evalCrepSemHOLExp v e = some (.word w) →
    crepToLoopStateRelExact v t →
    crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs →
    crepToLoopGlobalsRelHOLExact v.globals t.globals →
    crepToLoopCodeRelExact ctxt v.code t.code →
    crepToLoopLocalsRelExact ctxt l v.locals t.locals →
    ∃ (ck n : Nat) (st : LoopSemStateFiniteExact width σ),
      crepToLoopStateRelExact v st ∧
      crepToLoopMemRelHOLExact v.memory st.memory v.memaddrs ∧
      crepToLoopGlobalsRelHOLExact v.globals st.globals ∧
      crepToLoopCodeRelExact ctxt v.code st.code ∧
      crepToLoopLocalsRelExact ctxt l v.locals st.locals ∧
      ∀ k, LoopSemStateFiniteExact.evaluate (condBranchHOLExact ctxt l e p1 p2)
          { t with clock := t.clock + (ck + k) } =
        cutResN l n (LoopSemStateFiniteExact.evaluate (if w ≠ 0 then p1 else p2)
          { st with clock := st.clock + k }) := by
  intro m
  induction m with
  | zero => intro e w t p1 p2 hn; cases e <;> simp at hn
  | succ m ih =>
    intro e w t p1 p2 hn hev hs hm hg hc hl
    rcases condBranchHOLExact_cases ctxt l e p1 p2 with h | ⟨c1, c2, rfl, hb1, hb2, h⟩ |
      ⟨c1, c2, rfl, h⟩
    · rw [h]; exact condBranchBase_eval ctxt l v e w t p1 p2 hev hs hm hg hc hl
    · rw [h]
      have hsz : sizeOf c1 ≤ m ∧ sizeOf c2 ≤ m := by simp at hn; omega
      obtain ⟨w1, w2, he1, he2, hw⟩ := eval_op2 v .and c1 c2 w hev
      have hw' : w = w1 &&& w2 := by
        simp [wordOpHOL, wordOp] at hw
        rw [← hw]
        show w1 &&& (w2 &&& BitVec.allOnes width) = _
        simp
      have hbool1 := crepIsBool_eval v _ c1 w1 (Nat.le_refl _) hb1 he1
      have hbool2 := crepIsBool_eval v _ c2 w2 (Nat.le_refl _) hb2 he2
      obtain ⟨ck1, n1, st1, h1s, h1m, h1g, h1c, h1l, hbr1⟩ :=
        ih c1 w1 t (condBranchHOLExact ctxt l c2 p1 p2) p2 hsz.1 he1 hs hm hg hc hl
      by_cases hw1 : w1 = 0
      · have hw0 : w = 0 := by rw [hw', hw1]; simp
        refine ⟨ck1, n1, st1, h1s, h1m, h1g, h1c, h1l, fun k => ?_⟩
        rw [hbr1 k, hw1, hw0]
        simp
      · have hw11 : w1 = 1 := by rcases hbool1 with h0 | h1; exact absurd h0 hw1; exact h1
        have hiff : (w ≠ 0) ↔ (w2 ≠ 0) := by
          rw [hw', hw11]
          rcases hbool2 with rfl | rfl <;> simp
        obtain ⟨ck2, n2, st2, h2s, h2m, h2g, h2c, h2l, hbr2⟩ :=
          ih c2 w2 st1 p1 p2 hsz.2 he2 h1s h1m h1g h1c h1l
        refine ⟨ck1 + ck2, n1 + n2, st2, h2s, h2m, h2g, h2c, h2l, fun k => ?_⟩
        have e1 := hbr1 (ck2 + k)
        rw [if_pos hw1] at e1
        have e2 := hbr2 k
        have hclk : t.clock + (ck1 + ck2 + k) = t.clock + (ck1 + (ck2 + k)) := by omega
        rw [hclk, e1, e2, cutResN_add]
        by_cases hw2 : w2 = 0
        · rw [if_neg (Classical.not_not.mpr hw2), if_neg (fun h => (hiff.mp h) hw2)]
        · rw [if_pos hw2, if_pos (hiff.mpr hw2)]
    · rw [h]
      have hsz : sizeOf c1 ≤ m ∧ sizeOf c2 ≤ m := by simp at hn; omega
      obtain ⟨w1, w2, he1, he2, hw⟩ := eval_op2 v .or c1 c2 w hev
      have hw' : w = w1 ||| (w2 ||| 0) := by
        simp [wordOpHOL, wordOp] at hw; exact hw.symm
      obtain ⟨ck1, n1, st1, h1s, h1m, h1g, h1c, h1l, hbr1⟩ :=
        ih c1 w1 t p1 (condBranchHOLExact ctxt l c2 p1 p2) hsz.1 he1 hs hm hg hc hl
      by_cases hw1 : w1 = 0
      · have hiff : (w ≠ 0) ↔ (w2 ≠ 0) := by rw [hw', hw1]; simp
        obtain ⟨ck2, n2, st2, h2s, h2m, h2g, h2c, h2l, hbr2⟩ :=
          ih c2 w2 st1 p1 p2 hsz.2 he2 h1s h1m h1g h1c h1l
        refine ⟨ck1 + ck2, n1 + n2, st2, h2s, h2m, h2g, h2c, h2l, fun k => ?_⟩
        have e1 := hbr1 (ck2 + k)
        rw [if_neg (Classical.not_not.mpr hw1)] at e1
        have e2 := hbr2 k
        have hclk : t.clock + (ck1 + ck2 + k) = t.clock + (ck1 + (ck2 + k)) := by omega
        rw [hclk, e1, e2, cutResN_add]
        by_cases hw2 : w2 = 0
        · rw [if_neg (Classical.not_not.mpr hw2), if_neg (fun h => (hiff.mp h) hw2)]
        · rw [if_pos hw2, if_pos (hiff.mpr hw2)]
      · have hwn : w ≠ 0 := by
          rw [hw']
          intro h0
          exact hw1 (BitVec.or_eq_zero_iff.mp h0).1
        refine ⟨ck1, n1, st1, h1s, h1m, h1g, h1c, h1l, fun k => ?_⟩
        rw [hbr1 k, if_pos hw1, if_pos hwn]

/-- The compiled branch on a condition of value `w`: after `ck` ticks for the tests
it runs the chosen program from a state `st` that is related to the source state as
the start state was, and then leaves `n` conditionals. -/
theorem condBranch_eval (ctxt : CrepToLoopContextExact) (l : NumSet)
    (v : CrepSemHOLState width σ) (e : CrepExpHOL width) (w : BitVec width)
    (t : LoopSemStateFiniteExact width σ) (p1 p2 : HolLoopProg width)
    (hev : evalCrepSemHOLExp v e = some (.word w))
    (hs : crepToLoopStateRelExact v t)
    (hm : crepToLoopMemRelHOLExact v.memory t.memory v.memaddrs)
    (hg : crepToLoopGlobalsRelHOLExact v.globals t.globals)
    (hc : crepToLoopCodeRelExact ctxt v.code t.code)
    (hl : crepToLoopLocalsRelExact ctxt l v.locals t.locals) :
    ∃ (ck n : Nat) (st : LoopSemStateFiniteExact width σ),
      crepToLoopStateRelExact v st ∧
      crepToLoopMemRelHOLExact v.memory st.memory v.memaddrs ∧
      crepToLoopGlobalsRelHOLExact v.globals st.globals ∧
      crepToLoopCodeRelExact ctxt v.code st.code ∧
      crepToLoopLocalsRelExact ctxt l v.locals st.locals ∧
      ∀ k, LoopSemStateFiniteExact.evaluate (condBranchHOLExact ctxt l e p1 p2)
          { t with clock := t.clock + (ck + k) } =
        cutResN l n (LoopSemStateFiniteExact.evaluate (if w ≠ 0 then p1 else p2)
          { st with clock := st.clock + k }) :=
  condBranch_eval_sized ctxt l v (sizeOf e) e w t p1 p2 (Nat.le_refl _) hev hs hm hg hc hl

end CondBranch

end Flapjack
