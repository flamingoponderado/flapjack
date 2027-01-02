module

public import Flapjack.Pancake.Proofs.PanToWord.EveryInstOkLess
public import Flapjack.Pancake.Proofs.WordConvs.SlotsOk
public import Flapjack.Pancake.PanToWord
public import Flapjack.Misc.SptreeLookup
public import Flapjack.Pancake.CrepToLoop.Proofs.MakeFuncsLemmas
public import Flapjack.Pancake.Semantics.LoopProps.EvalExact

@[expose] public section

/-!
# Compiled Pancake programs do not use the bitmaps and the buffers: `pan_to_word`

Flapjack-only: CakeML has no such theorem. The WordLang code of a Pancake program uses neither
the bitmaps nor the code and data buffers, and never mentions the code address of a stub below
`first_name` (`panToWord_noBitmaps`). The proof follows the compiler: `crep_to_loop` calls only
functions that have a label, and labels start at `first_name`; the passes of LoopLang keep
this. It is used for `panToTargetCompileSemanticsWords`.
-/

namespace Flapjack.PanToWord

open Flapjack.Compiler.Backend.StackProps (isBitmapSlot)
open Flapjack Flapjack.LoopToWord Flapjack.WordConvs Flapjack.Compiler.Encoders.Asm
open Flapjack.Basis.Pure.MlString

/-- The node does not mention the code address `stub`. -/
def loopNoStub {width : Nat} [NeZero width] (stub : Nat) : HolLoopProg width → Prop
  | .call _ dest _ _ => dest ≠ some stub
  | .locValue _ label => label ≠ stub
  | _ => True

/-- No location in the `loop_call` environment is `stub`. -/
def sptNoStub (stub : Nat) (l : Spt Nat) : Prop := ∀ n m, sptLookup n l = some m → m ≠ stub

theorem sptNoStub_ln (stub : Nat) : sptNoStub stub .ln := by
  intro n m h; simp [sptLookup] at h

theorem sptNoStub_delete {stub : Nat} {l : Spt Nat} (h : sptNoStub stub l) (n : Nat) :
    sptNoStub stub (sptDelete n l) := by
  intro k m hk
  rw [sptLookup_sptDelete] at hk
  split at hk
  · cases hk
  · exact h k m hk

theorem sptNoStub_insert {stub : Nat} {l : Spt Nat} (h : sptNoStub stub l) (n m : Nat)
    (hm : m ≠ stub) : sptNoStub stub (sptInsert n m l) := by
  intro k m' hk
  rw [sptLookup_sptInsert] at hk
  split at hk
  · obtain rfl := Option.some.inj hk; exact hm
  · exact h k m' hk

theorem sptNoStub_listDelete {stub : Nat} : ∀ (ns : List Nat) {l : Spt Nat}, sptNoStub stub l →
    sptNoStub stub (sptListDelete ns l)
  | [], _, h => by simpa [sptListDelete] using h
  | n :: ns, _, h => by
      rw [sptListDelete]; exact sptNoStub_listDelete ns (sptNoStub_delete h n)

theorem loopCall_noStub {width : Nat} [NeZero width] (stub : Nat) (l : Spt Nat)
    (prog : HolLoopProg width) :
    everyProgHOL (loopNoStub stub) prog → sptNoStub stub l →
      everyProgHOL (loopNoStub stub) (loopCallCompHOL l prog).1 ∧
        sptNoStub stub (loopCallCompHOL l prog).2 := by
  fun_induction loopCallCompHOL l prog
  all_goals intro h hl
  case case2 returns target arguments handler compiled =>
    refine ⟨?_, sptNoStub_ln stub⟩
    unfold everyProgHOL at h
    have hc : ∀ r t a, t ≠ some stub → everyProgHOL (loopNoStub stub) (.call r t a handler) := by
      intro r t a ht; unfold everyProgHOL; exact ⟨ht, h.2⟩
    simp only [compiled]
    split
    · exact hc _ _ _ h.1
    · split
      · simp [everyProgHOL, loopNoStub]
      · split
        · exact hc _ _ _ (by simp)
        · rename_i hk
          exact hc _ _ _ (fun e => hl _ _ hk (Option.some.inj e))
  all_goals simp_all only [everyProgHOL, loopNoStub, true_and, and_true, sptNoStub_ln, not_false_eq_true, ne_eq]
  all_goals
    repeat' first
      | exact hl
      | exact sptNoStub_listDelete _ hl
      | apply sptNoStub_delete
      | (refine sptNoStub_insert hl _ _ ?_; first | assumption | exact hl _ _ ‹_›)
      | split

theorem shrink_noStub {width : Nat} [NeZero width] (stub : Nat) :
    ∀ (lt : List (NumSet × NumSet)) (p : HolLoopProg width) (l : NumSet),
      everyProgHOL (loopNoStub stub) p → everyProgHOL (loopNoStub stub) (shrinkHOL lt p l).1 := by
  intro lt p l
  apply shrinkHOL.induct
    (motive1 := fun lt liveIn l1 l2 body => everyProgHOL (loopNoStub stub) body →
      ∀ b l0, fixedpointHOL lt liveIn l1 l2 body = some (b, l0) →
        everyProgHOL (loopNoStub stub) b)
    (motive2 := fun lt p l => everyProgHOL (loopNoStub stub) p →
      everyProgHOL (loopNoStub stub) (shrinkHOL lt p l).1)
  all_goals intros
  case case24 h => rw [shrinkHOL]; unfold everyProgHOL at h ⊢; exact ⟨h.1, trivial⟩
  all_goals (try (rw [shrinkHOL]; simp_all [everyProgHOL, loopNoStub]; done))
  case case1 hx ih hb b l0 hf =>
    rw [fixedpointHOL, hx] at hf
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have := ih hb
    rwa [hx] at this
  case case2 hx hne hle _ hb b l0 hf =>
    rw [fixedpointHOL, hx] at hf
    simp [hne, hle] at hf
  case case3 hx hne hnle _ _ _ ih hb b l0 hf =>
    rw [fixedpointHOL, hx] at hf
    simp only [hne, hnle, ite_false, dite_false] at hf
    exact ih hb b l0 hf
  case case5 body' l0 hx ih hp =>
    rw [shrinkHOL]
    simp (config := { zetaDelta := true }) only [] at hx
    simp only [hx]
    unfold everyProgHOL at hp ⊢
    exact ⟨by simp [loopNoStub], ih hp.2 _ _ hx⟩
  case case6 hn b l0 hx _ ih hp =>
    rw [shrinkHOL]
    simp (config := { zetaDelta := true }) only [] at hn hx ih
    simp only [hn, hx]
    unfold everyProgHOL at hp ⊢
    have := ih hp.2
    rw [hx] at this
    exact ⟨by simp [loopNoStub], this⟩
  case case7 b1 l1 hx1 b2 l2 hx2 ih2 ih1 hp =>
    unfold shrinkHOL
    simp (config := { zetaDelta := true }) only [] at hx1 hx2 ih1 ih2
    simp only [hx1, hx2]
    unfold everyProgHOL at hp ⊢
    have e1 := ih2 hp.2.1; rw [hx1] at e1
    have e2 := ih1 hp.2.2; rw [hx2] at e2
    exact ⟨by simp [loopNoStub], e1, e2⟩

theorem markAll_noStub {width : Nat} [NeZero width] (stub : Nat) :
    ∀ (p : HolLoopProg width),
      everyProgHOL (loopNoStub stub) p → everyProgHOL (loopNoStub stub) (markAllHOL p).1 := by
  intro p
  fun_induction markAllHOL p
  case case1 f s f' _ hx1 s' _ hx2 marked ih2 ih1 =>
    intro hp
    unfold everyProgHOL at hp
    have e1 := ih2 hp.2.1; rw [hx1] at e1
    have e2 := ih1 hp.2.2; rw [hx2] at e2
    have hseq : everyProgHOL (loopNoStub stub) (.seq f' s') := by
      unfold everyProgHOL; exact ⟨by simp [loopNoStub], e1, e2⟩
    by_cases hm : marked = true
    · simp only [hm, ite_true]; unfold everyProgHOL; exact ⟨by simp [loopNoStub], hseq⟩
    · simp only [hm]; exact hseq
  case case2 _ hx ih =>
    intro hp
    unfold everyProgHOL at hp
    have e := ih hp.2; rw [hx] at e
    unfold everyProgHOL; exact ⟨by simp [loopNoStub], e⟩
  case case3 _ _ hx1 _ _ hx2 marked program ih2 ih1 =>
    intro hp
    unfold everyProgHOL at hp
    have e1 := ih2 hp.2.1; rw [hx1] at e1
    have e2 := ih1 hp.2.2; rw [hx2] at e2
    have hprog : everyProgHOL (loopNoStub stub) program := by
      simp only [program]; unfold everyProgHOL; exact ⟨by simp [loopNoStub], e1, e2⟩
    by_cases hm : marked = true
    · simp only [hm, ite_true]; unfold everyProgHOL; exact ⟨by simp [loopNoStub], hprog⟩
    · simp only [hm]; exact hprog
  case case4 ih =>
    intro hp
    unfold everyProgHOL at hp
    exact ih hp.2
  case case5 =>
    intro hp
    unfold everyProgHOL; exact ⟨by simp [loopNoStub], hp⟩
  case case6 _ _ hx1 _ _ hx2 marked program ih2 ih1 =>
    intro hp
    unfold everyProgHOL at hp
    have e1 := ih2 hp.2.1; rw [hx1] at e1
    have e2 := ih1 hp.2.2; rw [hx2] at e2
    have hprog : everyProgHOL (loopNoStub stub) program := by
      simp only [program]; unfold everyProgHOL; exact ⟨hp.1, e1, e2⟩
    by_cases hm : marked = true
    · simp only [hm, ite_true]; unfold everyProgHOL; exact ⟨by simp [loopNoStub], hprog⟩
    · simp only [hm]; exact hprog
  case case7 =>
    intro hp
    unfold everyProgHOL; exact ⟨by simp [loopNoStub], hp⟩

theorem optimise_noStub {width : Nat} [NeZero width] (stub : Nat) (prog : HolLoopProg width)
    (h : everyProgHOL (loopNoStub stub) prog) : everyProgHOL (loopNoStub stub) (optimiseHOL prog) :=
  markAll_noStub stub _ (shrink_noStub stub [] _ .ln
    (loopCall_noStub stub .ln prog h (sptNoStub_ln stub)).1)

theorem nestedSeq_noStub {width : Nat} [NeZero width] (stub : Nat) (ps : List (HolLoopProg width)) :
    everyProgHOL (loopNoStub stub) (loopNestedSeqHOL ps) ↔
      ∀ p ∈ ps, everyProgHOL (loopNoStub stub) p := by
  induction ps with
  | nil => simp [loopNestedSeqHOL, everyProgHOL, loopNoStub]
  | cons p ps ih => simp [loopNestedSeqHOL, everyProgHOL, loopNoStub, ih]

theorem zipWith_assign_noStub {width : Nat} [NeZero width] (stub : Nat) :
    ∀ (ns : List Nat) (vs : List (HolLoopExp width)),
      ∀ p ∈ List.zipWith HolLoopProg.assign ns vs, everyProgHOL (loopNoStub stub) p := by
  intro ns
  induction ns with
  | nil => intro vs p h; simp at h
  | cons n ns ih =>
    intro vs p h
    cases vs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp [everyProgHOL, loopNoStub]
      · exact ih vs p h

/-- The code that `compile_exp` and `compile_exps` produce has neither calls nor locations. -/
theorem compileExp_noStub {width : Nat} [NeZero width] (stub : Nat)
    (ctxt : CrepToLoopContextExact) :
    (∀ n ns (e : CrepExpHOL width), ∀ p ∈ (compileExpHOLExact ctxt n ns e).1,
      everyProgHOL (loopNoStub stub) p) ∧
    (∀ n ns (es : List (CrepExpHOL width)), ∀ p ∈ (compileExpsHOLExact ctxt n ns es).1,
      everyProgHOL (loopNoStub stub) p) := by
  apply compileExpHOLExact.mutual_induct ctxt
  all_goals intros
  case case1 | case2 | case3 | case4 | case8 =>
    rename_i hp; rw [compileExpHOLExact] at hp; simp at hp
  case case13 =>
    rename_i hp; rw [compileExpsHOLExact] at hp; simp at hp
  case case5 hx ih p hp | case9 hx ih p hp =>
    rw [compileExpHOLExact] at hp; simp only [hx] at hp
    rw [hx] at ih; exact ih p hp
  case case6 hx ih p hp | case7 hx ih p hp =>
    rw [compileExpHOLExact] at hp; simp only [hx] at hp
    rw [hx] at ih
    rcases List.mem_append.mp hp with hp | hp
    · exact ih p hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [everyProgHOL, loopNoStub]
  case case12 hx1 _ _ _ _ hx2 e1 e2 p hp =>
    rw [compileExpHOLExact] at hp; simp only [hx1, hx2] at hp
    rw [hx1] at e1; rw [hx2] at e2
    rcases List.mem_append.mp hp with hp | hp
    · exact e1 p hp
    · exact e2 p hp
  case case14 hx1 _ _ _ _ hx2 e1 e2 p hp =>
    rw [compileExpsHOLExact] at hp; simp only [hx1, hx2] at hp
    rw [hx1] at e1; rw [hx2] at e2
    rcases List.mem_append.mp hp with hp | hp
    · exact e1 p hp
    · exact e2 p hp
  case case11 hx1 _ _ _ _ hx2 e1 e2 p hp =>
    rw [compileExpHOLExact] at hp; simp only [hx1, hx2, progIfHOLExact] at hp
    rw [hx1] at e1; rw [hx2] at e2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | hp) | hp | hp | hp
    · exact e1 p hp
    · exact e2 p hp
    all_goals (subst hp; simp [everyProgHOL, loopNoStub])
  case case10 tmp live op es _ vals nxt _ hx1 opc dst hx2 e1 p hp =>
    rw [compileExpHOLExact] at hp; simp only [hx1, hx2] at hp
    rw [hx1] at e1
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact e1 p hp
      · obtain ⟨a, -, b, -, rfl⟩ := mem_zipWith_exists _ _ _ _ hp
        simp [everyProgHOL, loopNoStub]
    · cases op
      unfold compileCrepopHOLExact at hx2
      by_cases h7 : ctxt.target = .armv7
      all_goals
        simp only [h7, ite_true, ite_false, Prod.mk.injEq] at hx2
        obtain ⟨rfl, -⟩ := hx2
        simp only [List.mem_singleton] at hp
        subst hp
        simp [everyProgHOL, loopNoStub]

theorem crepToLoopCompile_noStub {width : Nat} [NeZero width]
    (stub : Nat) :
    ∀ (ctxt : CrepToLoopContextExact) (ns : NumSet) (body : CrepProgHOL width),
      (∀ f, findLabExact ctxt f ≠ stub) →
      everyProgHOL (loopNoStub stub) (compileHOLExact ctxt ns body) := by
  intro ctxt ns body
  induction hs : sizeOf body using Nat.strongRecOn generalizing ctxt ns body with
  | _ k ih =>
  intro hl
  have hexp := (compileExp_noStub (width := width) stub ctxt).1
  have hexps := (compileExp_noStub (width := width) stub ctxt).2
  cases body
  case skip | «break» | «continue» | tick | raise =>
    rw [compileHOLExact.eq_def]; simp [everyProgHOL, loopNoStub]
  case primitive =>
    rw [compileHOLExact.eq_def]; dsimp only; split <;> simp [everyProgHOL, loopNoStub]
  case extCall =>
    rw [compileHOLExact.eq_def]; dsimp only; split <;> simp [everyProgHOL, loopNoStub]
  case assign name value =>
    rw [compileHOLExact.eq_def]; dsimp only
    split
    · simp [everyProgHOL, loopNoStub]
    · rw [nestedSeq_noStub]
      simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨hexp _ _ _, by simp [everyProgHOL, loopNoStub], by simp⟩
  case store a v =>
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨hexp _ _ _, hexp _ _ _⟩, by simp [everyProgHOL, loopNoStub],
      by simp [everyProgHOL, loopNoStub], by simp⟩
  case store32 a v | storeByte a v =>
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨hexp _ _ _, hexp _ _ _⟩, by simp [everyProgHOL, loopNoStub],
      by simp [everyProgHOL, loopNoStub], by simp [everyProgHOL, loopNoStub], by simp⟩
  case storeGlob a v =>
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨hexp _ _ _, by simp [everyProgHOL, loopNoStub], by simp⟩
  case shMem op n a =>
    rw [compileHOLExact.eq_def]; dsimp only
    split
    · simp [everyProgHOL, loopNoStub]
    · rw [nestedSeq_noStub]
      simp only [List.forall_mem_append, List.forall_mem_cons]
      exact ⟨hexp _ _ _, by simp [everyProgHOL, loopNoStub], by simp⟩
  case «return» vs =>
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨hexps _ _ _, zipWith_assign_noStub stub _ _⟩,
      by simp [everyProgHOL, loopNoStub], by simp⟩
  case seq f g =>
    have hf := ih (sizeOf f) (by
                                 rw [← hs]
                                 simp
                                 omega) ctxt ns f rfl hl
    have hg := ih (sizeOf g) (by
                                 rw [← hs]
                                 simp) ctxt ns g rfl hl
    rw [compileHOLExact.eq_def]; dsimp only
    unfold everyProgHOL
    exact ⟨by simp [loopNoStub], hf, hg⟩
  case dec n v b =>
    rw [compileHOLExact.eq_def]; dsimp only
    have hb := ih (sizeOf b) (by
                                 rw [← hs]
                                 simp)
      { ctxt with vars := ctxt.vars.updateEq (n, (compileExpHOLExact ctxt (ctxt.vmax + 1) ns v).2.2.1),
                  vmax := (compileExpHOLExact ctxt (ctxt.vmax + 1) ns v).2.2.1 }
      (sptInsert (compileExpHOLExact ctxt (ctxt.vmax + 1) ns v).2.2.1 () ns) b rfl hl
    unfold everyProgHOL
    refine ⟨by simp [loopNoStub], (nestedSeq_noStub stub _).mpr (hexp _ _ _), ?_⟩
    unfold everyProgHOL
    exact ⟨by simp [loopNoStub], by simp [everyProgHOL, loopNoStub], hb⟩
  case ite cond t f =>
    have hT := ih (sizeOf t) (by
                                 rw [← hs]
                                 simp
                                 omega) ctxt ns t rfl hl
    have hF := ih (sizeOf f) (by
                                 rw [← hs]
                                 simp) ctxt ns f rfl hl
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    refine ⟨hexp _ _ _, by simp [everyProgHOL, loopNoStub], ?_, by simp⟩
    unfold everyProgHOL
    exact ⟨by simp [loopNoStub], hT, hF⟩
  case «while» cond b =>
    have hb := ih (sizeOf b) (by
                                 rw [← hs]
                                 simp) ctxt ns b rfl hl
    rw [compileHOLExact.eq_def]; dsimp only
    unfold everyProgHOL
    refine ⟨by simp [loopNoStub], ?_⟩
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    refine ⟨hexp _ _ _, by simp [everyProgHOL, loopNoStub], ?_, by simp⟩
    unfold everyProgHOL
    refine ⟨by simp [loopNoStub], ?_, by simp [everyProgHOL, loopNoStub]⟩
    unfold everyProgHOL
    exact ⟨by simp [loopNoStub], hb, by simp [everyProgHOL, loopNoStub]⟩
  case call ri name args =>
    rw [compileHOLExact.eq_def]; dsimp only
    rw [nestedSeq_noStub]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    refine ⟨⟨hexps _ _ _, zipWith_assign_noStub stub _ _⟩, ?_, by simp⟩
    rcases ri with _ | ⟨rv, _ | ⟨exn, hp⟩⟩
    · simp [everyProgHOL, loopNoStub, hl]
    · simp [everyProgHOL, loopNoStub, hl]
    · have hh := ih (sizeOf hp) (by
                                    rw [← hs]
                                    simp
                                    omega) ctxt ns hp rfl hl
      dsimp only
      unfold everyProgHOL
      refine ⟨by simp [loopNoStub, hl], ?_, by simp [everyProgHOL, loopNoStub]⟩
      unfold everyProgHOL
      refine ⟨by simp [loopNoStub], by simp [everyProgHOL, loopNoStub], ?_⟩
      unfold everyProgHOL
      exact ⟨by simp [loopNoStub], by simp [everyProgHOL, loopNoStub], hh⟩


/-- The code of `crep_to_loop$compile_prog` does not mention a location below `first_name`. -/
theorem crepToLoop_noStub {width : Nat} [NeZero width] (stub : Nat) (h0 : stub ≠ 0)
    (hstub : stub < firstLoopName) (arch : AsmArchitecture)
    (prog : List (MlString × List Nat × CrepProgHOL width)) :
    ∀ f ∈ compileProgHOLExact arch prog, everyProgHOL (loopNoStub stub) f.2.2 := by
  intro f hf
  unfold compileProgHOLExact at hf
  obtain ⟨n, -, entry, -, rfl⟩ := mem_zipWith_exists _ _ _ _ hf
  apply optimise_noStub
  unfold compFuncHOLExact
  refine crepToLoopCompile_noStub stub _ _ _ fun name => ?_
  unfold findLabExact
  split
  · rename_i label arity h
    have := firstLoopName_le_makeFuncs prog name label arity h
    omega
  · exact h0.symm

/-! ### `loop_to_word` -/

theorem expSlotsOk_compExp {width : Nat} [NeZero width] (ctxt : Spt Nat) :
    ∀ e : HolLoopExp width, expSlotsOk (compExpHOL ctxt e) = true
  | .const _ | .var _ | .lookup _ | .baseAddr | .topAddr => by
      simp [compExpHOL, expSlotsOk, expSlotsOk_op, isBitmapSlot]
  | .load e => by rw [compExpHOL, expSlotsOk]; exact expSlotsOk_compExp ctxt e
  | .shift sh e1 e2 => by
      rw [compExpHOL, expSlotsOk, expSlotsOk_compExp ctxt e1, expSlotsOk_compExp ctxt e2]; rfl
  | .op op es => by
      rw [compExpHOL, expSlotsOk_op_iff]
      intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      exact expSlotsOk_compExp ctxt x

theorem loopToWordComp_noBitmaps {width : Nat} [NeZero width] (stub : Nat) (ctxt : Spt Nat)
    (prog : HolLoopProg width) (l : Nat × Nat) (h : everyProgHOL (loopNoStub stub) prog) :
    slotsOk (LoopToWord.compHOL ctxt prog l).1 = true ∧
      notCreatedSubprogsHOL (noStubTest stub) (LoopToWord.compHOL ctxt prog l).1 = true := by
  induction prog using (measure (fun p : HolLoopProg width => sizeOf p)).wf.induction
      generalizing l with
  | h prog ih =>
    have sub : ∀ q lab, sizeOf q < sizeOf prog → everyProgHOL (loopNoStub stub) q →
        slotsOk (LoopToWord.compHOL ctxt q lab).1 = true ∧
          notCreatedSubprogsHOL (noStubTest stub) (LoopToWord.compHOL ctxt q lab).1 = true :=
      fun q lab hs hq => ih q hs lab hq
    clear ih
    have sub' : ∀ (q : HolLoopProg width) lab w lab', LoopToWord.compHOL ctxt q lab = (w, lab') →
        sizeOf q < sizeOf prog → everyProgHOL (loopNoStub stub) q →
        slotsOk w = true ∧ notCreatedSubprogsHOL (noStubTest stub) w = true := by
      intro q lab w lab' hq hs he
      have := sub q lab hs he
      rw [hq] at this
      exact this
    have sub1 := fun q lab w lab' hq hs he => (sub' q lab w lab' hq hs he).1
    have sub2 := fun q lab w lab' hq hs he => (sub' q lab w lab' hq hs he).2
    fun_cases LoopToWord.compHOL ctxt prog l <;> unfold everyProgHOL at h
    all_goals
      try simp +zetaDelta only [slotsOk, notCreatedSubprogsHOL, noStubTest, isBitmapSlot, expSlotsOk,
        expSlotsOk_compExp, Bool.not_false, Bool.and_true, Bool.true_and, Bool.and_eq_true,
        bne_iff_ne, and_self]
    all_goals
      repeat' first
        | exact h
        | exact h.1
        | exact (Option.some_ne_none _).symm
        | exact (sub _ _ (by simp) h.2).1
        | exact (sub _ _ (by simp) h.2).2
        | (refine sub1 ?_ ?_ _ ?_ ?_ ?_ ?_
           on_goal 4 => assumption
           on_goal 2 => first | exact h.2 | exact h.2.1 | exact h.2.2
           first
             | (simp; done)
             | (simp; omega))
        | (refine sub2 ?_ ?_ _ ?_ ?_ ?_ ?_
           on_goal 4 => assumption
           on_goal 2 => first | exact h.2 | exact h.2.1 | exact h.2.2
           first
             | (simp; done)
             | (simp; omega))
        | constructor

/-- The WordLang code of a Pancake program uses neither the bitmaps nor the buffers, and does not
mention the code address of a stub below `first_name`. -/
theorem panToWord_noBitmaps {width : Nat} [NeZero width] (stub : Nat) (h0 : stub ≠ 0)
    (hstub : stub < firstLoopName) (arch : AsmArchitecture)
    (prog : List (Pancake.PanLang.DeclHOL width)) :
    ∀ x ∈ panToWordCompileProgHOL arch prog, slotsOk x.2.2 = true ∧
      notCreatedSubprogsHOL (noStubTest stub) x.2.2 = true := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact loopToWordComp_noBitmaps stub _ _ _ (crepToLoop_noStub stub h0 hstub arch _ y hy)

end Flapjack.PanToWord
