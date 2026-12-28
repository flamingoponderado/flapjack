module

public import Flapjack.CakeParser.PegComplete.Completeness.Lookups
public import Flapjack.CakeParser.PegComplete.Completeness.OperatorFacts
public import Flapjack.CakeParser.PegExt
public import Flapjack.CakeParser.PegComplete.LinfixComplete

@[expose] public section

/-! Rule-shape helpers for the completeness cases of `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- Recover a `cmlPEG` rule lookup from a `holFapply` equation on the domain. -/
theorem cmlPEG_lookup_of_holFapply {N : Nonterminal} {rule : CmlRule}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (h : holFapply cmlPEG.rules (mkNT N) = rule) :
    cmlPEG.rules.lookup (mkNT N) = some rule := by
  have hne : cmlPEG.rules.lookup (mkNT N) ≠ none := hdom
  cases hl : cmlPEG.rules.lookup (mkNT N) with
  | none => exact absurd hl hne
  | some w =>
    simp only [holFapply, hl] at h
    rw [h]

/-- Unpack a valid nonterminal node and rewrite its grammar rule with a
    `holFapply` equation. -/
theorem complete_node_parts {N : Nonterminal} {subs : List PT}
    {pred : List (Symbol Token Nonterminal) → Prop}
    {pfx : List (Token × Locs)}
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hF : holFapply cmlG.rules (mkNT N) = pred) :
    pred (subs.map treeHead) ∧
      (∀ pt ∈ subs, validLptree cmlG pt) ∧
      (subs.map realFringe).flatten = pfx.map CompleteTK := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  have hf : pred = prods := by
    rw [← hF, holFapply_of_lookup hlook]
  have hpred : pred (subs.map treeHead) := by
    rw [hf]
    exact hprod
  have hfr : (subs.map realFringe).flatten = pfx.map CompleteTK := by
    simpa [realFringe_mkNd] using hfringe
  exact ⟨hpred, hchildren, hfr⟩

/-- Map an equality of head list to a cons decomposition. -/
theorem children_cons {subs : List PT} {s : Symbol Token Nonterminal}
    {rest : List (Symbol Token Nonterminal)}
    (h : subs.map treeHead = s :: rest) :
    ∃ x xs, subs = x :: xs ∧ treeHead x = s ∧ xs.map treeHead = rest :=
  List.map_eq_cons_iff.mp h

/-- A mapped head list equal to `nil` forces an empty child list. -/
theorem children_nil {subs : List PT}
    (h : subs.map treeHead = ([] : List (Symbol Token Nonterminal))) :
    subs = [] := by
  simpa using List.map_eq_nil_iff.mp h

/-- A one-token production yields one token leaf and its exact prefix. -/
theorem single_token_leaf {subs : List PT} {pfx : List (Token × Locs)}
    {tk : Token} (hprod : subs.map treeHead = [.tok tk])
    (hfringe : (subs.map realFringe).flatten = pfx.map CompleteTK) :
    ∃ l, subs = [.leaf (.tok tk, l)] ∧ pfx = [(tk, l)] := by
  obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
  have hfrx : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  cases x with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    cases sym with
    | tok tk' =>
      simp only [treeHead] at hheadx
      cases hheadx
      refine ⟨loc, rfl, ?_⟩
      apply map_CompleteTK_eq_singleton
      simpa [realFringe] using hfrx.symm
    | nt n => simp [treeHead] at hheadx
  | node p children => simp [treeHead] at hheadx

/-- A leaf whose head is a token has a one-pair fringe. -/
theorem leaf_of_head_tok {pt : PT} {tk : Token} {pfx : List (Token × Locs)}
    (hhead : treeHead pt = .tok tk)
    (hfringe : realFringe pt = pfx.map CompleteTK) :
    ∃ l, pt = .leaf (.tok tk, l) ∧ pfx = [(tk, l)] := by
  cases pt with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    cases sym with
    | tok tk' =>
      simp only [treeHead] at hhead
      cases hhead
      refine ⟨loc, rfl, ?_⟩
      apply map_CompleteTK_eq_singleton
      simpa [realFringe] using hfringe.symm
    | nt n => simp [treeHead] at hhead
  | node p children => simp [treeHead] at hhead

/-- Peel a leading token pair from a mapped prefix. -/
theorem map_CompleteTK_eq_tok_cons {pfx : List (Token × Locs)}
    {tk : Token} {l : Locs} {rest : List (Symbol Token Nonterminal × Locs)}
    (h : pfx.map CompleteTK = (Symbol.tok tk, l) :: rest) :
    ∃ pfx', pfx = (tk, l) :: pfx' ∧ rest = pfx'.map CompleteTK := by
  cases pfx with
  | nil => simp at h
  | cons hd tl =>
    obtain ⟨tk', l'⟩ := hd
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [CompleteTK, Prod.map, Prod.mk.injEq] at h1
    obtain ⟨h1a, h1b⟩ := h1
    cases h1a
    cases h1b
    exact ⟨tl, rfl, h2.symm⟩

/-- A child listed before a nonempty suffix has a shorter fringe. -/
theorem parsingRel_of_extra_left {parent child : PT}
    {extra : List (Symbol Token Nonterminal × Locs)}
    (h : realFringe parent = extra ++ realFringe child) (he : extra ≠ []) :
    parsingRel child parent := by
  apply parsingRel_of_fringe_lt
  rw [h, List.length_append]
  have hpos : 0 < extra.length := by
    cases extra with
    | nil => exact absurd rfl he
    | cons _ _ => simp
  omega

/-- A child listed after a nonempty prefix has a shorter fringe. -/
theorem parsingRel_of_extra_right {parent child : PT}
    {extra : List (Symbol Token Nonterminal × Locs)}
    (h : realFringe parent = realFringe child ++ extra) (he : extra ≠ []) :
    parsingRel child parent := by
  apply parsingRel_of_fringe_lt
  rw [h, List.length_append]
  have hpos : 0 < extra.length := by
    cases extra with
    | nil => exact absurd rfl he
    | cons _ _ => simp
  omega

/-- Apply the completeness induction hypothesis to a child with an explicit
    `cmlPEG` domain membership. -/
theorem complete_child_auto (parent child : PT) (ih : CompleteBelow parent)
    (hrel : parsingRel child parent) (N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (pfx sfx : List (Token × Locs))
    (hvalid : validLptree cmlG child) (hhead : treeHead child = .nt (mkNT N))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe child = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [child] eo) :=
  ih child hrel N pfx sfx ⟨hvalid, hhead, hdom, hstop, hfringe⟩

/-- The inner `try` body of an `X (sep Y)?` rule fails on a stopped suffix when
    `sep` is not a stopper of the parent nonterminal. -/
theorem trySep_inner_failure {Tail N : Nonterminal} {sep : Token}
    (hsepNot : sep ∉ stoppers N)
    {i : List (Token × Locs)}
    (hstop : i ≠ [] → (holHd i).1 ∈ stoppers N) :
    ∃ fl fe, PegEval cmlPEG (i, seqlCml [tokeq sep, pnt Tail] id)
      (.failure fl fe) := by
  cases i with
  | nil =>
    have hf := peg_seql_cons_failure_of_head cmlPEG (tokeq sep)
      [pnt Tail] id (pegEval_tokeq_failure_nil cmlPEG sep)
    exact ⟨eof, cmlPEG.tokEof, by simpa [seqlCml] using hf⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem : tk ∈ stoppers N := by simpa [holHd] using hstop (by simp)
    have hne : tk ≠ sep := by
      intro heq
      rw [heq] at hmem
      exact hsepNot hmem
    have hf := peg_seql_cons_failure_of_head cmlPEG (tokeq sep)
      [pnt Tail] id
      (pegEval_tokeq_failure_ne (G := cmlPEG) sep (tk := tk) (l := l)
        (rest := tl) hne)
    exact ⟨l, cmlPEG.tokFalse, by simpa [seqlCml] using hf⟩

/-- Rule-level composition for `X sep Y`. -/
theorem eval_fixedSep_rule {Head Inner N : Nonterminal} {sep : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tokeq sep, pnt Inner] (bindNT N))
    {i0 i1 i2 i3 : List (Token × Locs)}
    {eo1 eo3 : Option (Locs × List HolChar)} {x y sp : PT}
    (hx : PegEval cmlPEG (i0, pnt Head) (.success i1 [x] eo1))
    (hsep : ∃ eo2 : Option (Locs × List HolChar),
      PegEval cmlPEG (i1, tokeq sep) (.success i2 [sp] eo2))
    (hy : PegEval cmlPEG (i2, pnt Inner) (.success i3 [y] eo3)) :
    ∃ eo, PegEval cmlPEG (i0, .nt (mkNT N) id)
      (.success i3 [mkNd (mkNT N) [x, sp, y]] eo) := by
  obtain ⟨eo2, hsep⟩ := hsep
  have hInner := peg_seql_single_success cmlPEG (pnt Inner) id hy
  have hTail := peg_seql_cons_success cmlPEG (tokeq sep) [pnt Inner] id
    hsep hInner
  have hAll := peg_seql_cons_success cmlPEG (pnt Head)
    [tokeq sep, pnt Inner] (bindNT N) hx hTail
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

/-- Rule-level composition for the `X sep Y` alternative of an `X (sep Y)?`
    rule. -/
theorem eval_trySep_some_rule {Head Tail N : Nonterminal} {sep : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head,
        tryCml (seqlCml [tokeq sep, pnt Tail] id)] (bindNT N))
    {i0 i1 i2 i3 : List (Token × Locs)}
    {eo1 eo3 : Option (Locs × List HolChar)} {x y sp : PT}
    (hx : PegEval cmlPEG (i0, pnt Head) (.success i1 [x] eo1))
    (hsep : ∃ eo2 : Option (Locs × List HolChar),
      PegEval cmlPEG (i1, tokeq sep) (.success i2 [sp] eo2))
    (hy : PegEval cmlPEG (i2, pnt Tail) (.success i3 [y] eo3)) :
    ∃ eo, PegEval cmlPEG (i0, .nt (mkNT N) id)
      (.success i3 [mkNd (mkNT N) [x, sp, y]] eo) := by
  obtain ⟨eo2, hsep⟩ := hsep
  have hTail := peg_seql_single_success cmlPEG (pnt Tail) id hy
  have hSeq := peg_seql_cons_success cmlPEG (tokeq sep) [pnt Tail] id
    hsep hTail
  have hTry := peg_try_success_of_success cmlPEG
    (seqlCml [tokeq sep, pnt Tail] id) hSeq
  have hTrySeq := peg_seql_single_success cmlPEG
    (tryCml (seqlCml [tokeq sep, pnt Tail] id)) id hTry
  have hAll := peg_seql_cons_success cmlPEG (pnt Head)
    [tryCml (seqlCml [tokeq sep, pnt Tail] id)] (bindNT N) hx hTrySeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

/-- Rule-level composition for the `X` alternative of an `X (sep Y)?` rule. -/
theorem eval_trySep_none_rule {Head Tail N : Nonterminal} {sep : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head,
        tryCml (seqlCml [tokeq sep, pnt Tail] id)] (bindNT N))
    {i0 i1 : List (Token × Locs)}
    {eo1 : Option (Locs × List HolChar)} {x : PT}
    (hx : PegEval cmlPEG (i0, pnt Head) (.success i1 [x] eo1))
    (hFail : ∃ fl fe,
      PegEval cmlPEG (i1, seqlCml [tokeq sep, pnt Tail] id) (.failure fl fe)) :
    ∃ eo, PegEval cmlPEG (i0, .nt (mkNT N) id)
      (.success i1 [mkNd (mkNT N) [x]] eo) := by
  obtain ⟨fl, fe, hFail⟩ := hFail
  have hTry := peg_try_success_of_fail cmlPEG
    (seqlCml [tokeq sep, pnt Tail] id) hFail
  have hTrySeq := peg_seql_single_success cmlPEG
    (tryCml (seqlCml [tokeq sep, pnt Tail] id)) id hTry
  have hAll := peg_seql_cons_success cmlPEG (pnt Head)
    [tryCml (seqlCml [tokeq sep, pnt Tail] id)] (bindNT N) hx hTrySeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

/-- Rule-symbol evaluation for a fixed `X sep Y` sequence. -/
theorem eval_fixedSep_case_alt {Head Inner N : Nonterminal} {sep : Token}
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomInner : mkNT Inner ∈ cmlPEG.rules.dom)
    (hsubInner : stoppers N ⊆ stoppers Inner)
    (hsepHead : sep ∈ stoppers Head)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead =
      [.nt (mkNT Head), .tok sep, .nt (mkNT Inner)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx,
        seqlCml [pnt Head, tokeq sep, pnt Inner] (bindNT N))
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
  obtain ⟨sp, ys, rfl, hheadsp, hmap2⟩ := children_cons hmap1
  obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap2
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hvalidy : validLptree cmlG y := hchildren y (by simp)
  have hfringeEq : realFringe x ++ realFringe sp ++ realFringe y =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, p2, hp1, hfrx, hfrRest⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe x)
      (realFringe sp ++ realFringe y)
      (by simpa [List.append_assoc] using hfringeEq.symm)
  obtain ⟨p3, p4, hpRest, hfrsp, hfry⟩ :=
    map_eq_append_split CompleteTK p2 (realFringe sp) (realFringe y) hfrRest
  have hpfx : pfx = p1 ++ p3 ++ p4 := by
    rw [hp1, hpRest, List.append_assoc]
  obtain ⟨l, rfl, hp3⟩ := leaf_of_head_tok hheadsp hfrsp.symm
  rw [hp3] at hpRest hpfx
  have hspF : realFringe (.leaf (.tok sep, l) : PT) = [(Symbol.tok sep, l)] := by
    simp [realFringe]
  have hfrParentX : realFringe (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) =
      realFringe x ++ ((Symbol.tok sep, l) :: realFringe y) := by
    rw [realFringe_mkNd]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [hspF]
    rfl
  have hfrParentY : realFringe (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) =
      (realFringe x ++ [(Symbol.tok sep, l)]) ++ realFringe y := by
    rw [realFringe_mkNd]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [hspF]
    simp [List.append_assoc]
  have hrelx : parsingRel x (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) :=
    parsingRel_of_extra_right hfrParentX (by simp)
  have hrely : parsingRel y (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) :=
    parsingRel_of_extra_left hfrParentY (by simp)
  have hstopHead : ((sep, l) :: (p4 ++ sfx)) ≠ [] →
      (holHd ((sep, l) :: (p4 ++ sfx))).1 ∈ stoppers Head := by
    intro _
    simpa [holHd] using hsepHead
  have hxEval : ∃ eo, PegEval cmlPEG
      (p1 ++ ((sep, l) :: (p4 ++ sfx)), pnt Head)
      (.success ((sep, l) :: (p4 ++ sfx)) [x] eo) := by
    have h := complete_child_auto
      (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) x ih hrelx Head
      hdomHead p1 ((sep, l) :: (p4 ++ sfx)) hvalidx
      (by simpa using hheadx) hstopHead hfrx.symm
    simpa [pnt] using h
  have hstopInner : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Inner :=
    fun hne => hsubInner (hstop hne)
  have hyEval : ∃ eo, PegEval cmlPEG (p4 ++ sfx, pnt Inner)
      (.success sfx [y] eo) := by
    have h := complete_child_auto
      (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) y ih hrely Inner
      hdomInner p4 sfx hvalidy (by simpa using hheady) hstopInner hfry.symm
    simpa [pnt] using h
  have hsepEval : ∃ eo, PegEval cmlPEG
      (((sep, l) :: (p4 ++ sfx)), tokeq sep)
      (.success (p4 ++ sfx) [.leaf (.tok sep, l)] eo) := by
    refine ⟨none, ?_⟩
    simpa [mktokLf] using pegEval_tokeq_self cmlPEG sep l (p4 ++ sfx)
  obtain ⟨eo1, hxEval⟩ := hxEval
  obtain ⟨eo3, hyEval⟩ := hyEval
  have hsepEval' : ∃ eo2 : Option (Locs × List HolChar),
      PegEval cmlPEG (((sep, l) :: (p4 ++ sfx)), tokeq sep)
        (.success (p4 ++ sfx) [.leaf (.tok sep, l)] eo2) := hsepEval
  have hres : PegEval cmlPEG
      (p1 ++ ((sep, l) :: (p4 ++ sfx)),
        seqlCml [pnt Head, tokeq sep, pnt Inner] (bindNT N))
      (.success sfx [mkNd (mkNT N) [x, .leaf (.tok sep, l), y]] none) := by
    obtain ⟨eo2, hsep⟩ := hsepEval'
    have hInner := peg_seql_single_success cmlPEG (pnt Inner) id hyEval
    have hTail := peg_seql_cons_success cmlPEG (tokeq sep) [pnt Inner] id
      hsep hInner
    have hAll := peg_seql_cons_success cmlPEG (pnt Head)
      [tokeq sep, pnt Inner] (bindNT N) hxEval hTail
    simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll
  refine ⟨none, ?_⟩
  simpa [hpfx, List.append_assoc, List.cons_append] using hres

/-- Completeness case for a fixed `X sep Y` rule. -/
theorem complete_fixedSep_case {Head Inner N : Nonterminal} {sep : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tokeq sep, pnt Inner] (bindNT N))
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomInner : mkNT Inner ∈ cmlPEG.rules.dom)
    (hsubInner : stoppers N ⊆ stoppers Inner)
    (hsepHead : sep ∈ stoppers Head)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead =
      [.nt (mkNT Head), .tok sep, .nt (mkNT Inner)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  obtain ⟨eo, h⟩ := eval_fixedSep_case_alt (N := N)
    (hdomHead := hdomHead) (hdomInner := hdomInner) (hsubInner := hsubInner)
    (hsepHead := hsepHead) (subs := subs) (ih := ih) (hvalid := hvalid)
    (pfx := pfx) (sfx := sfx) (hstop := hstop) (hfringe := hfringe)
    (hprod := hprod)
  exact ⟨eo, peg_nt_of_rule (cmlPEG_lookup_of_holFapply hdom hruleF) h⟩

/-- Completeness case for an `X (sep Y)?` rule. -/
theorem complete_trySep_case {Head Tail N : Nonterminal} {sep : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head,
        tryCml (seqlCml [tokeq sep, pnt Tail] id)] (bindNT N))
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hsubHead : stoppers N ⊆ stoppers Head)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepHead : sep ∈ stoppers Head)
    (hsepNot : sep ∉ stoppers N)
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT Head)] ∨
      subs.map treeHead = [.nt (mkNT Head), .tok sep, .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  rcases hprod with hprod | hprod
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfringe
    have hrelx : parsingRel x (mkNd (mkNT N) [x]) := by
      apply parsingRel_of_fringe_eq
      · simp [realFringe_mkNd]
      · simp [parsingHeadRank, hheadx, hrankHead, treeHead_mkNd]
    have hstopHead : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Head :=
      fun hne => hsubHead (hstop hne)
    have hxEval : ∃ eo, PegEval cmlPEG (pfx ++ sfx, pnt Head)
        (.success sfx [x] eo) := by
      have h := complete_child_auto (mkNd (mkNT N) [x]) x ih hrelx Head
        hdomHead pfx sfx hvalidx (by simpa using hheadx) hstopHead hfringex
      simpa [pnt] using h
    obtain ⟨eo1, hxEval⟩ := hxEval
    have hfail := trySep_inner_failure (Tail := Tail) (N := N)
      (sep := sep) hsepNot hstop
    have hres := eval_trySep_none_rule hdom hruleF
      (Head := Head) (Tail := Tail) (N := N) (sep := sep)
      hxEval hfail
    simpa using hres
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨sp, ys, rfl, hheadsp, hmap2⟩ := children_cons hmap1
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe x ++ realFringe sp ++ realFringe y =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfringe
    obtain ⟨p1, p2, hp1, hfrx, hfrRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x)
        (realFringe sp ++ realFringe y)
        (by simpa [List.append_assoc] using hfringeEq.symm)
    obtain ⟨p3, p4, hpRest, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK p2 (realFringe sp) (realFringe y) hfrRest
    have hpfx : pfx = p1 ++ p3 ++ p4 := by
      rw [hp1, hpRest, List.append_assoc]
    obtain ⟨l, rfl, hp3⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    rw [hp3] at hpRest hpfx
    have hspF : realFringe (.leaf (.tok sep, l) : PT) = [(Symbol.tok sep, l)] := by
      simp [realFringe]
    have hfrParentX : realFringe (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) =
        realFringe x ++ ((Symbol.tok sep, l) :: realFringe y) := by
      rw [realFringe_mkNd]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [hspF]
      rfl
    have hfrParentY : realFringe (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) =
        (realFringe x ++ [(Symbol.tok sep, l)]) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      rw [hspF]
      simp [List.append_assoc]
    have hrelx : parsingRel x (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) :=
      parsingRel_of_extra_right hfrParentX (by simp)
    have hrely : parsingRel y (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) :=
      parsingRel_of_extra_left hfrParentY (by simp)
    have hstopHead : ((sep, l) :: (p4 ++ sfx)) ≠ [] →
        (holHd ((sep, l) :: (p4 ++ sfx))).1 ∈ stoppers Head := by
      intro _
      simpa [holHd] using hsepHead
    have hxEval : ∃ eo, PegEval cmlPEG
        (p1 ++ ((sep, l) :: (p4 ++ sfx)), pnt Head)
        (.success ((sep, l) :: (p4 ++ sfx)) [x] eo) := by
      have h := complete_child_auto
        (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) x ih hrelx Head
        hdomHead p1 ((sep, l) :: (p4 ++ sfx)) hvalidx
        (by simpa using hheadx) hstopHead hfrx.symm
      simpa [pnt] using h
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubTail (hstop hne)
    have hyEval : ∃ eo, PegEval cmlPEG (p4 ++ sfx, pnt Tail)
        (.success sfx [y] eo) := by
      have h := complete_child_auto
        (mkNd (mkNT N) [x, .leaf (.tok sep, l), y]) y ih hrely Tail
        hdomTail p4 sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
      simpa [pnt] using h
    have hsepEval : ∃ eo, PegEval cmlPEG
        (((sep, l) :: (p4 ++ sfx)), tokeq sep)
        (.success (p4 ++ sfx) [.leaf (.tok sep, l)] eo) := by
      refine ⟨none, ?_⟩
      simpa [mktokLf] using pegEval_tokeq_self cmlPEG sep l (p4 ++ sfx)
    obtain ⟨eo1, hxEval⟩ := hxEval
    obtain ⟨eo3, hyEval⟩ := hyEval
    have hres := eval_trySep_some_rule hdom hruleF
      (Head := Head) (Tail := Tail) (N := N) (sep := sep)
      hxEval hsepEval hyEval
    simpa [hpfx, List.append_assoc, List.cons_append] using hres

/-- Completeness case for a left-associative `pegLinfix` rule whose grammar
    production is `P -> P SEP C | C`. -/
theorem complete_linfix_case (SEP : Symbol Token Nonterminal) (Cnt N : Nonterminal)
    (hdomN : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      pegLinfix (mkNT N) (sym2peg (.nt (mkNT Cnt))) (sym2peg SEP))
    (hSEP : ∀ n, SEP = .nt n →
      ∃ nn, n = mkNT nn ∧ (.nt (mkNT nn) id) ∈ Gexprs cmlPEG ∧
        stoppers nn = Set.univ)
    (hdomSEP : ∀ n, SEP = .nt n → n ∈ cmlPEG.rules.dom)
    (hdomC : mkNT Cnt ∈ cmlPEG.rules.dom)
    (hfirst : ∀ t, t ∈ firstSet cmlG [SEP] → t ∉ stoppers N)
    (hCstop : (∀ t, t ∈ firstSet cmlG [SEP] → t ∈ stoppers Cnt) ∧
      (∀ t, t ∈ stoppers N → t ∈ stoppers Cnt))
    (hnotPeg0C : ¬ Peg0 cmlPEG (sym2peg (.nt (mkNT Cnt))))
    (hnotNullC : ¬ nullable cmlG [.nt (mkNT Cnt)])
    (hnotPeg0SEP : ¬ Peg0 cmlPEG (sym2peg SEP))
    (hnotNullSEP : ¬ nullable cmlG [SEP])
    (hFrule : holFapply cmlG.rules (mkNT N) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT N), SEP, .nt (mkNT Cnt)] ∨
          rhs = [.nt (mkNT Cnt)]))
    (hrankC : ntRank (mkNT Cnt) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  let parent : PT := mkNd (mkNT N) subs
  have hparentFringe : realFringe parent = pfx.map CompleteTK := hfringe
  have hgen : ∀ (pt' : PT) (pfx0 sfx' : List (Token × Locs)),
      pfx0.length < pfx.length ∧
      (∀ n, treeHead pt' = .nt (mkNT n) ∧ sfx' ≠ [] →
        (holHd sfx').1 ∈ stoppers n) ∧
      validLptree cmlG pt' ∧
      treeHead pt' ∈ ({SEP, (.nt (mkNT Cnt) : Symbol Token Nonterminal)} : Set _) ∧
      realFringe pt' = pfx0.map (Prod.map Symbol.tok id) →
      ∃ eo, PegEval cmlPEG (pfx0 ++ sfx', sym2peg (treeHead pt'))
        (.success sfx' [pt'] eo) := by
    intro pt' pfx0 sfx' hprem
    obtain ⟨hlt, hstopGen, hvalidPt, hheadMem, hfringePt⟩ := hprem
    have hrel : parsingRel pt' parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringePt, hparentFringe]
      simpa only [List.length_map] using hlt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hheadMem
    rcases hheadMem with hheadSep | hheadC
    · rcases SEP with tk | n
      · have hheadTok : treeHead pt' = .tok tk := by simpa using hheadSep
        obtain ⟨l, rfl, hpfx0⟩ := leaf_of_head_tok hheadTok hfringePt
        refine ⟨none, ?_⟩
        have hpe := pegEval_tokeq_self cmlPEG tk l sfx'
        simpa [hpfx0, sym2peg, treeHead, mktokLf, List.cons_append] using hpe
      · have hheadNt : treeHead pt' = .nt n := by simpa using hheadSep
        obtain ⟨nn, hnn, _, _⟩ := hSEP n rfl
        have hheadNN : treeHead pt' = .nt (mkNT nn) := by
          simpa [hnn] using hheadNt
        have hdom : mkNT nn ∈ cmlPEG.rules.dom := by
          have h := hdomSEP n rfl
          simpa [hnn] using h
        have hstopNN : sfx' ≠ [] → (holHd sfx').1 ∈ stoppers nn :=
          fun hne => hstopGen nn ⟨hheadNN, hne⟩
        obtain ⟨eo, hchild⟩ := complete_child_auto parent pt' ih hrel nn hdom
          pfx0 sfx' hvalidPt hheadNN hstopNN hfringePt
        refine ⟨eo, ?_⟩
        simpa [sym2peg, hheadNN] using hchild
    · have hheadC' : treeHead pt' = .nt (mkNT Cnt) := by simpa using hheadC
      have hstopC : sfx' ≠ [] → (holHd sfx').1 ∈ stoppers Cnt :=
        fun hne => hstopGen Cnt ⟨hheadC', hne⟩
      obtain ⟨eo, hchild⟩ := complete_child_auto parent pt' ih hrel Cnt hdomC
        pfx0 sfx' hvalidPt hheadC' hstopC hfringePt
      refine ⟨eo, ?_⟩
      simpa [sym2peg, hheadC'] using hchild
  have hbase : ∀ (pt' : PT) (sfx' : List (Token × Locs)),
      validLptree cmlG pt' ∧
      treeHead pt' = (.nt (mkNT Cnt) : Symbol Token Nonterminal) ∧
      (∀ n, (.nt (mkNT Cnt) : Symbol Token Nonterminal) = .nt (mkNT n) ∧
        sfx' ≠ [] → (holHd sfx').1 ∈ stoppers n) ∧
      realFringe pt' = pfx.map (Prod.map Symbol.tok id) →
      ∃ eo, PegEval cmlPEG (pfx ++ sfx', sym2peg (.nt (mkNT Cnt)))
        (.success sfx' [pt'] eo) := by
    intro pt' sfx' hprem
    obtain ⟨hvalidPt, hheadPt, hstopCgen, hfringePt⟩ := hprem
    have hheadC' : treeHead pt' = .nt (mkNT Cnt) := by simpa using hheadPt
    have hrel : parsingRel pt' parent := by
      apply parsingRel_of_fringe_eq
      · rw [hfringePt, hparentFringe]
      · rw [hheadC']
        have hpar : treeHead parent = .nt (mkNT N) := treeHead_mkNd _ _
        rw [hpar]
        simpa [parsingHeadRank] using hrankC
    have hstopC : sfx' ≠ [] → (holHd sfx').1 ∈ stoppers Cnt :=
      fun hne => hstopCgen Cnt ⟨rfl, hne⟩
    obtain ⟨eo, hchild⟩ := complete_child_auto parent pt' ih hrel Cnt hdomC
      pfx sfx' hvalidPt hheadC' hstopC hfringePt
    refine ⟨eo, ?_⟩
    simpa [sym2peg, hheadC'] using hchild
  have hCtriv : ∀ n : Sum Nonterminal Nat,
      (.nt (mkNT Cnt) : Symbol Token Nonterminal) = .nt n →
        ∃ nn, n = mkNT nn := by
    intro n hn
    simp only [Symbol.nt.injEq] at hn
    exact ⟨Cnt, hn.symm⟩
  have hCstopAll : ∀ n,
      (.nt (mkNT Cnt) : Symbol Token Nonterminal) = .nt (mkNT n) →
      (∀ t, t ∈ firstSet cmlG [SEP] → t ∈ stoppers n) ∧
      (∀ t, t ∈ stoppers N → t ∈ stoppers n) := by
    intro n hn
    simp only [Symbol.nt.injEq, mkNT, Sum.inl.injEq] at hn
    subst n
    exact hCstop
  have hlin := peg_linfix_complete (SEP := SEP)
    (C := (.nt (mkNT Cnt) : Symbol Token Nonterminal)) (P := N) (master := pfx)
    ⟨hSEP, hCtriv, hfirst, hCstopAll, hnotPeg0C, hnotNullC, hnotPeg0SEP,
      hnotNullSEP, hFrule, hgen, hbase⟩
  have hres := hlin pfx (mkNd (mkNT N) subs) sfx
    ⟨⟨[], by simp⟩, hvalid, treeHead_mkNd _ _, hstop,
      by simpa [CompleteTK] using hfringe⟩
  obtain ⟨eo, hres⟩ := hres
  refine ⟨eo, ?_⟩
  apply peg_nt_of_rule (cmlPEG_lookup_of_holFapply hdomN hruleF)
  simpa using hres

/-- Completeness case for a left-associative `pegLinfix` rule with a token
    separator. -/
theorem complete_linfix_tok_case (sep : Token) (Cnt N : Nonterminal)
    (hdomN : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      pegLinfix (mkNT N) (sym2peg (.nt (mkNT Cnt))) (sym2peg (.tok sep)))
    (hdomC : mkNT Cnt ∈ cmlPEG.rules.dom)
    (hsepNot : sep ∉ stoppers N)
    (hsepMem : sep ∈ stoppers Cnt)
    (hsub : stoppers N ⊆ stoppers Cnt)
    (hnotPeg0C : ¬ Peg0 cmlPEG (sym2peg (.nt (mkNT Cnt))))
    (hnotNullC : ¬ nullable cmlG [.nt (mkNT Cnt)])
    (hFrule : holFapply cmlG.rules (mkNT N) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT N), .tok sep, .nt (mkNT Cnt)] ∨
          rhs = [.nt (mkNT Cnt)]))
    (hrankC : ntRank (mkNT Cnt) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  exact complete_linfix_case (SEP := .tok sep) (Cnt := Cnt) (N := N)
    (hdomN := hdomN) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      cases hn)
    (hdomSEP := by
      intro n hn
      cases hn)
    (hdomC := hdomC)
    (hfirst := by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      exact hsepNot)
    (hCstop := ⟨by
      intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      exact hsepMem, hsub⟩)
    (hnotPeg0C := hnotPeg0C) (hnotNullC := hnotNullC)
    (hnotPeg0SEP := by simpa [sym2peg] using (peg0_tokeq cmlPEG sep).mp)
    (hnotNullSEP := by simpa using nullable_CONS_TOK cmlG sep [])
    (hFrule := hFrule) (hrankC := hrankC)
    subs ih hvalid pfx sfx hstop hfringe

/-- Completeness case for a left-associative `pegLinfix` rule with a
    nonterminal separator. -/
theorem complete_linfix_nt_case (SepN Cnt N : Nonterminal)
    (hdomN : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      pegLinfix (mkNT N) (sym2peg (.nt (mkNT Cnt)))
        (sym2peg (.nt (mkNT SepN))))
    (hdomSep : mkNT SepN ∈ cmlPEG.rules.dom)
    (hSepMemG : (.nt (mkNT SepN) id) ∈ Gexprs cmlPEG)
    (hSepStop : stoppers SepN = Set.univ)
    (hdomC : mkNT Cnt ∈ cmlPEG.rules.dom)
    (hfirst : ∀ t, t ∈ firstSet cmlG [.nt (mkNT SepN)] → t ∉ stoppers N)
    (hsepMemC : ∀ t, t ∈ firstSet cmlG [.nt (mkNT SepN)] →
      t ∈ stoppers Cnt)
    (hsub : stoppers N ⊆ stoppers Cnt)
    (hnotPeg0C : ¬ Peg0 cmlPEG (sym2peg (.nt (mkNT Cnt))))
    (hnotNullC : ¬ nullable cmlG [.nt (mkNT Cnt)])
    (hnotPeg0Sep : ¬ Peg0 cmlPEG (sym2peg (.nt (mkNT SepN))))
    (hnotNullSep : ¬ nullable cmlG [.nt (mkNT SepN)])
    (hFrule : holFapply cmlG.rules (mkNT N) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT N), .nt (mkNT SepN), .nt (mkNT Cnt)] ∨
          rhs = [.nt (mkNT Cnt)]))
    (hrankC : ntRank (mkNT Cnt) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  exact complete_linfix_case (SEP := .nt (mkNT SepN)) (Cnt := Cnt) (N := N)
    (hdomN := hdomN) (hruleF := hruleF)
    (hSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact ⟨SepN, rfl, hSepMemG, hSepStop⟩)
    (hdomSEP := by
      intro n hn
      simp only [Symbol.nt.injEq] at hn
      subst n
      exact hdomSep)
    (hdomC := hdomC)
    (hfirst := hfirst)
    (hCstop := ⟨hsepMemC, hsub⟩)
    (hnotPeg0C := hnotPeg0C) (hnotNullC := hnotNullC)
    (hnotPeg0SEP := hnotPeg0Sep) (hnotNullSEP := hnotNullSep)
    (hFrule := hFrule) (hrankC := hrankC)
    subs ih hvalid pfx sfx hstop hfringe

end Flapjack.CakeParser
