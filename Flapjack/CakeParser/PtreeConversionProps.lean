module

public import Flapjack.CakeParser.PtreeConversion
public import Flapjack.CakeParser.PtreeConversion.Exact
public import Flapjack.CakeParser.PtreeConversion.Converters
public import Flapjack.CakeParser.PtreeConversion.Decls
public import Flapjack.CakeParser.CfgGrammar
public import Flapjack.HolArb

@[expose] public section

/-! CakeML type-name conversion, its path view, and the proofs that the
converted type-name trees are the intended ones. The location payload of the
produced trees is HOL's `ARB`, rendered by the reviewed `holArb`, so each
declaration that builds a tree takes a `Nonempty` instance for the location
type (HOL types are all inhabited). -/
namespace Flapjack.CakeParser.PtreeConversionProps
open Flapjack.Basis.Pure.MlString Flapjack.Misc.Grammar
open Flapjack.NamespaceHOL Flapjack.AstHOL
open Flapjack.CakeParser.PtreeConversion
open Flapjack.CakeParser.PtreeConversion.Exact

/-- Exact port of HOL `user_expressible_tyname_def`: every type name is
    expressible in the source syntax. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "user_expressible_tyname_def"]
def userExpressibleTyName {α : Type} (_ : α) : Bool := true

/-- Exact port of HOL `id_to_path_def`: the module path of an identifier, with
    the innermost name returned alongside it. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "id_to_path_def"]
def idToPath {α : Type} : Ident MlString α → Path × α
  | .short n => (.end, n)
  | .long s t =>
      match idToPath t with
      | (p, n) => (.mod s p, n)

/-- Exact port of HOL `tyname_to_AST_def`: a type name as the `nTyOp` parse
    tree, with HOL's `ARB` locations rendered by `holArb`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "tyname_to_AST_def"
  (total_function_inhabitants := [loc])]
noncomputable def tynameToAst {loc : Type} [Nonempty loc] :
    Ident MlString MlString → TokenTree Nonterminal loc
  | .short n =>
      .node (.inl .nTyOp, holArb loc)
        [.node (.inl .nUQTyOp, holArb loc) [.leaf (.tok (.alphaT n), holArb loc)]]
  | other =>
      match idToPath other with
      | (p, n) => .node (.inl .nTyOp, holArb loc) [.leaf (.tok (.longidT p n), holArb loc)]

/-- Exact port of HOL `id_to_path_Long_Short`: `Long_Short` inverts
    `id_to_path`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "id_to_path_Long_Short"]
theorem idToPath_longShort {i : Ident MlString MlString} :
    ∀ {p : Path} {n : MlString}, idToPath i = (p, n) → longShort p n = i := by
  induction i with
  | short m =>
      intro p n h
      simp only [idToPath, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | long s t ih =>
      intro p n h
      obtain ⟨p', n', hp⟩ : ∃ p' n', idToPath t = (p', n') := ⟨_, _, rfl⟩
      have hlong : idToPath (.long s t) = (.mod s p', n') := by
        simp only [idToPath]
        rw [hp]
      rw [hlong, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [show longShort (.mod s p') n' = .long s (longShort p' n') from rfl, ih hp]

/-- Exact port of HOL `tyname_inverted`: converting a type name and reading it
    back returns the same identifier. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "tyname_inverted"
  (total_function_inhabitants := [loc])]
theorem tynameInverted {loc : Type} [Nonempty loc] (id : Ident MlString MlString)
    (h : userExpressibleTyName id = true) :
    ptreeTyopHOL (tynameToAst (loc := loc) id) = some id := by
  cases id with
  | short n =>
      simp [tynameToAst, ptreeTyopHOL, ptreeUQTyopHOL, destLf,
        destTokSym, CakeParser.destSymbolT, CakeParser.destAlphaT]
  | long s t =>
      obtain ⟨p, n, hp⟩ : ∃ p n, idToPath (.long s t) = (p, n) := ⟨_, _, rfl⟩
      have hls : longShort p n = .long s t := idToPath_longShort hp
      simp [tynameToAst, hp, ptreeTyopHOL, destLf, destTokSym,
        CakeParser.destLongidT, hls]

/-- Exact port of HOL `tyname_validptree`: the converted tree is a valid
    `cmlG` tree with head `nTyOp`. HOL's two occurrences of the location type
    are independent, so `α` and `β` are separate binders. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "tyname_validptree"
  (total_function_inhabitants := [α, β])]
theorem tynameValidPtree {α β : Type} [Nonempty α] [Nonempty β]
    (id : Ident MlString MlString) (h : userExpressibleTyName id = true) :
    validPtree CakeParser.CfgGrammar.cmlGrammar (tynameToAst (loc := α) id) ∧
      treeHead (tynameToAst (loc := β) id) = .nt (.inl .nTyOp) := by
  constructor
  · cases id with
    | short n =>
        simp [tynameToAst, validPtree, treeHead,
          CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
          CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom]
    | long s t =>
        obtain ⟨p, n, hp⟩ : ∃ p n, idToPath (.long s t) = (p, n) := ⟨_, _, rfl⟩
        simp [tynameToAst, hp, validPtree, treeHead,
          CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
          CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom]
  · cases id with
    | short n => simp [tynameToAst, treeHead]
    | long s t =>
        obtain ⟨p, n, hp⟩ : ∃ p n, idToPath (.long s t) = (p, n) := ⟨_, _, rfl⟩
        simp [tynameToAst, hp, treeHead]

/-- Exact port of HOL `destTyvarPT_tyname_to_AST`: a converted type name is not
    a type variable. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "destTyvarPT_tyname_to_AST"
  (total_function_inhabitants := [loc])]
theorem destTyvarPT_tynameToAst {loc : Type} [Nonempty loc] (i : Ident MlString MlString)
    (h : userExpressibleTyName i = true) :
    destTyvarPT (tynameToAst (loc := loc) i) = (none : Option MlString) := by
  cases i with
  | short n => simp [tynameToAst, destTyvarPT]
  | long s t =>
      obtain ⟨p, n, hp⟩ : ∃ p n, idToPath (.long s t) = (p, n) := ⟨_, _, rfl⟩
      simp [tynameToAst, hp, destTyvarPT]

/-- HOL's `ARB` at a parsetree type: the value is unspecified, so any
    inhabited tree will do, and `Nonempty` is proof-irrelevant. -/
noncomputable def arbTree {loc : Type} [Nonempty loc] :
    TokenTree Nonterminal loc :=
  @holArb (TokenTree Nonterminal loc) ⟨.leaf (.tok .lparT, holArb loc)⟩

mutual
/-- Exact port of HOL `user_expressible_type_def`: the source types the
    converter accepts. HOL's `EVERY user_expressible_type` clauses are the
    `userExpressibleTypes` helper, the direct recursion of `EVERY`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "user_expressible_type_def"]
def userExpressibleType : AstT → Bool
  | .atvar _ => true
  | .atapp tys tycon => userExpressibleTypes tys && userExpressibleTyName tycon
  | .attup tys => userExpressibleTypes tys && decide (2 ≤ tys.length)
  | .atfun dty rty => userExpressibleType dty && userExpressibleType rty

/-- Flapjack mutual-recursion helper for HOL's `EVERY user_expressible_type`. -/
def userExpressibleTypes : List AstT → Bool
  | [] => true
  | ty :: tys => userExpressibleType ty && userExpressibleTypes tys
end

mutual
/-- Exact port of HOL `type_to_AST_def`: a source type as the `nType` parse
    tree, with HOL's `ARB` locations rendered by `holArb` and HOL's `ARB`
    parse-tree values (the empty `typel_to_AST` cases) by `holArb` at the tree
    type. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "type_to_AST_def"
  (total_function_inhabitants := [loc])]
noncomputable def typeToAst {loc : Type} [Nonempty loc] : AstT → TokenTree Nonterminal loc
  | .atvar s =>
      .node (.inl .nType, holArb loc)
        [.node (.inl .nPType, holArb loc)
          [.node (.inl .nDType, holArb loc)
            [.node (.inl .nTbase, holArb loc)
              [.leaf (.tok (.tyvarT s), holArb loc)]]]]
  | .atfun dty rty =>
      .node (.inl .nType, holArb loc)
        [.node (.inl .nPType, holArb loc)
          [.node (.inl .nDType, holArb loc)
            [.node (.inl .nTbase, holArb loc)
              [.leaf (.tok .lparT, holArb loc), typeToAst dty,
               .leaf (.tok .rparT, holArb loc)]]],
         .leaf (.tok .arrowT, holArb loc),
         .node (.inl .nType, holArb loc)
          [.node (.inl .nPType, holArb loc)
            [.node (.inl .nDType, holArb loc)
              [.node (.inl .nTbase, holArb loc)
                [.leaf (.tok .lparT, holArb loc), typeToAst rty,
                 .leaf (.tok .rparT, holArb loc)]]]]]
  | .atapp tys id =>
      match tys with
      | [] =>
          .node (.inl .nType, holArb loc)
            [.node (.inl .nPType, holArb loc)
              [.node (.inl .nDType, holArb loc)
                [.node (.inl .nTbase, holArb loc) [tynameToAst id]]]]
      | [ty] =>
          .node (.inl .nType, holArb loc)
            [.node (.inl .nPType, holArb loc)
              [.node (.inl .nDType, holArb loc)
                [.node (.inl .nDType, holArb loc)
                  [.node (.inl .nTbase, holArb loc)
                    [.leaf (.tok .lparT, holArb loc), typeToAst ty,
                     .leaf (.tok .rparT, holArb loc)]],
                 tynameToAst id]]]
      | ty1 :: tyrest =>
          .node (.inl .nType, holArb loc)
            [.node (.inl .nPType, holArb loc)
              [.node (.inl .nDType, holArb loc)
                [.node (.inl .nTbase, holArb loc)
                  [.leaf (.tok .lparT, holArb loc),
                   .node (.inl .nTypeList2, holArb loc)
                     [typeToAst ty1, .leaf (.tok .commaT, holArb loc),
                      typelToAst tyrest],
                   .leaf (.tok .rparT, holArb loc),
                   tynameToAst id]]]]
  | .attup tys => .node (.inl .nType, holArb loc) [typelToAstPType tys]
termination_by t => sizeOf t

/-- Flapjack mutual-recursion helper for HOL `typel_to_AST`, whose empty-list
    clause is `ARB` at the parsetree type. -/
noncomputable def typelToAst {loc : Type} [Nonempty loc] :
    List AstT → TokenTree Nonterminal loc
  | [] => arbTree
  | [ty] => .node (.inl .nTypeList1, holArb loc) [typeToAst ty]
  | ty1 :: tyrest =>
      .node (.inl .nTypeList1, holArb loc)
        [typeToAst ty1, .leaf (.tok .commaT, holArb loc), typelToAst tyrest]
termination_by l => sizeOf l

/-- Flapjack mutual-recursion helper for HOL `typel_to_AST_PType`, whose
    empty-list clause is `ARB` at the parsetree type. -/
noncomputable def typelToAstPType {loc : Type} [Nonempty loc] :
    List AstT → TokenTree Nonterminal loc
  | [] => arbTree
  | [ty] =>
      .node (.inl .nPType, holArb loc)
        [.node (.inl .nDType, holArb loc)
          [.node (.inl .nTbase, holArb loc)
            [.leaf (.tok .lparT, holArb loc), typeToAst ty,
             .leaf (.tok .rparT, holArb loc)]]]
  | ty :: tys =>
      .node (.inl .nPType, holArb loc)
        [.node (.inl .nDType, holArb loc)
          [.node (.inl .nTbase, holArb loc)
            [.leaf (.tok .lparT, holArb loc), typeToAst ty,
             .leaf (.tok .rparT, holArb loc)]],
         .leaf (.tok .starT, holArb loc),
         typelToAstPType tys]
termination_by l => sizeOf l
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Exact port of HOL `ptree_head_TOK`: a tree's head is a token exactly when
    the tree is the leaf carrying it. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "ptree_head_TOK"]
theorem treeHead_tok {α β loc : Type} (pt : Misc.Grammar.ParseTree α β loc) (sym : α) :
    (treeHead pt = .tok sym ↔ ∃ l, pt = .leaf (.tok sym, l)) ∧
      (.tok sym = treeHead pt ↔ ∃ l, pt = .leaf (.tok sym, l)) := by
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead, eq_comm]
      | nt r => simp [treeHead]
  | node rule children => simp [treeHead]

private theorem ue_atapp (tys : List AstT) (id : Ident ModN TypeN) :
    userExpressibleType (.atapp tys id) =
      (userExpressibleTypes tys && userExpressibleTyName id) := by
  rw [userExpressibleType.eq_def]

private theorem ue_attup (tys : List AstT) :
    userExpressibleType (.attup tys) =
      (userExpressibleTypes tys && decide (2 ≤ tys.length)) := by
  rw [userExpressibleType.eq_def]

private theorem ue_atfun (dty rty : AstT) :
    userExpressibleType (.atfun dty rty) =
      (userExpressibleType dty && userExpressibleType rty) := by
  rw [userExpressibleType.eq_def]

private theorem ues_nil : userExpressibleTypes [] = true := by
  rw [userExpressibleTypes.eq_def]

private theorem ues_cons (ty : AstT) (tys : List AstT) :
    userExpressibleTypes (ty :: tys) =
      (userExpressibleType ty && userExpressibleTypes tys) := by
  rw [userExpressibleTypes.eq_def]

set_option linter.unusedSimpArgs false in
/-- Exact port of HOL `types_inverted`: the conversions of expressible types
    and type lists invert their parse-tree readers, and the produced trees
    are valid `cmlG` trees with the expected heads. HOL's location type is
    generic, with its total `ARB` the reviewed `holArb`, inherited through
    `typeToAst`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "types_inverted"
  (total_function_inhabitants := [loc])]
theorem typesInverted {loc : Type} [Nonempty loc] :
    (∀ ty, userExpressibleType ty = true →
      ptreeTypeHOL .nType (typeToAst (loc := loc) ty) = some ty ∧
        validPtree CakeParser.CfgGrammar.cmlGrammar (typeToAst (loc := loc) ty) ∧
        treeHead (typeToAst (loc := loc) ty) = .nt (.inl .nType)) ∧
    (∀ tys, userExpressibleTypes tys = true ∧ tys ≠ [] →
      ptreeTypeList1HOL (typelToAst (loc := loc) tys) = some tys ∧
        validPtree CakeParser.CfgGrammar.cmlGrammar (typelToAst (loc := loc) tys) ∧
        treeHead (typelToAst (loc := loc) tys) = .nt (.inl .nTypeList1)) ∧
    (∀ tys, userExpressibleTypes tys = true ∧ tys ≠ [] →
      ptreePTypeHOL (typelToAstPType (loc := loc) tys) = some tys ∧
        validPtree CakeParser.CfgGrammar.cmlGrammar (typelToAstPType (loc := loc) tys) ∧
        treeHead (typelToAstPType (loc := loc) tys) = .nt (.inl .nPType)) := by
  let m1 : AstT → Prop := fun ty => userExpressibleType ty = true →
    ptreeTypeHOL .nType (typeToAst (loc := loc) ty) = some ty ∧
      validPtree CakeParser.CfgGrammar.cmlGrammar (typeToAst (loc := loc) ty) ∧
      treeHead (typeToAst (loc := loc) ty) = .nt (.inl .nType)
  let m2 : List AstT → Prop := fun tys => userExpressibleTypes tys = true ∧ tys ≠ [] →
    ptreePTypeHOL (typelToAstPType (loc := loc) tys) = some tys ∧
      validPtree CakeParser.CfgGrammar.cmlGrammar (typelToAstPType (loc := loc) tys) ∧
      treeHead (typelToAstPType (loc := loc) tys) = .nt (.inl .nPType)
  let m3 : List AstT → Prop := fun tys => userExpressibleTypes tys = true ∧ tys ≠ [] →
    ptreeTypeList1HOL (typelToAst (loc := loc) tys) = some tys ∧
      validPtree CakeParser.CfgGrammar.cmlGrammar (typelToAst (loc := loc) tys) ∧
      treeHead (typelToAst (loc := loc) tys) = .nt (.inl .nTypeList1)
  have c_atvar : ∀ s, m1 (.atvar s) := by
    intro s _
    refine ⟨?_, ?_, ?_⟩
    · rw [typeToAst.eq_def]
      simp [ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, destTyvarPT, tuplify]
    · rw [typeToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken]
    · rw [typeToAst.eq_def]
      simp [treeHead]
  have c_atfun : ∀ dty rty, m1 dty → m1 rty → m1 (.atfun dty rty) := by
    intro dty rty ihd ihr h
    simp only [ue_atfun, Bool.and_eq_true] at h
    obtain ⟨hd, hr⟩ := h
    obtain ⟨hpd, hvd, hthd⟩ := ihd hd
    obtain ⟨hpr, hvr, hthr⟩ := ihr hr
    refine ⟨?_, ?_, ?_⟩
    · rw [typeToAst.eq_def]
      simp [ptreeTypeHOL, ptreePTypeHOL, tokcheckHOL, destLf, destTokSym, tuplify,
        hpd, hpr]
    · rw [typeToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hvd, hvr, hthd, hthr]
    · rw [typeToAst.eq_def]
      simp [treeHead]
  have c_atapp0 : ∀ id, m1 (.atapp [] id) := by
    intro id h
    simp only [ue_atapp, ues_nil, Bool.and_eq_true] at h
    obtain ⟨-, hid⟩ := h
    have hty := tynameInverted (loc := loc) id hid
    have hdt := destTyvarPT_tynameToAst (loc := loc) id hid
    have hvt := (tynameValidPtree (α := loc) (β := loc) id hid).1
    have hht := (tynameValidPtree (α := loc) (β := loc) id hid).2
    refine ⟨?_, ?_, ?_⟩
    · rw [typeToAst.eq_def]
      simp [ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, tuplify, hdt, hty]
    · rw [typeToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hvt, hht]
    · rw [typeToAst.eq_def]
      simp [treeHead]
  have c_atapp1 : ∀ id ty, m1 ty → m1 (.atapp [ty] id) := by
    intro id ty ih h
    simp only [ue_atapp, ues_cons, ues_nil, Bool.and_eq_true] at h
    obtain ⟨⟨hty, -⟩, hid⟩ := h
    obtain ⟨hpty, hvty, hthty⟩ := ih hty
    have htyop := tynameInverted (loc := loc) id hid
    have hvt := (tynameValidPtree (α := loc) (β := loc) id hid).1
    have hht := (tynameValidPtree (α := loc) (β := loc) id hid).2
    refine ⟨?_, ?_, ?_⟩
    · rw [typeToAst.eq_def]
      simp [ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, tokcheckHOL, destLf, destTokSym,
        tuplify, hpty, htyop]
    · rw [typeToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hvty, hvt, hthty, hht]
    · rw [typeToAst.eq_def]
      simp [treeHead]
  have c_atapp2 : ∀ id ty1 tyrest, tyrest ≠ [] → m1 ty1 → m3 tyrest →
      m1 (.atapp (ty1 :: tyrest) id) := by
    intro id ty1 tyrest hne ih1 ih3 h
    simp only [ue_atapp, ues_cons, ues_nil, Bool.and_eq_true] at h
    obtain ⟨⟨hty1, htys⟩, hid⟩ := h
    obtain ⟨hp1, hv1, hth1⟩ := ih1 hty1
    obtain ⟨hpl, hvl, hthl⟩ := ih3 ⟨htys, hne⟩
    have htyop := tynameInverted (loc := loc) id hid
    have hvt := (tynameValidPtree (α := loc) (β := loc) id hid).1
    have hht := (tynameValidPtree (α := loc) (β := loc) id hid).2
    refine ⟨?_, ?_, ?_⟩
    · rw [typeToAst.eq_def]
      simp [ptreeTypeHOL, ptreePTypeHOL, ptreeTypelist2HOL, ptreeTypeList1HOL,
        ptreeUQTyopHOL, tokcheckHOL, destLf, destTokSym, tuplify, hp1, hpl, htyop]
    · rw [typeToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hv1, hvl, hvt, hth1, hthl, hht]
    · rw [typeToAst.eq_def]
      simp [treeHead]
  have c_attup : ∀ tys, m2 tys → m1 (.attup tys) := by
    intro tys ih h
    simp only [ue_attup, Bool.and_eq_true] at h
    obtain ⟨htys, hlen⟩ := h
    rw [decide_eq_true_eq] at hlen
    rcases tys with _ | ⟨a, r⟩
    · simp at hlen
    · rcases r with _ | ⟨b, rest⟩
      · simp at hlen
      · obtain ⟨hpp, hvp, hthp⟩ := ih ⟨htys, by simp⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [typeToAst.eq_def]
          simp [ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, tuplify, hpp]
        · rw [typeToAst.eq_def]
          simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
            CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
            CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
            CakeParser.PegChecks.evalToken, hvp, hthp]
        · rw [typeToAst.eq_def]
          simp [treeHead]
  have c2_nil : m2 [] := by
    intro h
    exact absurd rfl h.2
  have c2_single : ∀ ty, m1 ty → m2 [ty] := by
    intro ty ih h
    obtain ⟨h1, -⟩ := h
    simp only [ues_cons, ues_nil, Bool.and_eq_true] at h1
    obtain ⟨hty, -⟩ := h1
    obtain ⟨hpt, hvt, htht⟩ := ih hty
    refine ⟨?_, ?_, ?_⟩
    · rw [typelToAstPType.eq_def]
      simp [ptreePTypeHOL, ptreeTypeHOL, ptreeUQTyopHOL, tokcheckHOL, destLf, destTokSym,
        hpt]
    · rw [typelToAstPType.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hvt, htht]
    · rw [typelToAstPType.eq_def]
      simp [treeHead]
  have c2_cons : ∀ ty1 tyrest, tyrest ≠ [] → m1 ty1 → m2 tyrest →
      m2 (ty1 :: tyrest) := by
    intro ty1 tyrest hne ih1 ih2 h
    obtain ⟨h1, -⟩ := h
    simp only [ues_cons, ues_nil, Bool.and_eq_true] at h1
    obtain ⟨hty1, htys⟩ := h1
    obtain ⟨hp1, hv1, hth1⟩ := ih1 hty1
    obtain ⟨hpp, hvp, hthp⟩ := ih2 ⟨htys, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [typelToAstPType.eq_def]
      simp [ptreePTypeHOL, ptreeTypeHOL, ptreeUQTyopHOL, tokcheckHOL, destLf, destTokSym,
        hp1, hpp]
    · rw [typelToAstPType.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hv1, hvp, hth1, hthp]
    · rw [typelToAstPType.eq_def]
      simp [treeHead]
  have c3_nil : m3 [] := by
    intro h
    exact absurd rfl h.2
  have c3_single : ∀ ty, m1 ty → m3 [ty] := by
    intro ty ih h
    obtain ⟨h1, -⟩ := h
    simp only [ues_cons, ues_nil, Bool.and_eq_true] at h1
    obtain ⟨hty, -⟩ := h1
    obtain ⟨hpt, hvt, htht⟩ := ih hty
    refine ⟨?_, ?_, ?_⟩
    · rw [typelToAst.eq_def]
      simp [ptreeTypeList1HOL, ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, tokcheckHOL,
        destLf, destTokSym, hpt]
    · rw [typelToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hvt, htht]
    · rw [typelToAst.eq_def]
      simp [treeHead]
  have c3_cons : ∀ ty1 tyrest, tyrest ≠ [] → m1 ty1 → m3 tyrest →
      m3 (ty1 :: tyrest) := by
    intro ty1 tyrest hne ih1 ih3 h
    obtain ⟨h1, -⟩ := h
    simp only [ues_cons, ues_nil, Bool.and_eq_true] at h1
    obtain ⟨hty1, htys⟩ := h1
    obtain ⟨hp1, hv1, hth1⟩ := ih1 hty1
    obtain ⟨hpl, hvl, hthl⟩ := ih3 ⟨htys, hne⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [typelToAst.eq_def]
      simp [ptreeTypeList1HOL, ptreeTypeHOL, ptreePTypeHOL, ptreeUQTyopHOL, tokcheckHOL,
        destLf, destTokSym, hp1, hpl]
    · rw [typelToAst.eq_def]
      simp [validPtree.eq_1, validPtree.eq_2, treeHead.eq_1, treeHead.eq_2,
        CakeParser.CfgGrammar.lookup_nonterminal, CakeParser.CfgGrammar.productions,
        CakeParser.CfgGrammar.matchesProduction, CakeParser.CfgGrammar.matchesAtom,
        CakeParser.PegChecks.evalToken, hv1, hvl, hth1, hthl]
    · rw [typelToAst.eq_def]
      simp [treeHead]
  refine ⟨?_, ?_, ?_⟩
  · intro ty h
    exact typeToAst.induct m1 m2 m3 c_atvar c_atfun c_atapp0 c_atapp1 c_atapp2 c_attup
      c2_nil c2_single c2_cons c3_nil c3_single c3_cons ty h
  · intro tys h
    exact typelToAst.induct m1 m2 m3 c_atvar c_atfun c_atapp0 c_atapp1 c_atapp2 c_attup
      c2_nil c2_single c2_cons c3_nil c3_single c3_cons tys h
  · intro tys h
    exact typelToAstPType.induct m1 m2 m3 c_atvar c_atfun c_atapp0 c_atapp1 c_atapp2 c_attup
      c2_nil c2_single c2_cons c3_nil c3_single c3_cons tys h

/-- Exact port of HOL `type_to_AST_injection`: the conversion is injective on
    the expressible types, whose trees are valid `cmlG` trees with head
    `nTyOp`. HOL's `INJ f {t | P t} {a | Q a}` is rendered as the pointwise
    domain premise with the range condition and the injectivity clause. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "type_to_AST_injection"
  (total_function_inhabitants := [loc])]
theorem typeToAst_injection {loc : Type} [Nonempty loc] :
    ∀ t, userExpressibleType t = true →
      (validPtree CakeParser.CfgGrammar.cmlGrammar (typeToAst (loc := loc) t) ∧
        treeHead (typeToAst (loc := loc) t) = .nt (.inl .nType)) ∧
      ∀ t', userExpressibleType t' = true →
        typeToAst (loc := loc) t = typeToAst (loc := loc) t' → t = t' := by
  intro t h
  obtain ⟨hpt, hval, hhead⟩ := (typesInverted (loc := loc)).1 t h
  refine ⟨⟨hval, hhead⟩, ?_⟩
  intro t' h' heq
  obtain ⟨hpt', _, _⟩ := (typesInverted (loc := loc)).1 t' h'
  rw [heq] at hpt
  exact Option.some.inj (hpt.symm.trans hpt')

/-- Port of HOL `ptree_Type_surjection`: every expressible type has a valid
    `cmlG` tree with head `nTyOp` that reads back to it. Tag withheld: the
    statement itself names no reviewed total-function rendering, so its
    `Nonempty loc` instance is a proof-only rendering inherited through
    `typeToAst`, and the `inherited_from` route requires the producer to
    occur in the declaration's own signature. -/
theorem ptreeType_surjection {loc : Type} [Nonempty loc] (t : AstT)
    (h : userExpressibleType t = true) :
    ∃ pt : TokenTree Nonterminal loc, validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nType) ∧ ptreeTypeHOL .nType pt = some t := by
  obtain ⟨hpt, hval, hhead⟩ := (typesInverted (loc := loc)).1 t h
  exact ⟨typeToAst (loc := loc) t, hval, hhead, hpt⟩

/-- Exact port of HOL `tuplify_OK`: a non-empty type list has a tuple
    representative, and an expressible list has an expressible one. HOL's
    `EVERY user_expressible_type` is the `userExpressibleTypes` helper. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "tuplify_OK"]
theorem tuplify_ok (tl : List AstT) (h : tl ≠ []) :
    ∃ t, tuplify tl = some t ∧
      (userExpressibleTypes tl = true → userExpressibleType t = true) := by
  rcases tl with _ | ⟨hd, tl0⟩
  · simp at h
  · rcases tl0 with _ | ⟨b, rest⟩
    · refine ⟨hd, rfl, ?_⟩
      intro hh
      rw [ues_cons, ues_nil] at hh
      simpa using hh
    · refine ⟨.attup (hd :: b :: rest), rfl, ?_⟩
      intro hh
      rw [ue_attup, hh]
      simp

private theorem matchesProduction_length :
    ∀ (p : List CakeParser.CfgGrammar.Atom) (rhs : List (Symbol Token Nonterminal)),
      CakeParser.CfgGrammar.matchesProduction p rhs = true → p.length = rhs.length := by
  intro p
  induction p with
  | nil =>
      intro rhs h
      cases rhs with
      | nil => rfl
      | cons _ _ => simp [CakeParser.CfgGrammar.matchesProduction] at h
  | cons a p' ih =>
      intro rhs h
      cases rhs with
      | nil => simp [CakeParser.CfgGrammar.matchesProduction] at h
      | cons b rhs' =>
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at h
          have := ih rhs' h.2
          simp only [List.length_cons]
          omega

private theorem matchesAtom_anyAlpha {sym : Symbol Token Nonterminal} :
    CakeParser.CfgGrammar.matchesAtom .anyAlpha sym = true →
      ∃ s : MlString, sym = .tok (.alphaT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals simp [CakeParser.CfgGrammar.matchesAtom]
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom]

private theorem matchesAtom_anySymbol {sym : Symbol Token Nonterminal} :
    CakeParser.CfgGrammar.matchesAtom .anySymbol sym = true →
      ∃ s : MlString, sym = .tok (.symbolT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals simp [CakeParser.CfgGrammar.matchesAtom]
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom]

/-- Exact port of HOL `UQTyOp_OK`: a valid `cmlG` tree with head `nUQTyOp`
    reads back as an unqualified type operator. HOL's three-part premise is
    kept as one hypothesis. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "UQTyOp_OK"]
theorem uqTyop_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nUQTyOp) ∧ toks.map .tok = treeFringe pt) :
    ∃ utyop : MlString, ptreeUQTyopHOL pt = some utyop := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨prods, hlook, hmem⟩ := hval.1
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nUQTyOp).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.anyAlpha]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.anySymbol]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      have hchild : ∃ s : MlString,
          treeHead child = .tok (.alphaT s) ∨ treeHead child = .tok (.symbolT s) := by
        rcases hmem with hm | hm
        · simp [CakeParser.CfgGrammar.matchesProduction] at hm
          exact (matchesAtom_anyAlpha hm).imp fun s hs => Or.inl hs
        · simp [CakeParser.CfgGrammar.matchesProduction] at hm
          exact (matchesAtom_anySymbol hm).imp fun s hs => Or.inr hs
      obtain ⟨s, hs | hs⟩ := hchild
      · have hleaf : ∃ l', child = .leaf (.tok (.alphaT s), l') :=
          (treeHead_tok child (.alphaT s)).1.mp hs
        obtain ⟨l', rfl⟩ := hleaf
        simp [ptreeUQTyopHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destSymbolT, CakeParser.destAlphaT]
      · have hleaf : ∃ l', child = .leaf (.tok (.symbolT s), l') :=
          (treeHead_tok child (.symbolT s)).1.mp hs
        obtain ⟨l', rfl⟩ := hleaf
        simp [ptreeUQTyopHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destSymbolT, CakeParser.destAlphaT]

private theorem matchesAtom_nonterminal {n : Nonterminal} {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.nonterminal n) sym = true) : sym = .nt (.inl n) := by
  cases sym with
  | tok t =>
      cases t
      all_goals simp [CakeParser.CfgGrammar.matchesAtom] at h
  | nt r =>
      cases r with
      | inl n' =>
          simp only [CakeParser.CfgGrammar.matchesAtom, decide_eq_true_eq] at h
          rw [h]
      | inr k => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_anyLongid {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom .anyLongid sym = true) :
      ∃ p : Path, ∃ s : MlString, sym = .tok (.longidT p s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, _, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- Exact port of HOL `TyOp_OK`: a valid `cmlG` tree with head `nTyOp` reads
    back as an expressible type operator, through either the qualified
    `LongidT` leaf or the `UQTyOp` child. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TyOp_OK"]
theorem tyOp_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTyOp) ∧ toks.map .tok = treeFringe pt) :
    ∃ tyop : Ident MlString MlString,
      ptreeTyopHOL pt = some tyop ∧ userExpressibleTyName tyop = true := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨prods, hlook, hmem⟩ := hval.1
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTyOp).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nUQTyOp]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.anyLongid]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      rcases hmem with hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead child = .nt (.inl .nUQTyOp) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hvalc : validPtree CakeParser.CfgGrammar.cmlGrammar child := hval.2 child (by simp)
        have hfrc : toks.map .tok = treeFringe child := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨utyop, hu⟩ := uqTyop_ok child toks ⟨hvalc, hth, hfrc⟩
        have hnone : Misc.Grammar.destLf child = none := by
          cases child with
          | node _ _ => rfl
          | leaf entry =>
              obtain ⟨s, l'⟩ := entry
              simp only [treeFringe] at hfrc
              cases s with
              | tok t => simp [treeHead] at hth
              | nt r =>
                  cases toks with
                  | nil => simp at hfrc
                  | cons t ts => simp at hfrc
        refine ⟨.short utyop, ?_, rfl⟩
        simp [ptreeTyopHOL, hnone, hu]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨p, s, hs⟩ := matchesAtom_anyLongid (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.longidT p s)).1.mp hs
        refine ⟨longShort p s, ?_, rfl⟩
        simp [ptreeTyopHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destLongidT]

private theorem matchesAtom_check_isTyvar {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isTyvar) sym = true) :
      ∃ s : MlString, sym = .tok (.tyvarT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- Exact port of HOL `TyvarN_OK`: a valid `cmlG` tree with head `nTyvarN`
    reads back as a type variable. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TyvarN_OK"]
theorem tyvarN_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTyvarN) ∧ toks.map .tok = treeFringe pt) :
    ∃ tyvn : MlString, ptreeTyvarNHOL pt = some tyvn := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨prods, hlook, hmem⟩ := hval.1
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTyvarN).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isTyvar]
          (children.map treeHead) hmem
        simp only [List.length_cons, List.length_nil] at h
        omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      simp only [CakeParser.CfgGrammar.matchesProduction] at hmem
      obtain ⟨s, hs⟩ := matchesAtom_check_isTyvar (by simpa using hmem)
      obtain ⟨l', rfl⟩ := (treeHead_tok child (.tyvarT s)).1.mp hs
      refine ⟨s, ?_⟩
      simp [ptreeTyvarNHOL, Misc.Grammar.destTyvarPT]

private theorem matchesAtom_terminal {t : Token} {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.terminal t) sym = true) : sym = .tok t := by
  cases sym with
  | tok tk =>
      simp only [CakeParser.CfgGrammar.matchesAtom, decide_eq_true_eq] at h
      rw [← h]
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- A list whose `map` is a concatenation splits into a preimage prefix and
    suffix, matching HOL's `MAP_EQ_APPEND` rewrites. -/
private theorem map_eq_append_split {α β : Type} (f : α → β) :
    ∀ (l : List α) (a b : List β), l.map f = a ++ b →
      ∃ l1 l2, l = l1 ++ l2 ∧ l1.map f = a ∧ l2.map f = b := by
  intro l a
  induction a generalizing l with
  | nil =>
      intro b h
      exact ⟨[], l, by simp, rfl, h⟩
  | cons a0 a' ih =>
      intro b h
      cases l with
      | nil => simp at h
      | cons x xs =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
          obtain ⟨h1, h2⟩ := h
          obtain ⟨l1, l2, hl, hl1, hl2⟩ := ih xs b h2
          exact ⟨x :: l1, l2, by simp [hl], by simp [h1, hl1], hl2⟩

/-- The comma-separated type-variable list reader, by structural induction on
    the tree. HOL's `MAP_EQ_APPEND` split of the token list is
    `map_eq_append_split`, and the recursive front tree's fringe comes from
    the same split. -/
private theorem tyvarList_ok_aux :
    ∀ pt : Mlptree,
      validPtree CakeParser.CfgGrammar.cmlGrammar pt →
      treeHead pt = .nt (.inl .nTyVarList) →
      ∀ toks : List Token, toks.map .tok = treeFringe pt →
      ∃ tyvnms : List MlString,
        ptreeLinfixHOL .nTyVarList .commaT ptreeTyvarNHOL pt = some tyvnms := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => validPtree CakeParser.CfgGrammar.cmlGrammar pt →
      treeHead pt = .nt (.inl .nTyVarList) →
      ∀ toks : List Token, toks.map .tok = treeFringe pt →
      ∃ tyvnms : List MlString,
        ptreeLinfixHOL .nTyVarList .commaT ptreeTyvarNHOL pt = some tyvnms)
    (motive_2 := fun ts => ∀ t, t ∈ ts → validPtree CakeParser.CfgGrammar.cmlGrammar t →
      treeHead t = .nt (.inl .nTyVarList) →
      ∀ toks : List Token, toks.map .tok = treeFringe t →
      ∃ tyvnms : List MlString,
        ptreeLinfixHOL .nTyVarList .commaT ptreeTyvarNHOL t = some tyvnms)
    ?_ ?_ ?_ ?_ pt
  · intro p _ hhead toks hfr
    obtain ⟨s, l⟩ := p
    cases s with
    | tok t => simp [treeHead] at hhead
    | nt r =>
        simp only [treeHead, Symbol.nt.injEq] at hhead
        subst hhead
        simp only [treeFringe] at hfr
        cases toks with
        | nil => simp at hfr
        | cons t ts => simp at hfr
  · intro n children ih hval hhead toks hfr
    obtain ⟨r, l⟩ := n
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nTyVarList).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hmem
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
    rcases hmem with hm | hm
    · have hlen : (children.map treeHead).length = 1 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nTyvarN]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil] at h
        omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction] at hm
      have hth : treeHead child = .nt (.inl .nTyvarN) :=
        matchesAtom_nonterminal (by simpa using hm)
      have hvalc : validPtree CakeParser.CfgGrammar.cmlGrammar child := hchildren child (by simp)
      have hfrc : toks.map .tok = treeFringe child := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨tyvn, htyv⟩ := tyvarN_ok child toks ⟨hvalc, hth, hfrc⟩
      refine ⟨[tyvn], ?_⟩
      rw [ptreeLinfixHOL.eq_def]
      simp [htyv]
    · have hlen : (children.map treeHead).length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nTyVarList,
           CakeParser.CfgGrammar.Atom.terminal .commaT,
           CakeParser.CfgGrammar.Atom.nonterminal .nTyvarN]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil] at h
        omega
      obtain ⟨x, opPt, pt', rfl⟩ : ∃ x opPt pt', children = [x, opPt, pt'] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨c, rest'⟩
            · simp at hlen
            · have h0 : rest' = [] := by simpa using hlen
              subst h0
              exact ⟨a, b, c, rfl⟩
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hx, hop, hlast⟩ := hm
      have hthx : treeHead x = .nt (.inl .nTyVarList) :=
        matchesAtom_nonterminal (by simpa using hx)
      have hthop : treeHead opPt = .tok .commaT := matchesAtom_terminal hop
      have hthlast : treeHead pt' = .nt (.inl .nTyvarN) :=
        matchesAtom_nonterminal (by simpa using hlast)
      obtain ⟨l', rfl⟩ := (treeHead_tok opPt .commaT).1.mp hthop
      have hfr' : toks.map .tok = treeFringe x ++ ([.tok .commaT] ++ treeFringe pt') := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe x) ([.tok .commaT] ++ treeFringe pt') hfr'
      obtain ⟨u1, u2, _, hu1, hu2⟩ :=
        map_eq_append_split .tok t2 [.tok .commaT] (treeFringe pt') ht2
      have hu1' : u1 = [.commaT] := by
        cases u1 with
        | nil => simp at hu1
        | cons c cs =>
            cases cs with
            | nil => simpa using hu1
            | cons _ _ => simp at hu1
      subst hu1'
      obtain ⟨front, hfront⟩ := ih x (by simp) (hchildren x (by simp)) hthx t1 ht1
      obtain ⟨tyvn, htyv⟩ := tyvarN_ok pt' u2 ⟨hchildren pt' (by simp), hthlast, hu2⟩
      refine ⟨front ++ [tyvn], ?_⟩
      rw [ptreeLinfixHOL.eq_def]
      simp [tokcheckHOL, destLf, destTokSym, hfront, htyv]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `TyVarList_OK`: a valid `cmlG` tree with head
    `nTyVarList` reads back as a comma-separated list of type variables. HOL's
    three-part premise is kept as one hypothesis, and `pt` is at HOL's own
    `mlptree` (location `locs`), as the typed capture shows. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TyVarList_OK"]
theorem tyVarList_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTyVarList) ∧ toks.map .tok = treeFringe pt) :
    ∃ tyvnms : List MlString,
      ptreeLinfixHOL .nTyVarList .commaT ptreeTyvarNHOL pt = some tyvnms :=
  tyvarList_ok_aux pt h.1 h.2.1 toks h.2.2

/-- Exact port of HOL `TypeName_OK`: a valid `cmlG` tree with head `nTypeName`
    reads back as its type-variable list and type name. HOL's three-part premise
    is kept as one hypothesis, and `pt` is at HOL's own `mlptree` (location
    `locs`), as the typed capture shows. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TypeName_OK"]
theorem typeName_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTypeName) ∧ toks.map .tok = treeFringe pt) :
    ∃ tn : List MlString × MlString, ptreeTypeNameHOL pt = some tn := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTypeName).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      rcases hmem with hm | hm | hm
      · have hlen : (children.map treeHead).length = 1 := by
          have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nUQTyOp]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead child = .nt (.inl .nUQTyOp) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hvalc : validPtree CakeParser.CfgGrammar.cmlGrammar child := hchildren child (by simp)
        have hfrc : toks.map .tok = treeFringe child := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨opn, hop⟩ := uqTyop_ok child toks ⟨hvalc, hth, hfrc⟩
        refine ⟨([], opn), ?_⟩
        rw [ptreeTypeNameHOL.eq_def]
        simp [hop]
      · have hlen : (children.map treeHead).length = 4 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .lparT,
             CakeParser.CfgGrammar.Atom.nonterminal .nTyVarList,
             CakeParser.CfgGrammar.Atom.terminal .rparT,
             CakeParser.CfgGrammar.Atom.nonterminal .nUQTyOp]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        obtain ⟨lp, tyvl, rp, opt, rfl⟩ : ∃ lp tyvl rp opt, children = [lp, tyvl, rp, opt] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest⟩
            · simp at hlen
            · rcases rest with _ | ⟨c, rest⟩
              · simp at hlen
              · rcases rest with _ | ⟨d, rest'⟩
                · simp only [List.map_cons, List.map_nil, List.length_cons,
                    List.length_nil] at hlen
                  omega
                · have h0 : rest' = [] := by
                    simp only [List.map_cons, List.length_cons, List.length_map] at hlen
                    exact List.eq_nil_of_length_eq_zero (by omega)
                  subst h0
                  exact ⟨a, b, c, d, rfl⟩
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
        obtain ⟨hlp, htvl, hrp, hopt⟩ := hm
        have hthlp : treeHead lp = .tok .lparT := matchesAtom_terminal hlp
        have hthtvl : treeHead tyvl = .nt (.inl .nTyVarList) :=
          matchesAtom_nonterminal (by simpa using htvl)
        have hthrp : treeHead rp = .tok .rparT := matchesAtom_terminal hrp
        have hthopt : treeHead opt = .nt (.inl .nUQTyOp) :=
          matchesAtom_nonterminal (by simpa using hopt)
        obtain ⟨lploc, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
        obtain ⟨rploc, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
        have hfr' : toks.map .tok =
            [.tok .lparT] ++ (treeFringe tyvl ++ ([.tok .rparT] ++ treeFringe opt)) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨t1, r1, _, ht1, hr1⟩ :=
          map_eq_append_split .tok toks [.tok .lparT]
            (treeFringe tyvl ++ ([.tok .rparT] ++ treeFringe opt)) hfr'
        obtain ⟨t2, r2, _, ht2, hr2⟩ :=
          map_eq_append_split .tok r1 (treeFringe tyvl)
            ([.tok .rparT] ++ treeFringe opt) hr1
        obtain ⟨t3, t4, _, ht3, ht4⟩ :=
          map_eq_append_split .tok r2 [.tok .rparT] (treeFringe opt) hr2
        have hvaltvl : validPtree CakeParser.CfgGrammar.cmlGrammar tyvl := hchildren tyvl (by simp)
        have hvalopt : validPtree CakeParser.CfgGrammar.cmlGrammar opt := hchildren opt (by simp)
        obtain ⟨tyvnms, htyv⟩ := tyVarList_ok tyvl t2 ⟨hvaltvl, hthtvl, ht2⟩
        obtain ⟨opn, hop⟩ := uqTyop_ok opt t4 ⟨hvalopt, hthopt, ht4⟩
        refine ⟨(tyvnms, opn), ?_⟩
        rw [ptreeTypeNameHOL.eq_def]
        simp [tokcheckHOL, destLf, destTokSym, htyv, hop]
      · have hlen : (children.map treeHead).length = 2 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check .isTyvar,
             CakeParser.CfgGrammar.Atom.nonterminal .nUQTyOp]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        obtain ⟨sym, opt, rfl⟩ : ∃ sym opt, children = [sym, opt] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · simp at hlen
            · have h0 : rest' = [] := by
                simp only [List.map_cons, List.length_cons, List.length_map] at hlen
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst h0
              exact ⟨a, b, rfl⟩
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
        obtain ⟨hsym, hopt⟩ := hm
        obtain ⟨s, hsym'⟩ := matchesAtom_check_isTyvar hsym
        have hthopt : treeHead opt = .nt (.inl .nUQTyOp) :=
          matchesAtom_nonterminal (by simpa using hopt)
        obtain ⟨symloc, rfl⟩ := (treeHead_tok sym (.tyvarT s)).1.mp hsym'
        have hvalopt : validPtree CakeParser.CfgGrammar.cmlGrammar opt := hchildren opt (by simp)
        have hfr' : toks.map .tok = [.tok (.tyvarT s)] ++ treeFringe opt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨t1, t2, _, ht1, ht2⟩ :=
          map_eq_append_split .tok toks [.tok (.tyvarT s)] (treeFringe opt) hfr'
        obtain ⟨opn, hop⟩ := uqTyop_ok opt t2 ⟨hvalopt, hthopt, ht2⟩
        refine ⟨([s], opn), ?_⟩
        rw [ptreeTypeNameHOL.eq_def]
        simp [destTyvarPT, hop]

private theorem matchesAtom_check_alpha {p : CakeParser.PegChecks.AlphaCheck}
    {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check (.alpha p)) sym = true) :
      ∃ s : MlString, sym = .tok (.alphaT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_symbol {p : CakeParser.PegChecks.SymbolCheck}
    {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check (.symbol p)) sym = true) :
      ∃ s : MlString, sym = .tok (.symbolT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_longid {p : CakeParser.PegChecks.LongidCheck}
    {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check (.longid p)) sym = true) :
      ∃ path : Path, ∃ s : MlString, sym = .tok (.longidT path s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, _, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- Exact port of HOL `V_OK`: a valid `cmlG` tree with head `nV` reads back as
    a short variable name. HOL's three-part premise is kept as one hypothesis. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "V_OK"]
theorem v_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nV) ∧ toks.map .tok = treeFringe pt) :
    ∃ i : MlString, ptreeVHOL pt = some i := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nV).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm
        · have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.alpha .lowerInitialNotReserved)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.symbol .validPrefix)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      rcases hmem with hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_alpha (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.alphaT s)).1.mp hs
        refine ⟨s, ?_⟩
        simp [ptreeVHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destAlphaT]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_symbol (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
        refine ⟨s, ?_⟩
        simp [ptreeVHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destAlphaT, CakeParser.destSymbolT]

/-- Exact port of HOL `UQConstructorName_OK`: a valid `cmlG` tree with head
    `nUQConstructorName` reads back as an unqualified constructor name. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "UQConstructorName_OK"]
theorem uqConstructorName_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nUQConstructorName) ∧ toks.map .tok = treeFringe pt) :
    ∃ i : MlString, ptreeUQConstructorNameHOL pt = some i := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nUQConstructorName).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check (.alpha .upperInitial)]
          (children.map treeHead) hmem
        simp only [List.length_cons, List.length_nil] at h
        omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      simp only [CakeParser.CfgGrammar.matchesProduction] at hmem
      obtain ⟨s, hs⟩ := matchesAtom_check_alpha (by simpa using hmem)
      obtain ⟨l', rfl⟩ := (treeHead_tok child (.alphaT s)).1.mp hs
      refine ⟨s, ?_⟩
      simp [ptreeUQConstructorNameHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
        CakeParser.destAlphaT]

/-- Exact port of HOL `ConstructorName_OK`: a valid `cmlG` tree with head
    `nConstructorName` reads back as a constructor identifier, through either
    the `nUQConstructorName` child or a qualified `LongidT` leaf. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "ConstructorName_OK"]
theorem constructorName_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nConstructorName) ∧ toks.map .tok = treeFringe pt) :
    ∃ i : Ident MlString MlString, ptreeConstructorNameHOL pt = some i := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nConstructorName).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm
        · have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nUQConstructorName]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.longid .ctorUpperInitial)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      rcases hmem with hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead child = .nt (.inl .nUQConstructorName) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hvalc : validPtree CakeParser.CfgGrammar.cmlGrammar child := hchildren child (by simp)
        have hfrc : toks.map .tok = treeFringe child := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        have hnone : Misc.Grammar.destLf child = none := by
          cases child with
          | node _ _ => rfl
          | leaf entry =>
              obtain ⟨s', l'⟩ := entry
              simp only [treeFringe] at hfrc
              cases s' with
              | tok t => simp [treeHead] at hth
              | nt r =>
                  cases toks with
                  | nil => simp at hfrc
                  | cons t ts => simp at hfrc
        obtain ⟨s, hs⟩ := uqConstructorName_ok child toks ⟨hvalc, hth, hfrc⟩
        refine ⟨.short s, ?_⟩
        simp [ptreeConstructorNameHOL.eq_def, hnone, hs]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨path, s, hs⟩ := matchesAtom_check_longid (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.longidT path s)).1.mp hs
        refine ⟨longShort path s, ?_⟩
        simp [ptreeConstructorNameHOL.eq_def, ptreeUQConstructorNameHOL.eq_def,
          Misc.Grammar.destLf, Misc.Grammar.destTokSym, CakeParser.destLongidT]

/-- Exact port of HOL `FQV_OK`: a valid `cmlG` tree with head `nFQV` reads back
    as a (possibly qualified) variable identifier, through either the `nV`
    child or a qualified `LongidT` leaf. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "FQV_OK"]
theorem fqv_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nFQV) ∧ toks.map .tok = treeFringe pt) :
    ∃ i : Ident MlString MlString, ptreeFQVHOL pt = some i := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nFQV).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nV]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.longid .tailNonemptyHeadAlphaNotUpper)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      rcases hmem with hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead child = .nt (.inl .nV) := matchesAtom_nonterminal (by simpa using hm)
        have hvalc : validPtree CakeParser.CfgGrammar.cmlGrammar child := hchildren child (by simp)
        have hfrc : toks.map .tok = treeFringe child := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        have hnone : Misc.Grammar.destLf child = none := by
          cases child with
          | node _ _ => rfl
          | leaf entry =>
              obtain ⟨s', l'⟩ := entry
              simp only [treeFringe] at hfrc
              cases s' with
              | tok t => simp [treeHead] at hth
              | nt r =>
                  cases toks with
                  | nil => simp at hfrc
                  | cons t ts => simp at hfrc
        obtain ⟨s, hs⟩ := v_ok child toks ⟨hvalc, hth, hfrc⟩
        refine ⟨.short s, ?_⟩
        simp [ptreeFQVHOL.eq_def, hnone, hs]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨path, s, hs⟩ := matchesAtom_check_longid (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.longidT path s)).1.mp hs
        refine ⟨longShort path s, ?_⟩
        simp [ptreeFQVHOL.eq_def, ptreeVHOL.eq_def, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, CakeParser.destLongidT]

private theorem matchesAtom_check_opidAlpha {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .opidAlphaNonempty) sym = true) :
      ∃ s : MlString, sym = .tok (.alphaT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_opidSymbol {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .opidSymbolNonempty) sym = true) :
      ∃ s : MlString, sym = .tok (.symbolT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_opidLongid {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .opidLongidNonempty) sym = true) :
      ∃ path : Path, ∃ s : MlString, sym = .tok (.longidT path s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, _, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- `ifMHOL` with a `SOME` condition and two `SOME` branches returns `SOME`, and
    the value is one of the two branches. -/
private theorem ifMHOL_con_or_var {bM : Option Bool} (hb : ∃ b : Bool, bM = some b)
    {α : Type} {c v : α} :
    ∃ e : α, ifMHOL bM (some c) (some v) = some e ∧ (e = c ∨ e = v) := by
  obtain ⟨b, rfl⟩ := hb
  cases b
  · exact ⟨v, by simp [ifMHOL], Or.inr rfl⟩
  · exact ⟨c, by simp [ifMHOL], Or.inl rfl⟩

/-- `isSymbolicConstructor` always returns a boolean: it is a constant `SOME`. -/
private theorem isSymbolicConstructorHOL_some_bool (s : List HolChar) :
    ∃ b : Bool, isSymbolicConstructorHOL s = some b := ⟨_, rfl⟩

/-- `isConstructor` always returns a boolean: its symbolic-constructor test is a
    constant `SOME`. -/
private theorem isConstructorHOL_some_bool (s : List HolChar) :
    ∃ b : Bool, isConstructorHOL s = some b := by
  cases hc : isConstructorHOL s with
  | none =>
      simp only [isConstructorHOL, isSymbolicConstructorHOL, ifMHOL] at hc
      by_cases h : s = [58#8, 58#8]
      · simp [h] at hc
      · simp [h] at hc
  | some b => exact ⟨b, rfl⟩

/-- Exact port of HOL `OpID_OK`: a valid `cmlG` tree with head `nOpID` reads
    back as a constructor or variable expression. HOL's three-part premise is
    kept as one hypothesis; the binder order follows the typed capture (head,
    fringe, validity). -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "OpID_OK"]
theorem opID_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : treeHead pt = .nt (.inl .nOpID) ∧
      toks.map .tok = treeFringe pt ∧
      validPtree CakeParser.CfgGrammar.cmlGrammar pt) :
    ∃ astv : AstHOL.Exp,
      ptreeOpIDHOL pt = some astv ∧
        ((∃ cnm : Option (Ident MlString MlString), astv = .con cnm []) ∨
          ∃ v : Ident MlString MlString, astv = .var v) := by
  obtain ⟨hhead, hfr, hval⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nOpID).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : (children.map treeHead).length = 1 := by
        rcases hmem with hm | hm | hm | hm | hm
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .opidLongidNonempty]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .opidAlphaNonempty]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .opidSymbolNonempty]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.terminal .starT]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.terminal .equalsT]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hmem
      rcases hmem with hm | hm | hm | hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨path, s, hs⟩ := matchesAtom_check_opidLongid (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.longidT path s)).1.mp hs
        obtain ⟨b, hb⟩ := isConstructorHOL_some_bool s.explode
        simp [ptreeOpIDHOL.eq_def,
          CakeParser.destAlphaT, CakeParser.destSymbolT, CakeParser.destLongidT]
        obtain ⟨e, he, hdisj⟩ := ifMHOL_con_or_var ⟨b, hb⟩
        refine ⟨e, he, ?_⟩
        rcases hdisj with rfl | rfl
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_opidAlpha (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.alphaT s)).1.mp hs
        obtain ⟨b, hb⟩ := isConstructorHOL_some_bool s.explode
        simp [ptreeOpIDHOL.eq_def,
          CakeParser.destAlphaT, CakeParser.destSymbolT, CakeParser.destLongidT]
        obtain ⟨e, he, hdisj⟩ := ifMHOL_con_or_var ⟨b, hb⟩
        refine ⟨e, he, ?_⟩
        rcases hdisj with rfl | rfl
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_opidSymbol (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
        obtain ⟨b, hb⟩ := isSymbolicConstructorHOL_some_bool s.explode
        simp [ptreeOpIDHOL.eq_def,
          CakeParser.destAlphaT, CakeParser.destSymbolT, CakeParser.destLongidT]
        obtain ⟨e, he, hdisj⟩ := ifMHOL_con_or_var ⟨b, hb⟩
        refine ⟨e, he, ?_⟩
        rcases hdisj with rfl | rfl
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨_, rfl⟩
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hs : treeHead child = .tok .starT := matchesAtom_terminal (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child .starT).1.mp hs
        simp [ptreeOpIDHOL.eq_def,
          CakeParser.destAlphaT, CakeParser.destSymbolT, CakeParser.destLongidT, ifMHOL,
          isConstructorHOL, isSymbolicConstructorHOL, reduceIte]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hs : treeHead child = .tok .equalsT := matchesAtom_terminal (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child .equalsT).1.mp hs
        simp [ptreeOpIDHOL.eq_def,
          CakeParser.destAlphaT, CakeParser.destSymbolT, CakeParser.destLongidT, ifMHOL,
          isConstructorHOL, isSymbolicConstructorHOL, reduceIte]

/-- The first-order PEG's additive spelling is the grammar's own spelling. -/
private theorem validAddSymAlt_eq (s : List HolChar) :
    Grammar.validAddSymAlt s = Grammar.validAddSym s := by
  cases s with
  | nil => rfl
  | cons c rest => rfl

/-- Exact port of HOL `Ops_OK0`: a valid `cmlG` tree at one of the five operator
    nonterminals reads back as an operator identifier. HOL's four-part premise
    is kept as one hypothesis, with `N` listed in HOL's set as a list. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Ops_OK0"]
theorem ops_ok0 {α loc : Type} (N : Nonterminal) (pt : TokenTree Nonterminal loc)
    (toks : List Token)
    (h : N ∈ [.nMultOps, .nAddOps, .nListOps, .nRelOps, .nCompOps] ∧
      validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      toks.map .tok = treeFringe pt ∧ treeHead pt = .nt (.inl N)) :
    ∃ opv : Ident α MlString, ptreeOpHOL pt = some opv := by
  obtain ⟨hmem, hval, hfr, hhead⟩ := h
  have hN : N = .nMultOps ∨ N = .nAddOps ∨ N = .nListOps ∨ N = .nRelOps ∨ N = .nCompOps := by
    simpa using hmem
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      rcases hN with rfl | rfl | rfl | rfl | rfl
      · have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nMultOps).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        have hlen : (children.map treeHead).length = 1 := by
          rcases hm with hm | hm | hm | hm
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal (.alphaT (ofString "div"))]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal (.alphaT (ofString "mod"))]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
          · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.terminal .starT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.check (.symbol .validMult)]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        rcases hm with hm | hm | hm | hm
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ : ∃ l', child = .leaf (.tok (.alphaT (ofString "div")), l') :=
            (treeHead_tok child (.alphaT (ofString "div"))).1.mp
              (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]
          split
          · rename_i hd
            exact absurd hd (by decide)
          · exact ⟨_, rfl⟩
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ : ∃ l', child = .leaf (.tok (.alphaT (ofString "mod")), l') :=
            (treeHead_tok child (.alphaT (ofString "mod"))).1.mp
              (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ := (treeHead_tok child .starT).1.mp
            (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨s, hs⟩ := matchesAtom_check_symbol (by simpa using hm)
          obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
          have hvs : Grammar.validMultSym s.explode = true := by
            simpa only [treeHead, CakeParser.CfgGrammar.matchesAtom, Bool.and_true,
              CakeParser.PegChecks.evalToken, CakeParser.PegChecks.evalSymbol] using hm
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym, CakeParser.destSymbolT, singleSymPHOL, hvs]
      · have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nAddOps).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        have hlen : (children.map treeHead).length = 1 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.symbol .validAdd)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_symbol (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
        have hvs : Grammar.validAddSym s.explode = true := by
          have h' := hm
          simp only [treeHead, CakeParser.CfgGrammar.matchesAtom, Bool.and_true,
            CakeParser.PegChecks.evalToken, CakeParser.PegChecks.evalSymbol] at h'
          simpa [validAddSymAlt_eq] using h'
        simp [ptreeOpHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destSymbolT, singleSymPHOL, hvs]
      · have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nListOps).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        have hlen : (children.map treeHead).length = 1 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.check (.symbol .validList)]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_symbol (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
        have hvs : Grammar.validListSym s.explode = true := by
          simpa only [treeHead, CakeParser.CfgGrammar.matchesAtom, Bool.and_true,
            CakeParser.PegChecks.evalToken, CakeParser.PegChecks.evalSymbol] using hm
        simp [ptreeOpHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destSymbolT, singleSymPHOL, hvs]
      · have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nRelOps).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        have hlen : (children.map treeHead).length = 1 := by
          rcases hm with hm | hm
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.check (.symbol .validRel)]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
          · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.terminal .equalsT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        rcases hm with hm | hm
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨s, hs⟩ := matchesAtom_check_symbol (by simpa using hm)
          obtain ⟨l', rfl⟩ := (treeHead_tok child (.symbolT s)).1.mp hs
          have hvs : Grammar.validRelSym s.explode = true := by
            simpa only [treeHead, CakeParser.CfgGrammar.matchesAtom, Bool.and_true,
              CakeParser.PegChecks.evalToken, CakeParser.PegChecks.evalSymbol] using hm
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym, CakeParser.destSymbolT, singleSymPHOL, hvs]
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ := (treeHead_tok child .equalsT).1.mp
            (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]
      · have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nCompOps).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        have hlen : (children.map treeHead).length = 1 := by
          rcases hm with hm | hm
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal (.alphaT (ofString "o"))]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
          · have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal (.symbolT (ofString ":="))]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil] at h
            omega
        obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
          rcases children with _ | ⟨a, rest⟩
          · simp at hlen
          · rcases rest with _ | ⟨b, rest'⟩
            · exact ⟨a, rfl⟩
            · simp at hlen
        simp only [List.map_cons, List.map_nil] at hm
        rcases hm with hm | hm
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ : ∃ l', child = .leaf (.tok (.alphaT (ofString "o")), l') :=
            (treeHead_tok child (.alphaT (ofString "o"))).1.mp
              (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]
        · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨l', rfl⟩ : ∃ l', child = .leaf (.tok (.symbolT (ofString ":=")), l') :=
            (treeHead_tok child (.symbolT (ofString ":="))).1.mp
              (matchesAtom_terminal (by simpa using hm))
          simp [ptreeOpHOL.eq_def, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]

private theorem matchesAtom_check_isInt {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isInt) sym = true) :
      ∃ i : Int, sym = .tok (.intT i) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_isChar {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isChar) sym = true) :
      ∃ c : HolChar, sym = .tok (.charT c) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_isString {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isString) sym = true) :
      ∃ s : MlString, sym = .tok (.stringT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_isWord {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isWord) sym = true) :
      ∃ n : Nat, sym = .tok (.wordT n) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

private theorem matchesAtom_check_isFfi {sym : Symbol Token Nonterminal}
    (h : CakeParser.CfgGrammar.matchesAtom (.check .isFfi) sym = true) :
      ∃ s : MlString, sym = .tok (.ffiT s) := by
  cases sym with
  | tok t =>
      cases t
      all_goals first
        | exact ⟨_, rfl⟩
        | simp [CakeParser.CfgGrammar.matchesAtom, CakeParser.PegChecks.evalToken] at h
  | nt r => simp [CakeParser.CfgGrammar.matchesAtom] at h

/-- Exact port of HOL `Eseq_encode_OK`: a non-empty expression list encodes. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Eseq_encode_OK"]
theorem eseq_encode_ok (l : List AstHOL.Exp) (h : l ≠ []) :
    ∃ e : AstHOL.Exp, eseqEncode l = some e := by
  induction l with
  | nil => simp at h
  | cons e rest ih =>
      cases rest with
      | nil => exact ⟨e, rfl⟩
      | cons b rest' =>
          obtain ⟨x, hx⟩ := ih (by simp)
          refine ⟨.let_ none e x, ?_⟩
          simp [eseqEncode, hx]

/-- Exact port of HOL `Eliteral_OK`: a valid `cmlG` tree with head `nEliteral`
    reads back as a literal or `FFI` expression. HOL's three-part premise keeps
    HOL's order (validity, fringe, head). -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Eliteral_OK"]
theorem eliteral_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      toks.map .tok = treeFringe pt ∧ treeHead pt = .nt (.inl .nEliteral)) :
    ∃ t : AstHOL.Exp, ptreeEliteralHOL pt = some t := by
  obtain ⟨hval, hfr, hhead⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nEliteral).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : (children.map treeHead).length = 1 := by
        rcases hm with hm | hm | hm | hm | hm
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isInt]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isChar]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isString]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isWord]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
        · have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isFfi]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil] at h
          omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hm
      rcases hm with hm | hm | hm | hm | hm
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨i, hs⟩ := matchesAtom_check_isInt (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.intT i)).1.mp hs
        simp [ptreeEliteralHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destIntT]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨c, hs⟩ := matchesAtom_check_isChar (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.charT c)).1.mp hs
        simp [ptreeEliteralHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destIntT, CakeParser.destCharT]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_isString (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.stringT s)).1.mp hs
        simp [ptreeEliteralHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destIntT, CakeParser.destCharT, CakeParser.destStringT]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨n, hs⟩ := matchesAtom_check_isWord (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.wordT n)).1.mp hs
        simp [ptreeEliteralHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destIntT, CakeParser.destCharT, CakeParser.destStringT,
          CakeParser.destWordT]
      · simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_isFfi (by simpa using hm)
        obtain ⟨l', rfl⟩ := (treeHead_tok child (.ffiT s)).1.mp hs
        simp [ptreeEliteralHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          CakeParser.destIntT, CakeParser.destCharT, CakeParser.destStringT,
          CakeParser.destWordT, CakeParser.destFFIT]

/-- Exact port of HOL `StructName_OK`: a valid `cmlG` tree with head
    `nStructName` reads back as a structure name. HOL's three-part premise keeps
    HOL's order (validity, head, fringe). -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "StructName_OK"]
theorem structName_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nStructName) ∧ toks.map .tok = treeFringe pt) :
    ∃ sl : MlString, ptreeStructNameHOL pt = some sl := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nStructName).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : (children.map treeHead).length = 1 := by
        have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check (.alpha .nonempty)]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil] at h
        omega
      obtain ⟨child, rfl⟩ : ∃ child, children = [child] := by
        rcases children with _ | ⟨a, rest⟩
        · simp at hlen
        · rcases rest with _ | ⟨b, rest'⟩
          · exact ⟨a, rfl⟩
          · simp at hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction] at hm
      obtain ⟨s, hs⟩ := matchesAtom_check_alpha (by simpa using hm)
      obtain ⟨l', rfl⟩ := (treeHead_tok child (.alphaT s)).1.mp hs
      refine ⟨s, ?_⟩
      simp [ptreeStructNameHOL.eq_def, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
        CakeParser.destAlphaT]

private theorem list_eq_one {α : Type} {l : List α} (h : l.length = 1) : ∃ a, l = [a] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest'⟩
    · exact ⟨a, rfl⟩
    · simp at h

private theorem list_eq_two {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest'⟩
    · simp at h
    · have h0 : rest' = [] := by
        apply List.eq_nil_of_length_eq_zero
        simp only [List.length_cons] at h
        omega
      subst h0
      exact ⟨a, b, rfl⟩

private theorem list_eq_three {α : Type} {l : List α} (h : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest⟩
    · simp at h
    · rcases rest with _ | ⟨c, rest'⟩
      · simp at h
      · have h0 : rest' = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at h
          omega
        subst h0
        exact ⟨a, b, c, rfl⟩

private theorem list_eq_four {α : Type} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest⟩
    · simp at h
    · rcases rest with _ | ⟨c, rest⟩
      · simp at h
      · rcases rest with _ | ⟨d, rest'⟩
        · simp at h
        · have h0 : rest' = [] := by
            apply List.eq_nil_of_length_eq_zero
            simp only [List.length_cons] at h
            omega
          subst h0
          exact ⟨a, b, c, d, rfl⟩

private theorem list_eq_five {α : Type} {l : List α} (h : l.length = 5) :
    ∃ a b c d e, l = [a, b, c, d, e] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest⟩
    · simp at h
    · rcases rest with _ | ⟨c, rest⟩
      · simp at h
      · rcases rest with _ | ⟨d, rest⟩
        · simp at h
        · rcases rest with _ | ⟨e, rest'⟩
          · simp at h
          · have h0 : rest' = [] := by
              apply List.eq_nil_of_length_eq_zero
              simp only [List.length_cons] at h
              omega
            subst h0
            exact ⟨a, b, c, d, e, rfl⟩

private theorem list_eq_six {α : Type} {l : List α} (h : l.length = 6) :
    ∃ a b c d e f, l = [a, b, c, d, e, f] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest⟩
    · simp at h
    · rcases rest with _ | ⟨c, rest⟩
      · simp at h
      · rcases rest with _ | ⟨d, rest⟩
        · simp at h
        · rcases rest with _ | ⟨e, rest⟩
          · simp at h
          · rcases rest with _ | ⟨f, rest'⟩
            · simp at h
            · have h0 : rest' = [] := by
                apply List.eq_nil_of_length_eq_zero
                simp only [List.length_cons] at h
                omega
              subst h0
              exact ⟨a, b, c, d, e, f, rfl⟩

private theorem list_eq_seven {α : Type} {l : List α} (h : l.length = 7) :
    ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  rcases l with _ | ⟨a, rest⟩
  · simp at h
  · rcases rest with _ | ⟨b, rest⟩
    · simp at h
    · rcases rest with _ | ⟨c, rest⟩
      · simp at h
      · rcases rest with _ | ⟨d, rest⟩
        · simp at h
        · rcases rest with _ | ⟨e, rest⟩
          · simp at h
          · rcases rest with _ | ⟨f, rest⟩
            · simp at h
            · rcases rest with _ | ⟨g, rest'⟩
              · simp at h
              · have h0 : rest' = [] := by
                  apply List.eq_nil_of_length_eq_zero
                  simp only [List.length_cons] at h
                  omega
                subst h0
                exact ⟨a, b, c, d, e, f, g, rfl⟩

/-- A leaf whose head is a nonterminal cannot carry a token fringe. -/
private theorem leaf_nt_head_false {loc : Type} {s : Symbol Token Nonterminal} {l : loc}
    {toks : List Token} {n : Nonterminal}
    (hhead : treeHead (.leaf (s, l)) = .nt (.inl n))
    (hfr : toks.map .tok = treeFringe (.leaf (s, l))) : False := by
  cases s with
  | tok t => simp [treeHead] at hhead
  | nt r =>
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      simp only [treeFringe] at hfr
      cases toks with
      | nil => simp at hfr
      | cons t ts => simp at hfr

/-- HOL's `Type_OK0` induction: the four conjuncts are proved together over the
    tree, with `N` universally quantified inside the first conjunct. -/
private theorem type_ok0_aux {loc : Type} :
    ∀ (pt : TokenTree Nonterminal loc) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      (∀ N : Nonterminal, N ∈ [.nType, .nDType, .nTbase] ∧ treeHead pt = .nt (.inl N) →
          ∃ t : AstT, ptreeTypeHOL N pt = some t ∧ userExpressibleType t = true) ∧
      (treeHead pt = .nt (.inl .nPType) →
          ∃ tl : List AstT, ptreePTypeHOL pt = some tl ∧ tl ≠ [] ∧
            userExpressibleTypes tl = true) ∧
      (treeHead pt = .nt (.inl .nTypeList1) →
          ∃ tl : List AstT, ptreeTypeList1HOL pt = some tl ∧ userExpressibleTypes tl = true) ∧
      (treeHead pt = .nt (.inl .nTypeList2) →
          ∃ tl : List AstT, ptreeTypelist2HOL pt = some tl ∧ userExpressibleTypes tl = true) := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      (∀ N : Nonterminal, N ∈ [.nType, .nDType, .nTbase] ∧ treeHead pt = .nt (.inl N) →
          ∃ t : AstT, ptreeTypeHOL N pt = some t ∧ userExpressibleType t = true) ∧
      (treeHead pt = .nt (.inl .nPType) →
          ∃ tl : List AstT, ptreePTypeHOL pt = some tl ∧ tl ≠ [] ∧
            userExpressibleTypes tl = true) ∧
      (treeHead pt = .nt (.inl .nTypeList1) →
          ∃ tl : List AstT, ptreeTypeList1HOL pt = some tl ∧ userExpressibleTypes tl = true) ∧
      (treeHead pt = .nt (.inl .nTypeList2) →
          ∃ tl : List AstT, ptreeTypelist2HOL pt = some tl ∧ userExpressibleTypes tl = true))
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      (∀ N : Nonterminal, N ∈ [.nType, .nDType, .nTbase] ∧ treeHead t = .nt (.inl N) →
          ∃ ty : AstT, ptreeTypeHOL N t = some ty ∧ userExpressibleType ty = true) ∧
      (treeHead t = .nt (.inl .nPType) →
          ∃ tl : List AstT, ptreePTypeHOL t = some tl ∧ tl ≠ [] ∧
            userExpressibleTypes tl = true) ∧
      (treeHead t = .nt (.inl .nTypeList1) →
          ∃ tl : List AstT, ptreeTypeList1HOL t = some tl ∧ userExpressibleTypes tl = true) ∧
      (treeHead t = .nt (.inl .nTypeList2) →
          ∃ tl : List AstT, ptreeTypelist2HOL t = some tl ∧ userExpressibleTypes tl = true))
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr
    obtain ⟨s, l⟩ := p
    exact ⟨fun N h => (leaf_nt_head_false h.2 hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim⟩
  · intro rl children ih toks hval hfr
    obtain ⟨r, l⟩ := rl
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hmem⟩, hchildren⟩ := hval
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro N ⟨hN, hhead⟩
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl | rfl
      · rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nType).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hmem
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
        rcases hmem with hm | hm
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nPType]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨dt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          have hth : treeHead dt = .nt (.inl .nPType) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfrd : toks.map .tok = treeFringe dt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨dtys, hdtys, hne, hall⟩ :=
            (ih dt (by simp) toks (hchildren dt (by simp)) hfrd).2.1 hth
          obtain ⟨ty, htupl, hty⟩ := tuplify_ok dtys hne
          refine ⟨ty, ?_, hty hall⟩
          rw [ptreeTypeHOL.eq_def]
          simp [hdtys, htupl]
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPType,
               CakeParser.CfgGrammar.Atom.terminal .arrowT,
               CakeParser.CfgGrammar.Atom.nonterminal .nType]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨dt, arrowt, rt, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
          obtain ⟨hdt, harrow, hrt⟩ := hm
          have hthdt : treeHead dt = .nt (.inl .nPType) :=
            matchesAtom_nonterminal (by simpa using hdt)
          have htharrow : treeHead arrowt = .tok .arrowT :=
            matchesAtom_terminal (by simpa using harrow)
          have hthrt : treeHead rt = .nt (.inl .nType) :=
            matchesAtom_nonterminal (by simpa using hrt)
          obtain ⟨la, rfl⟩ := (treeHead_tok arrowt .arrowT).1.mp htharrow
          have hfr' : toks.map .tok = treeFringe dt ++ ([.tok .arrowT] ++ treeFringe rt) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, r1, _, ht1, hr1⟩ :=
            map_eq_append_split .tok toks (treeFringe dt) ([.tok .arrowT] ++ treeFringe rt) hfr'
          obtain ⟨_, t3, _, _, ht3⟩ :=
            map_eq_append_split .tok r1 [.tok .arrowT] (treeFringe rt) hr1
          obtain ⟨dtys, hdtys, hne, hall⟩ :=
            (ih dt (by simp) t1 (hchildren dt (by simp)) ht1).2.1 hthdt
          obtain ⟨dty, htupl, hty⟩ := tuplify_ok dtys hne
          obtain ⟨rty, hrty, hrtyE⟩ :=
            (ih rt (by simp) t3 (hchildren rt (by simp)) ht3).1 .nType ⟨by simp, hthrt⟩
          refine ⟨.atfun dty rty, ?_, ?_⟩
          · rw [ptreeTypeHOL.eq_def]
            simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hdtys, htupl, hrty]
          · simp [ue_atfun, hty hall, hrtyE]
      · rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nDType).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hmem
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
        rcases hmem with hm | hm
        · have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nDType,
               CakeParser.CfgGrammar.Atom.nonterminal .nTyOp]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨dt, opn, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
          obtain ⟨hdt, hop⟩ := hm
          have hthdt : treeHead dt = .nt (.inl .nDType) :=
            matchesAtom_nonterminal (by simpa using hdt)
          have hthop : treeHead opn = .nt (.inl .nTyOp) :=
            matchesAtom_nonterminal (by simpa using hop)
          have hfr' : toks.map .tok = treeFringe dt ++ treeFringe opn := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ :=
            map_eq_append_split .tok toks (treeFringe dt) (treeFringe opn) hfr'
          obtain ⟨dty, hdty, hdtyE⟩ :=
            (ih dt (by simp) t1 (hchildren dt (by simp)) ht1).1 .nDType ⟨by simp, hthdt⟩
          obtain ⟨opname, hopn, hopE⟩ := tyOp_ok opn t2 ⟨hchildren opn (by simp), hthop, ht2⟩
          refine ⟨.atapp [dty] opname, ?_, ?_⟩
          · rw [ptreeTypeHOL.eq_def]
            simp [hdty, hopn]
          · simp [ue_atapp, ues_cons, ues_nil, hdtyE, hopE]
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nTbase]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨bt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          have hth : treeHead bt = .nt (.inl .nTbase) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfrb : toks.map .tok = treeFringe bt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨ty, hty, htE⟩ :=
            (ih bt (by simp) toks (hchildren bt (by simp)) hfrb).1 .nTbase ⟨by simp, hth⟩
          refine ⟨ty, ?_, htE⟩
          rw [ptreeTypeHOL.eq_def]
          simp [hty]
      · rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nTbase).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hmem
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
        rcases hmem with hm | hm | hm | hm
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isTyvar]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨tv, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          obtain ⟨s, hs⟩ := matchesAtom_check_isTyvar (by simpa using hm)
          obtain ⟨lt, rfl⟩ := (treeHead_tok tv (.tyvarT s)).1.mp hs
          refine ⟨.atvar s, ?_, ?_⟩
          · rw [ptreeTypeHOL.eq_def]
            simp [Misc.Grammar.destTyvarPT]
          · rw [userExpressibleType.eq_def]
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nTyOp]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨op, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction] at hm
          have hth : treeHead op = .nt (.inl .nTyOp) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfro : toks.map .tok = treeFringe op := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          have hnone : Misc.Grammar.destTyvarPT op = none := by
            cases op with
            | node _ _ => rfl
            | leaf entry =>
                obtain ⟨s', l'⟩ := entry
                cases s' with
                | tok t => simp [treeHead] at hth
                | nt r => rfl
          obtain ⟨opname, hopn, hopE⟩ := tyOp_ok op toks ⟨hchildren op (by simp), hth, hfro⟩
          refine ⟨.atapp [] opname, ?_, ?_⟩
          · rw [ptreeTypeHOL.eq_def]
            simp [hnone, hopn]
          · simp [ue_atapp, ues_nil, hopE]
        · have hlen : children.length = 4 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lparT,
               CakeParser.CfgGrammar.Atom.nonterminal .nTypeList2,
               CakeParser.CfgGrammar.Atom.terminal .rparT,
               CakeParser.CfgGrammar.Atom.nonterminal .nTyOp]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lp, tl, rp, opn, rfl⟩ := list_eq_four hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
          obtain ⟨hlp, htl, hrp, hop⟩ := hm
          have hthlp : treeHead lp = .tok .lparT := matchesAtom_terminal (by simpa using hlp)
          have hthtl : treeHead tl = .nt (.inl .nTypeList2) :=
            matchesAtom_nonterminal (by simpa using htl)
          have hthrp : treeHead rp = .tok .rparT := matchesAtom_terminal (by simpa using hrp)
          have hthop : treeHead opn = .nt (.inl .nTyOp) :=
            matchesAtom_nonterminal (by simpa using hop)
          obtain ⟨ll, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
          obtain ⟨lr, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
          have hfr' : toks.map .tok =
              [.tok .lparT] ++ (treeFringe tl ++ ([.tok .rparT] ++ treeFringe opn)) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, r1, _, _, hr1⟩ :=
            map_eq_append_split .tok toks [.tok .lparT]
              (treeFringe tl ++ ([.tok .rparT] ++ treeFringe opn)) hfr'
          obtain ⟨t2, r2, _, ht2, hr2⟩ :=
            map_eq_append_split .tok r1 (treeFringe tl) ([.tok .rparT] ++ treeFringe opn) hr1
          obtain ⟨_, t4, _, _, ht4⟩ :=
            map_eq_append_split .tok r2 [.tok .rparT] (treeFringe opn) hr2
          obtain ⟨tylist, htylist, htlE⟩ :=
            (ih tl (by simp) t2 (hchildren tl (by simp)) ht2).2.2.2 hthtl
          obtain ⟨opname, hopn, hopE⟩ := tyOp_ok opn t4 ⟨hchildren opn (by simp), hthop, ht4⟩
          refine ⟨.atapp tylist opname, ?_, ?_⟩
          · rw [ptreeTypeHOL.eq_def]
            simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, htylist, hopn]
          · simp [ue_atapp, htlE, hopE]
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lparT,
               CakeParser.CfgGrammar.Atom.nonterminal .nType,
               CakeParser.CfgGrammar.Atom.terminal .rparT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lp, tt, rp, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
          obtain ⟨hlp, htt, hrp⟩ := hm
          have hthlp : treeHead lp = .tok .lparT := matchesAtom_terminal (by simpa using hlp)
          have hthtt : treeHead tt = .nt (.inl .nType) :=
            matchesAtom_nonterminal (by simpa using htt)
          have hthrp : treeHead rp = .tok .rparT := matchesAtom_terminal (by simpa using hrp)
          obtain ⟨ll, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
          obtain ⟨lr, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
          have hfr' : toks.map .tok = [.tok .lparT] ++ (treeFringe tt ++ [.tok .rparT]) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨_, r1, _, _, hr1⟩ :=
            map_eq_append_split .tok toks [.tok .lparT] (treeFringe tt ++ [.tok .rparT]) hfr'
          obtain ⟨t2, _, _, ht2, _⟩ :=
            map_eq_append_split .tok r1 (treeFringe tt) [.tok .rparT] hr1
          obtain ⟨ty, hty, htE⟩ :=
            (ih tt (by simp) t2 (hchildren tt (by simp)) ht2).1 .nType ⟨by simp, hthtt⟩
          refine ⟨ty, ?_, htE⟩
          rw [ptreeTypeHOL.eq_def]
          simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hty]
    · intro hhead
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nPType).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      rcases hmem with hm | hm
      · have hlen : children.length = 3 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nDType,
             CakeParser.CfgGrammar.Atom.terminal .starT,
             CakeParser.CfgGrammar.Atom.nonterminal .nPType]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨dt, st, pt2, rfl⟩ := list_eq_three hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
        obtain ⟨hdt, hst, hpt2⟩ := hm
        have hthdt : treeHead dt = .nt (.inl .nDType) :=
          matchesAtom_nonterminal (by simpa using hdt)
        have hthst : treeHead st = .tok .starT := matchesAtom_terminal (by simpa using hst)
        have hthpt2 : treeHead pt2 = .nt (.inl .nPType) :=
          matchesAtom_nonterminal (by simpa using hpt2)
        obtain ⟨ls, rfl⟩ := (treeHead_tok st .starT).1.mp hthst
        have hfr' : toks.map .tok = treeFringe dt ++ ([.tok .starT] ++ treeFringe pt2) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨t1, r1, _, ht1, hr1⟩ :=
          map_eq_append_split .tok toks (treeFringe dt) ([.tok .starT] ++ treeFringe pt2) hfr'
        obtain ⟨_, t3, _, _, ht3⟩ :=
          map_eq_append_split .tok r1 [.tok .starT] (treeFringe pt2) hr1
        obtain ⟨dty, hdty, hdtyE⟩ :=
          (ih dt (by simp) t1 (hchildren dt (by simp)) ht1).1 .nDType ⟨by simp, hthdt⟩
        obtain ⟨ptys, hptys, hne, hall⟩ :=
          (ih pt2 (by simp) t3 (hchildren pt2 (by simp)) ht3).2.1 hthpt2
        refine ⟨dty :: ptys, ?_, ?_⟩
        · rw [ptreePTypeHOL.eq_def]
          simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hdty, hptys]
        · simp [ues_cons, hdtyE, hall]
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nDType]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨dt, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead dt = .nt (.inl .nDType) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hfrd : toks.map .tok = treeFringe dt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨dty, hdty, hdtyE⟩ :=
          (ih dt (by simp) toks (hchildren dt (by simp)) hfrd).1 .nDType ⟨by simp, hth⟩
        refine ⟨[dty], ?_, ?_⟩
        · rw [ptreePTypeHOL.eq_def]
          simp [hdty]
        · simp [ues_cons, ues_nil, hdtyE]
    · intro hhead
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTypeList1).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      rcases hmem with hm | hm
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nType]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨dt, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead dt = .nt (.inl .nType) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hfrd : toks.map .tok = treeFringe dt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨ty, hty, htE⟩ :=
          (ih dt (by simp) toks (hchildren dt (by simp)) hfrd).1 .nType ⟨by simp, hth⟩
        refine ⟨[ty], ?_, ?_⟩
        · rw [ptreeTypeList1HOL.eq_def]
          simp [hty]
        · simp [ues_cons, ues_nil, htE]
      · have hlen : children.length = 3 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nType,
             CakeParser.CfgGrammar.Atom.terminal .commaT,
             CakeParser.CfgGrammar.Atom.nonterminal .nTypeList1]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨dt, ct, tl2, rfl⟩ := list_eq_three hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
        obtain ⟨hdt, hct, htl2⟩ := hm
        have hthdt : treeHead dt = .nt (.inl .nType) :=
          matchesAtom_nonterminal (by simpa using hdt)
        have hthct : treeHead ct = .tok .commaT := matchesAtom_terminal (by simpa using hct)
        have hthtl2 : treeHead tl2 = .nt (.inl .nTypeList1) :=
          matchesAtom_nonterminal (by simpa using htl2)
        obtain ⟨lc, rfl⟩ := (treeHead_tok ct .commaT).1.mp hthct
        have hfr' : toks.map .tok = treeFringe dt ++ ([.tok .commaT] ++ treeFringe tl2) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨t1, r1, _, ht1, hr1⟩ :=
          map_eq_append_split .tok toks (treeFringe dt) ([.tok .commaT] ++ treeFringe tl2) hfr'
        obtain ⟨_, t3, _, _, ht3⟩ :=
          map_eq_append_split .tok r1 [.tok .commaT] (treeFringe tl2) hr1
        obtain ⟨ty, hty, htE⟩ :=
          (ih dt (by simp) t1 (hchildren dt (by simp)) ht1).1 .nType ⟨by simp, hthdt⟩
        obtain ⟨tls, htls, htlsE⟩ :=
          (ih tl2 (by simp) t3 (hchildren tl2 (by simp)) ht3).2.2.1 hthtl2
        refine ⟨ty :: tls, ?_, ?_⟩
        · rw [ptreeTypeList1HOL.eq_def]
          simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hty, htls]
        · simp [ues_cons, htE, htlsE]
    · intro hhead
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTypeList2).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hmem
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmem
      have hlen : children.length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nType,
           CakeParser.CfgGrammar.Atom.terminal .commaT,
           CakeParser.CfgGrammar.Atom.nonterminal .nTypeList1]
          (children.map treeHead) hmem
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨dt, ct, tl2, rfl⟩ := list_eq_three hlen
      simp only [List.map_cons, List.map_nil] at hmem
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hmem
      obtain ⟨hdt, hct, htl2⟩ := hmem
      have hthdt : treeHead dt = .nt (.inl .nType) :=
        matchesAtom_nonterminal (by simpa using hdt)
      have hthct : treeHead ct = .tok .commaT := matchesAtom_terminal (by simpa using hct)
      have hthtl2 : treeHead tl2 = .nt (.inl .nTypeList1) :=
        matchesAtom_nonterminal (by simpa using htl2)
      obtain ⟨lc, rfl⟩ := (treeHead_tok ct .commaT).1.mp hthct
      have hfr' : toks.map .tok = treeFringe dt ++ ([.tok .commaT] ++ treeFringe tl2) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, r1, _, ht1, hr1⟩ :=
        map_eq_append_split .tok toks (treeFringe dt) ([.tok .commaT] ++ treeFringe tl2) hfr'
      obtain ⟨_, t3, _, _, ht3⟩ :=
        map_eq_append_split .tok r1 [.tok .commaT] (treeFringe tl2) hr1
      obtain ⟨ty, hty, htE⟩ :=
        (ih dt (by simp) t1 (hchildren dt (by simp)) ht1).1 .nType ⟨by simp, hthdt⟩
      obtain ⟨tls, htls, htlsE⟩ :=
        (ih tl2 (by simp) t3 (hchildren tl2 (by simp)) ht3).2.2.1 hthtl2
      refine ⟨ty :: tls, ?_, ?_⟩
      · rw [ptreeTypelist2HOL.eq_def]
        simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hty, htls]
      · simp [ues_cons, htE, htlsE]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `Type_OK0`: every valid `cmlG` type-syntax subtree reads
    back as an expressible type (or type list). HOL's two-part premise is kept
    as one hypothesis, and `N` stays universally quantified inside the first
    conjunct. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Type_OK0"]
theorem type_ok0 {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt) :
    (∀ N : Nonterminal, N ∈ [.nType, .nDType, .nTbase] ∧ treeHead pt = .nt (.inl N) →
        ∃ t : AstT, ptreeTypeHOL N pt = some t ∧ userExpressibleType t = true) ∧
    (treeHead pt = .nt (.inl .nPType) →
        ∃ tl : List AstT, ptreePTypeHOL pt = some tl ∧ tl ≠ [] ∧
          userExpressibleTypes tl = true) ∧
    (treeHead pt = .nt (.inl .nTypeList1) →
        ∃ tl : List AstT, ptreeTypeList1HOL pt = some tl ∧ userExpressibleTypes tl = true) ∧
    (treeHead pt = .nt (.inl .nTypeList2) →
        ∃ tl : List AstT, ptreeTypelist2HOL pt = some tl ∧ userExpressibleTypes tl = true) :=
  type_ok0_aux pt toks h.1 h.2

/-- Exact port of HOL `Type_OK`: the first conjunct of `Type_OK0` at `nType`,
    with HOL's three-part premise as one hypothesis. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Type_OK"]
theorem type_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      toks.map .tok = treeFringe pt ∧ treeHead pt = .nt (.inl .nType)) :
    ∃ t : AstT, ptreeTypeHOL .nType pt = some t ∧ userExpressibleType t = true := by
  obtain ⟨hval, hfr, hhead⟩ := h
  exact (type_ok0 pt toks ⟨hval, hfr⟩).1 .nType ⟨by simp, hhead⟩

/-- Exact port of HOL `PTbase_OK`: a valid `cmlG` tree with head `nPTbase`
    reads back as a base type. HOL's three-part premise keeps HOL's order
    (validity, head, fringe). -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "PTbase_OK"]
theorem pTbase_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nPTbase) ∧ toks.map .tok = treeFringe pt) :
    ∃ ty : AstT, ptreePTbaseHOL pt = some ty := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nPTbase).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      rcases hm with hm | hm | hm
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.check .isTyvar]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨tv, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        obtain ⟨s, hs⟩ := matchesAtom_check_isTyvar (by simpa using hm)
        obtain ⟨lt, rfl⟩ := (treeHead_tok tv (.tyvarT s)).1.mp hs
        refine ⟨.atvar s, ?_⟩
        rw [ptreePTbaseHOL.eq_def]
        simp [Misc.Grammar.destTyvarPT]
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length [CakeParser.CfgGrammar.Atom.nonterminal .nTyOp]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨op, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hth : treeHead op = .nt (.inl .nTyOp) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hfro : toks.map .tok = treeFringe op := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        have hnone : Misc.Grammar.destTyvarPT op = none := by
          cases op with
          | node _ _ => rfl
          | leaf entry =>
              obtain ⟨s', l'⟩ := entry
              cases s' with
              | tok t => simp [treeHead] at hth
              | nt r => rfl
        obtain ⟨opname, hopn⟩ := tyOp_ok op toks ⟨hchildren op (by simp), hth, hfro⟩
        refine ⟨.atapp [] opname, ?_⟩
        rw [ptreePTbaseHOL.eq_def]
        simp [hnone, hopn]
      · have hlen : children.length = 3 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .lparT,
             CakeParser.CfgGrammar.Atom.nonterminal .nType,
             CakeParser.CfgGrammar.Atom.terminal .rparT]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨lp, tt, rp, rfl⟩ := list_eq_three hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
        obtain ⟨hlp, htt, hrp⟩ := hm
        have hthlp : treeHead lp = .tok .lparT := matchesAtom_terminal (by simpa using hlp)
        have hthtt : treeHead tt = .nt (.inl .nType) :=
          matchesAtom_nonterminal (by simpa using htt)
        have hthrp : treeHead rp = .tok .rparT := matchesAtom_terminal (by simpa using hrp)
        obtain ⟨ll, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
        obtain ⟨lr, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
        have hfr' : toks.map .tok = [.tok .lparT] ++ (treeFringe tt ++ [.tok .rparT]) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, r1, _, _, hr1⟩ :=
          map_eq_append_split .tok toks [.tok .lparT] (treeFringe tt ++ [.tok .rparT]) hfr'
        obtain ⟨t2, _, _, ht2, _⟩ :=
          map_eq_append_split .tok r1 (treeFringe tt) [.tok .rparT] hr1
        obtain ⟨ty, hty, _⟩ :=
          type_ok tt t2 ⟨hchildren tt (by simp), ht2, hthtt⟩
        refine ⟨ty, ?_⟩
        rw [ptreePTbaseHOL.eq_def]
        simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, hty]

/-- HOL's `TbaseList_OK` induction: a base-type list reads back, by structural
    recursion on the tree. -/
private theorem tbaseList_ok_aux {loc : Type} :
    ∀ (pt : TokenTree Nonterminal loc) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nTbaseList) →
      ∃ tys : List AstT, ptreeTbaseListHOL pt = some tys := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nTbaseList) →
      ∃ tys : List AstT, ptreeTbaseListHOL pt = some tys)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      treeHead t = .nt (.inl .nTbaseList) →
      ∃ tys : List AstT, ptreeTbaseListHOL t = some tys)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr hhead
    exact (leaf_nt_head_false hhead hfr).elim
  · intro rl children ih toks hval hfr hhead
    obtain ⟨r, l⟩ := rl
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nTbaseList).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hm
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
    rcases hm with hm | hm
    · have hlen : children.length = 0 := by
        have h := matchesProduction_length [] (children.map treeHead) hm
        simp only [List.length_nil, List.length_map] at h
        omega
      have hnil : children = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨[], ?_⟩
      simp [ptreeTbaseListHOL.eq_def]
    · have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nPTbase,
           CakeParser.CfgGrammar.Atom.nonterminal .nTbaseList]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨ptb, rest, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hptb, hrest⟩ := hm
      have hthptb : treeHead ptb = .nt (.inl .nPTbase) :=
        matchesAtom_nonterminal (by simpa using hptb)
      have hthrest : treeHead rest = .nt (.inl .nTbaseList) :=
        matchesAtom_nonterminal (by simpa using hrest)
      have hfr' : toks.map .tok = treeFringe ptb ++ treeFringe rest := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe ptb) (treeFringe rest) hfr'
      obtain ⟨ptbTy, hptbTy⟩ :=
        pTbase_ok ptb t1 ⟨hchildren ptb (by simp), hthptb, ht1⟩
      obtain ⟨tys, htys⟩ :=
        ih rest (by simp) t2 (hchildren rest (by simp)) ht2 hthrest
      refine ⟨ptbTy :: tys, ?_⟩
      rw [ptreeTbaseListHOL.eq_def]
      simp [hptbTy, htys]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `TbaseList_OK`: a valid `cmlG` tree with head
    `nTbaseList` reads back as a base-type list. HOL's three-part premise keeps
    HOL's order (validity, head, fringe). -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TbaseList_OK"]
theorem tbaseList_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTbaseList) ∧ toks.map .tok = treeFringe pt) :
    ∃ tys : List AstT, ptreeTbaseListHOL pt = some tys := by
  obtain ⟨hval, hhead, hfr⟩ := h
  exact tbaseList_ok_aux pt toks hval hfr hhead

/-- Exact port of HOL `Dconstructor_OK`: a valid `cmlG` tree with head
    `nDconstructor` reads back as a constructor name together with its argument
    types. HOL's three-part premise keeps HOL's order. Proof length (Q27):
    about 58 Lean lines against HOL's 4-line script (roughly 15x); the extra
    length is the explicit production-length and atom-match decomposition that
    HOL's `fs[MAP_EQ_APPEND, ...]` performs automatically. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Dconstructor_OK"]
theorem dconstructor_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nDconstructor) ∧ toks.map .tok = treeFringe pt) :
    ∃ dc : MlString × List AstT, ptreeDconstructorHOL pt = some dc := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nDconstructor).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nUQConstructorName,
           CakeParser.CfgGrammar.Atom.nonterminal .nTbaseList]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨cn, bl, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hcn, hbl⟩ := hm
      have hthcn : treeHead cn = .nt (.inl .nUQConstructorName) :=
        matchesAtom_nonterminal (by simpa using hcn)
      have hthbl : treeHead bl = .nt (.inl .nTbaseList) :=
        matchesAtom_nonterminal (by simpa using hbl)
      have hfr' : toks.map .tok = treeFringe cn ++ treeFringe bl := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe cn) (treeFringe bl) hfr'
      obtain ⟨cname, hcname⟩ :=
        uqConstructorName_ok cn t1 ⟨hchildren cn (by simp), hthcn, ht1⟩
      obtain ⟨tys, htys⟩ :=
        tbaseList_ok bl t2 ⟨hchildren bl (by simp), hthbl, ht2⟩
      refine ⟨(cname, tys), ?_⟩
      rw [ptreeDconstructorHOL.eq_def]
      simp [hcname, htys]

/-- The `|`-separated constructor chain reader, by structural induction on the
    tree, mirroring HOL's `ptree_ind` with a list motive. -/
private theorem dtypeCons_ok_aux :
    ∀ (pt : Mlptree) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nDtypeCons) →
      ∃ dtc : List (MlString × List AstT),
        ptreeLinfixHOL .nDtypeCons .barT ptreeDconstructorHOL pt = some dtc := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nDtypeCons) →
      ∃ dtc : List (MlString × List AstT),
        ptreeLinfixHOL .nDtypeCons .barT ptreeDconstructorHOL pt = some dtc)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      treeHead t = .nt (.inl .nDtypeCons) →
      ∃ dtc : List (MlString × List AstT),
        ptreeLinfixHOL .nDtypeCons .barT ptreeDconstructorHOL t = some dtc)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr hhead
    exact (leaf_nt_head_false hhead hfr).elim
  · intro rl children ih toks hval hfr hhead
    obtain ⟨r, l⟩ := rl
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nDtypeCons).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hm
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
    rcases hm with hm | hm
    · have hlen : children.length = 1 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nDconstructor]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨dc, rfl⟩ := list_eq_one hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction] at hm
      have hthdc : treeHead dc = .nt (.inl .nDconstructor) :=
        matchesAtom_nonterminal (by simpa using hm)
      have hfr' : toks.map .tok = treeFringe dc := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨d, hd⟩ := dconstructor_ok dc toks ⟨hchildren dc (by simp), hthdc, hfr'⟩
      refine ⟨[d], ?_⟩
      simp [ptreeLinfixHOL, hd]
    · have hlen : children.length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nDtypeCons,
           CakeParser.CfgGrammar.Atom.terminal .barT,
           CakeParser.CfgGrammar.Atom.nonterminal .nDconstructor]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨front, op, dc, rfl⟩ := list_eq_three hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hfront, hop, hdc⟩ := hm
      have hthfront : treeHead front = .nt (.inl .nDtypeCons) :=
        matchesAtom_nonterminal (by simpa using hfront)
      have hthop : treeHead op = .tok .barT :=
        matchesAtom_terminal (by simpa using hop)
      have hthdc : treeHead dc = .nt (.inl .nDconstructor) :=
        matchesAtom_nonterminal (by simpa using hdc)
      obtain ⟨lbar, rfl⟩ := (treeHead_tok op .barT).1.mp hthop
      have hfr' : toks.map .tok = treeFringe front ++ ([.tok .barT] ++ treeFringe dc) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe front) ([.tok .barT] ++ treeFringe dc) hfr'
      obtain ⟨t3, t4, _, ht3, ht4⟩ :=
        map_eq_append_split .tok t2 [.tok .barT] (treeFringe dc) ht2
      obtain ⟨fronts, hfronts⟩ :=
        ih front (by simp) t1 (hchildren front (by simp)) ht1 hthfront
      obtain ⟨d, hd⟩ := dconstructor_ok dc t4 ⟨hchildren dc (by simp), hthdc, ht4⟩
      refine ⟨fronts ++ [d], ?_⟩
      simp [ptreeLinfixHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
        hfronts, hd]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `DtypeCons_OK`: a valid `cmlG` tree with head `nDtypeCons`
    reads back as the `|`-separated constructor chain. Proof length (Q27):
    about 103 Lean lines against HOL's 7-line script (roughly 15x); the extra
    length is the explicit `ptree_ind`-with-list-motive recursion and token
    splitting that HOL's `full_simp_tac ... [MAP_EQ_APPEND]` performs. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "DtypeCons_OK"]
theorem dtypeCons_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nDtypeCons) ∧ toks.map .tok = treeFringe pt) :
    ∃ dtc : List (MlString × List AstT),
      ptreeLinfixHOL .nDtypeCons .barT ptreeDconstructorHOL pt = some dtc := by
  obtain ⟨hval, hhead, hfr⟩ := h
  exact dtypeCons_ok_aux pt toks hval hfr hhead

/-- Exact port of HOL `DtypeDecl_OK`: a valid `cmlG` tree with head
    `nDtypeDecl` reads back as one datatype declaration. Proof length (Q27):
    about 67 Lean lines against HOL's 4-line script (roughly 17x); the extra
    length is the explicit production-length and atom-match decomposition that
    HOL's `fs[MAP_EQ_APPEND, ...]` performs automatically. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "DtypeDecl_OK"]
theorem dtypeDecl_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nDtypeDecl) ∧ toks.map .tok = treeFringe pt) :
    ∃ dtd : List MlString × MlString × List (MlString × List AstT),
      ptreeDtypeDeclHOL pt = some dtd := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nDtypeDecl).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : children.length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nTypeName,
           CakeParser.CfgGrammar.Atom.terminal .equalsT,
           CakeParser.CfgGrammar.Atom.nonterminal .nDtypeCons]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨tynmPt, eqt, dtcPt, rfl⟩ := list_eq_three hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨htynm, heq, hdtc⟩ := hm
      have hthtynm : treeHead tynmPt = .nt (.inl .nTypeName) :=
        matchesAtom_nonterminal (by simpa using htynm)
      have htheq : treeHead eqt = .tok .equalsT :=
        matchesAtom_terminal (by simpa using heq)
      have hthdtc : treeHead dtcPt = .nt (.inl .nDtypeCons) :=
        matchesAtom_nonterminal (by simpa using hdtc)
      obtain ⟨leq, rfl⟩ := (treeHead_tok eqt .equalsT).1.mp htheq
      have hfr1 : toks.map .tok = treeFringe tynmPt ++ ([.tok .equalsT] ++ treeFringe dtcPt) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe tynmPt)
          ([.tok .equalsT] ++ treeFringe dtcPt) hfr1
      obtain ⟨t3, t4, _, ht3, ht4⟩ :=
        map_eq_append_split .tok t2 [.tok .equalsT] (treeFringe dtcPt) ht2
      obtain ⟨tynm, htynm'⟩ :=
        typeName_ok tynmPt t1 ⟨hchildren tynmPt (by simp), hthtynm, ht1⟩
      obtain ⟨dtc, hdtc'⟩ :=
        dtypeCons_ok dtcPt t4 ⟨hchildren dtcPt (by simp), hthdtc, ht4⟩
      refine ⟨(tynm.1, tynm.2, dtc), ?_⟩
      simp [ptreeDtypeDeclHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
        htynm', hdtc']

/-- The `and`-separated declaration chain reader, by structural induction on
    the tree, mirroring HOL's `ptree_ind` with a list motive. -/
private theorem dtypeDecls_ok_aux :
    ∀ (pt : Mlptree) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nDtypeDecls) →
      ∃ td : List (List MlString × MlString × List (MlString × List AstT)),
        ptreeLinfixHOL .nDtypeDecls .andT ptreeDtypeDeclHOL pt = some td := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nDtypeDecls) →
      ∃ td : List (List MlString × MlString × List (MlString × List AstT)),
        ptreeLinfixHOL .nDtypeDecls .andT ptreeDtypeDeclHOL pt = some td)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      treeHead t = .nt (.inl .nDtypeDecls) →
      ∃ td : List (List MlString × MlString × List (MlString × List AstT)),
        ptreeLinfixHOL .nDtypeDecls .andT ptreeDtypeDeclHOL t = some td)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr hhead
    exact (leaf_nt_head_false hhead hfr).elim
  · intro rl children ih toks hval hfr hhead
    obtain ⟨r, l⟩ := rl
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nDtypeDecls).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hm
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
    rcases hm with hm | hm
    · have hlen : children.length = 1 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nDtypeDecl]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨dc, rfl⟩ := list_eq_one hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction] at hm
      have hthdc : treeHead dc = .nt (.inl .nDtypeDecl) :=
        matchesAtom_nonterminal (by simpa using hm)
      have hfr' : toks.map .tok = treeFringe dc := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨d, hd⟩ := dtypeDecl_ok dc toks ⟨hchildren dc (by simp), hthdc, hfr'⟩
      refine ⟨[d], ?_⟩
      simp [ptreeLinfixHOL, hd]
    · have hlen : children.length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nDtypeDecls,
           CakeParser.CfgGrammar.Atom.terminal .andT,
           CakeParser.CfgGrammar.Atom.nonterminal .nDtypeDecl]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨front, op, dc, rfl⟩ := list_eq_three hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hfront, hop, hdc⟩ := hm
      have hthfront : treeHead front = .nt (.inl .nDtypeDecls) :=
        matchesAtom_nonterminal (by simpa using hfront)
      have hthop : treeHead op = .tok .andT :=
        matchesAtom_terminal (by simpa using hop)
      have hthdc : treeHead dc = .nt (.inl .nDtypeDecl) :=
        matchesAtom_nonterminal (by simpa using hdc)
      obtain ⟨land, rfl⟩ := (treeHead_tok op .andT).1.mp hthop
      have hfr' : toks.map .tok = treeFringe front ++ ([.tok .andT] ++ treeFringe dc) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe front) ([.tok .andT] ++ treeFringe dc) hfr'
      obtain ⟨t3, t4, _, ht3, ht4⟩ :=
        map_eq_append_split .tok t2 [.tok .andT] (treeFringe dc) ht2
      obtain ⟨fronts, hfronts⟩ :=
        ih front (by simp) t1 (hchildren front (by simp)) ht1 hthfront
      obtain ⟨d, hd⟩ := dtypeDecl_ok dc t4 ⟨hchildren dc (by simp), hthdc, ht4⟩
      refine ⟨fronts ++ [d], ?_⟩
      simp [ptreeLinfixHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
        hfronts, hd]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `DtypeDecls_OK`: a valid `cmlG` tree with head
    `nDtypeDecls` reads back as the `and`-separated declaration chain. Proof
    length (Q27): about 103 Lean lines against HOL's 8-line script (roughly
    13x); the extra length is the explicit `ptree_ind`-with-list-motive
    recursion and token splitting. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "DtypeDecls_OK"]
theorem dtypeDecls_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nDtypeDecls) ∧ toks.map .tok = treeFringe pt) :
    ∃ td : List (List MlString × MlString × List (MlString × List AstT)),
      ptreeLinfixHOL .nDtypeDecls .andT ptreeDtypeDeclHOL pt = some td := by
  obtain ⟨hval, hhead, hfr⟩ := h
  exact dtypeDecls_ok_aux pt toks hval hfr hhead

/-- Exact port of HOL `TypeDec_OK`: a valid `cmlG` tree with head `nTypeDec`
    reads back as the list of datatype declarations. Proof length (Q27): about
    56 Lean lines against HOL's 4-line script (roughly 14x); the extra length
    is the explicit production-length and atom-match decomposition. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TypeDec_OK"]
theorem typeDec_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTypeDec) ∧ toks.map .tok = treeFringe pt) :
    ∃ td : List (List MlString × MlString × List (MlString × List AstT)),
      ptreeTypeDecHOL pt = some td := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTypeDec).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.terminal .datatypeT,
           CakeParser.CfgGrammar.Atom.nonterminal .nDtypeDecls]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨datatypePt, declsPt, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨hdt, hdecls⟩ := hm
      have hthdt : treeHead datatypePt = .tok .datatypeT :=
        matchesAtom_terminal (by simpa using hdt)
      have hthdecls : treeHead declsPt = .nt (.inl .nDtypeDecls) :=
        matchesAtom_nonterminal (by simpa using hdecls)
      obtain ⟨ldt, rfl⟩ := (treeHead_tok datatypePt .datatypeT).1.mp hthdt
      have hfr' : toks.map .tok = [.tok .datatypeT] ++ treeFringe declsPt := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks [.tok .datatypeT] (treeFringe declsPt) hfr'
      obtain ⟨td, htd⟩ :=
        dtypeDecls_ok declsPt t2 ⟨hchildren declsPt (by simp), hthdecls, ht2⟩
      refine ⟨td, ?_⟩
      simp [ptreeTypeDecHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym, htd]

/-- Exact port of HOL `TypeAbbrevDec_OK`: a valid `cmlG` tree with head
    `nTypeAbbrevDec` reads back as a datatype-abbreviation declaration. Proof
    length (Q27): about 66 Lean lines against HOL's 6-line script (roughly
    11x); the extra length is the explicit production-length and atom-match
    decomposition. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TypeAbbrevDec_OK"]
theorem typeAbbrevDec_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nTypeAbbrevDec) ∧ toks.map .tok = treeFringe pt) :
    ∃ td : Dec, ptreeTypeAbbrevDecHOL pt = some td := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nTypeAbbrevDec).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : children.length = 4 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.terminal .typeT,
           CakeParser.CfgGrammar.Atom.nonterminal .nTypeName,
           CakeParser.CfgGrammar.Atom.terminal .equalsT,
           CakeParser.CfgGrammar.Atom.nonterminal .nType]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨typetok, tynm, eqtok, typPt, rfl⟩ := list_eq_four hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true] at hm
      obtain ⟨htype, htynm, heq, htyp⟩ := hm
      have hthtype : treeHead typetok = .tok .typeT :=
        matchesAtom_terminal (by simpa using htype)
      have hthtynm : treeHead tynm = .nt (.inl .nTypeName) :=
        matchesAtom_nonterminal (by simpa using htynm)
      have htheq : treeHead eqtok = .tok .equalsT :=
        matchesAtom_terminal (by simpa using heq)
      have hthtyp : treeHead typPt = .nt (.inl .nType) :=
        matchesAtom_nonterminal (by simpa using htyp)
      obtain ⟨ltype, rfl⟩ := (treeHead_tok typetok .typeT).1.mp hthtype
      obtain ⟨leq, rfl⟩ := (treeHead_tok eqtok .equalsT).1.mp htheq
      have hfr' : toks.map .tok =
          [.tok .typeT] ++ (treeFringe tynm ++ ([.tok .equalsT] ++ treeFringe typPt)) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .typeT]
        (treeFringe tynm ++ ([.tok .equalsT] ++ treeFringe typPt)) hfr'
      obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe tynm)
        ([.tok .equalsT] ++ treeFringe typPt) hr1
      obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .equalsT]
        (treeFringe typPt) hr2
      obtain ⟨tynmPair, htynmPair⟩ :=
        typeName_ok tynm t2 ⟨hchildren tynm (by simp), hthtynm, ht2⟩
      obtain ⟨typ, htypEq, _⟩ :=
        type_ok typPt t4 ⟨hchildren typPt (by simp), ht4, hthtyp⟩
      refine ⟨.dtabbrev l tynmPair.1 tynmPair.2 typ, ?_⟩
      simp [ptreeTypeAbbrevDecHOL, tokcheckHOL, Misc.Grammar.destLf,
        Misc.Grammar.destTokSym, htynmPair, htypEq]

/-- Exact port of HOL `OptTypEqn_OK`: a valid `cmlG` tree with head
    `nOptTypEqn` reads back as the optional type equality. Proof length (Q27):
    about 62 Lean lines against HOL's 3-line script (roughly 20x); the extra
    length is the explicit production-length and atom-match decomposition. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "OptTypEqn_OK"]
theorem optTypEqn_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nOptTypEqn) ∧ toks.map .tok = treeFringe pt) :
    ∃ typopt : Option AstT, ptreeOptTypEqnHOL pt = some typopt := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nOptTypEqn).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      rcases hm with hm | hm
      · have hlen : children.length = 2 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .equalsT,
             CakeParser.CfgGrammar.Atom.nonterminal .nType]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨eqtok, typPt, rfl⟩ := list_eq_two hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hm
        obtain ⟨heq, htyp⟩ := hm
        have htheq : treeHead eqtok = .tok .equalsT :=
          matchesAtom_terminal (by simpa using heq)
        have hthtyp : treeHead typPt = .nt (.inl .nType) :=
          matchesAtom_nonterminal (by simpa using htyp)
        obtain ⟨leq, rfl⟩ := (treeHead_tok eqtok .equalsT).1.mp htheq
        have hfr' : toks.map .tok = [.tok .equalsT] ++ treeFringe typPt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .equalsT]
          (treeFringe typPt) hfr'
        obtain ⟨typ, htypEq, _⟩ :=
          type_ok typPt t2 ⟨hchildren typPt (by simp), ht2, hthtyp⟩
        refine ⟨some typ, ?_⟩
        simp [ptreeOptTypEqnHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
          htypEq]
      · have hlen : children.length = 0 := by
          have h := matchesProduction_length [] (children.map treeHead) hm
          simp only [List.length_nil, List.length_map] at h
          omega
        have hnil : children = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        refine ⟨none, ?_⟩
        simp [ptreeOptTypEqnHOL]

/-- Exact port of HOL `SpecLine_OK`: a valid `cmlG` tree with head `nSpecLine`
    reads back as a specification line. HOL's payload constructors are
    commented out in the source, so the result is `Unit`. Proof length (Q27):
    about 240 Lean lines against HOL's 6-line script (roughly 40x); the extra
    length is the explicit four-production length/atom decomposition and the
    token-list splits that HOL's `fs[MAP_EQ_APPEND, ...]` performs. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "SpecLine_OK"]
theorem specLine_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nSpecLine) ∧ toks.map .tok = treeFringe pt) :
    ∃ sl : Unit, ptreeSpecLineHOL pt = some sl := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nSpecLine).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      rcases hm with hm | hm | hm | hm
      · have hlen : children.length = 4 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .valT,
             CakeParser.CfgGrammar.Atom.nonterminal .nV,
             CakeParser.CfgGrammar.Atom.terminal .colonT,
             CakeParser.CfgGrammar.Atom.nonterminal .nType]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨valtok, vnamePt, coltok, typePt, rfl⟩ := list_eq_four hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hm
        obtain ⟨hvaltok, hvname, hcol, htype⟩ := hm
        have hthval : treeHead valtok = .tok .valT :=
          matchesAtom_terminal (by simpa using hvaltok)
        have hthvname : treeHead vnamePt = .nt (.inl .nV) :=
          matchesAtom_nonterminal (by simpa using hvname)
        have hthcol : treeHead coltok = .tok .colonT :=
          matchesAtom_terminal (by simpa using hcol)
        have hthtype : treeHead typePt = .nt (.inl .nType) :=
          matchesAtom_nonterminal (by simpa using htype)
        obtain ⟨lval, rfl⟩ := (treeHead_tok valtok .valT).1.mp hthval
        obtain ⟨lcol, rfl⟩ := (treeHead_tok coltok .colonT).1.mp hthcol
        have hfr' : toks.map .tok =
            [.tok .valT] ++ (treeFringe vnamePt ++ ([.tok .colonT] ++ treeFringe typePt)) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .valT]
          (treeFringe vnamePt ++ ([.tok .colonT] ++ treeFringe typePt)) hfr'
        obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe vnamePt)
          ([.tok .colonT] ++ treeFringe typePt) hr1
        obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .colonT]
          (treeFringe typePt) hr2
        obtain ⟨_, hvnameEq⟩ :=
          v_ok vnamePt t2 ⟨hchildren vnamePt (by simp), hthvname, ht2⟩
        obtain ⟨_, htypeEq, _⟩ :=
          type_ok typePt t4 ⟨hchildren typePt (by simp), ht4, hthtype⟩
        refine ⟨(), ?_⟩
        simp [ptreeSpecLineHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, hvnameEq, htypeEq]
      · have hlen : children.length = 3 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .typeT,
             CakeParser.CfgGrammar.Atom.nonterminal .nTypeName,
             CakeParser.CfgGrammar.Atom.nonterminal .nOptTypEqn]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨typetok, tynmPt, opteqnPt, rfl⟩ := list_eq_three hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hm
        obtain ⟨htypetok, htynm, hopteqn⟩ := hm
        have hthtypetok : treeHead typetok = .tok .typeT :=
          matchesAtom_terminal (by simpa using htypetok)
        have hthtynm : treeHead tynmPt = .nt (.inl .nTypeName) :=
          matchesAtom_nonterminal (by simpa using htynm)
        have hthopteqn : treeHead opteqnPt = .nt (.inl .nOptTypEqn) :=
          matchesAtom_nonterminal (by simpa using hopteqn)
        obtain ⟨ltype, rfl⟩ := (treeHead_tok typetok .typeT).1.mp hthtypetok
        have hfr' : toks.map .tok =
            [.tok .typeT] ++ (treeFringe tynmPt ++ treeFringe opteqnPt) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .typeT]
          (treeFringe tynmPt ++ treeFringe opteqnPt) hfr'
        obtain ⟨t2, t3, _, ht2, ht3⟩ :=
          map_eq_append_split .tok r1 (treeFringe tynmPt) (treeFringe opteqnPt) hr1
        obtain ⟨_, htynmEq⟩ :=
          typeName_ok tynmPt t2 ⟨hchildren tynmPt (by simp), hthtynm, ht2⟩
        obtain ⟨_, hopteqnEq⟩ :=
          optTypEqn_ok opteqnPt t3 ⟨hchildren opteqnPt (by simp), hthopteqn, ht3⟩
        refine ⟨(), ?_⟩
        simp [ptreeSpecLineHOL, tokcheckHOL, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, htynmEq, hopteqnEq]
      · have hlen : children.length = 2 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .exceptionT,
             CakeParser.CfgGrammar.Atom.nonterminal .nDconstructor]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨exntok, dconPt, rfl⟩ := list_eq_two hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hm
        obtain ⟨hexn, hdcon⟩ := hm
        have hthexn : treeHead exntok = .tok .exceptionT :=
          matchesAtom_terminal (by simpa using hexn)
        have hthdcon : treeHead dconPt = .nt (.inl .nDconstructor) :=
          matchesAtom_nonterminal (by simpa using hdcon)
        obtain ⟨lexn, rfl⟩ := (treeHead_tok exntok .exceptionT).1.mp hthexn
        have hfr' : toks.map .tok = [.tok .exceptionT] ++ treeFringe dconPt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .exceptionT]
          (treeFringe dconPt) hfr'
        obtain ⟨_, hdconEq⟩ :=
          dconstructor_ok dconPt t2 ⟨hchildren dconPt (by simp), hthdcon, ht2⟩
        refine ⟨(), ?_⟩
        simp [ptreeSpecLineHOL, tokcheckHOL, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, hdconEq]
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nTypeDec]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨tdPt, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction] at hm
        have hthtd : treeHead tdPt = .nt (.inl .nTypeDec) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hfr' : toks.map .tok = treeFringe tdPt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨_, htdEq⟩ := typeDec_ok tdPt toks ⟨hchildren tdPt (by simp), hthtd, hfr'⟩
        refine ⟨(), ?_⟩
        simp [ptreeSpecLineHOL, htdEq]

/-- The `;`-separated specification-line list reader, by structural induction
    on the tree, mirroring HOL's `ptree_ind` with a list motive. -/
private theorem specLineList_ok_aux :
    ∀ (pt : Mlptree) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nSpecLineList) →
      ∃ sl : Unit, ptreeSpeclineListHOL pt = some sl := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nSpecLineList) →
      ∃ sl : Unit, ptreeSpeclineListHOL pt = some sl)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      treeHead t = .nt (.inl .nSpecLineList) →
      ∃ sl : Unit, ptreeSpeclineListHOL t = some sl)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr hhead
    exact (leaf_nt_head_false hhead hfr).elim
  · intro rl children ih toks hval hfr hhead
    obtain ⟨r, l⟩ := rl
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nSpecLineList).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hm
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
    rcases hm with hm | hm | hm
    · have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nSpecLine,
           CakeParser.CfgGrammar.Atom.nonterminal .nSpecLineList]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨slPt, sllPt, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
        Bool.and_true] at hm
      obtain ⟨hsl, hsll⟩ := hm
      have hthsl : treeHead slPt = .nt (.inl .nSpecLine) :=
        matchesAtom_nonterminal (by simpa using hsl)
      have hthsll : treeHead sllPt = .nt (.inl .nSpecLineList) :=
        matchesAtom_nonterminal (by simpa using hsll)
      have hfr' : toks.map .tok = treeFringe slPt ++ treeFringe sllPt := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe slPt) (treeFringe sllPt) hfr'
      obtain ⟨_, hslEq⟩ := specLine_ok slPt t1 ⟨hchildren slPt (by simp), hthsl, ht1⟩
      obtain ⟨_, hsllEq⟩ := ih sllPt (by simp) t2 (hchildren sllPt (by simp)) ht2 hthsll
      refine ⟨(), ?_⟩
      simp [ptreeSpeclineListHOL, tokcheckHOL, Misc.Grammar.destLf, hslEq, hsllEq]
    · have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.terminal .semicolonT,
           CakeParser.CfgGrammar.Atom.nonterminal .nSpecLineList]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨semiPt, sllPt, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
        Bool.and_true] at hm
      obtain ⟨hsemi, hsll⟩ := hm
      have hthsemi : treeHead semiPt = .tok .semicolonT :=
        matchesAtom_terminal (by simpa using hsemi)
      have hthsll : treeHead sllPt = .nt (.inl .nSpecLineList) :=
        matchesAtom_nonterminal (by simpa using hsll)
      obtain ⟨lsemi, rfl⟩ := (treeHead_tok semiPt .semicolonT).1.mp hthsemi
      have hfr' : toks.map .tok = [.tok .semicolonT] ++ treeFringe sllPt := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨_, t2, _, _, ht2⟩ :=
        map_eq_append_split .tok toks [.tok .semicolonT] (treeFringe sllPt) hfr'
      obtain ⟨_, hsllEq⟩ := ih sllPt (by simp) t2 (hchildren sllPt (by simp)) ht2 hthsll
      refine ⟨(), ?_⟩
      simp [ptreeSpeclineListHOL, tokcheckHOL, Misc.Grammar.destLf,
        Misc.Grammar.destTokSym, hsllEq]
    · have hlen : children.length = 0 := by
        have h := matchesProduction_length [] (children.map treeHead) hm
        simp only [List.length_nil, List.length_map] at h
        omega
      have hnil : children = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨(), ?_⟩
      simp [ptreeSpeclineListHOL]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `SpecLineList_OK`: a valid `cmlG` tree with head
    `nSpecLineList` reads back as the specification-line list. Proof length
    (Q27): about 130 Lean lines against HOL's 13-line script (roughly 10x);
    the extra length is the explicit `ptree_ind`-with-list-motive recursion
    and token splits. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "SpecLineList_OK"]
theorem specLineList_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nSpecLineList) ∧ toks.map .tok = treeFringe pt) :
    ∃ sl : Unit, ptreeSpeclineListHOL pt = some sl := by
  obtain ⟨hval, hhead, hfr⟩ := h
  exact specLineList_ok_aux pt toks hval hfr hhead

/-- Exact port of HOL `SignatureValue_OK`: a valid `cmlG` tree with head
    `nSignatureValue` reads back as the signature value. Proof length (Q27):
    about 60 Lean lines against HOL's 5-line script (roughly 12x); the extra
    length is the explicit production-length and atom-match decomposition. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "SignatureValue_OK"]
theorem signatureValue_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      treeHead pt = .nt (.inl .nSignatureValue) ∧ toks.map .tok = treeFringe pt) :
    ∃ sv : Unit, ptreeSignatureValueHOL pt = some sv := by
  obtain ⟨hval, hhead, hfr⟩ := h
  cases pt with
  | leaf entry =>
      obtain ⟨s, l⟩ := entry
      cases s with
      | tok t => simp [treeHead] at hhead
      | nt r =>
          simp only [treeHead] at hhead
          simp only [treeFringe] at hfr
          cases toks with
          | nil => simp at hfr
          | cons t ts => simp at hfr
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [validPtree.eq_2] at hval
      obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nSignatureValue).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      have hlen : children.length = 3 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.terminal .sigT,
           CakeParser.CfgGrammar.Atom.nonterminal .nSpecLineList,
           CakeParser.CfgGrammar.Atom.terminal .endT]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨sigtok, sllPt, endtok, rfl⟩ := list_eq_three hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
        Bool.and_true] at hm
      obtain ⟨hsig, hsll, hend⟩ := hm
      have hthsig : treeHead sigtok = .tok .sigT :=
        matchesAtom_terminal (by simpa using hsig)
      have hthsll : treeHead sllPt = .nt (.inl .nSpecLineList) :=
        matchesAtom_nonterminal (by simpa using hsll)
      have hthend : treeHead endtok = .tok .endT :=
        matchesAtom_terminal (by simpa using hend)
      obtain ⟨lsig, rfl⟩ := (treeHead_tok sigtok .sigT).1.mp hthsig
      obtain ⟨lend, rfl⟩ := (treeHead_tok endtok .endT).1.mp hthend
      have hfr' : toks.map .tok =
          [.tok .sigT] ++ (treeFringe sllPt ++ [.tok .endT]) := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .sigT]
        (treeFringe sllPt ++ [.tok .endT]) hfr'
      obtain ⟨t2, _, _, ht2, _⟩ :=
        map_eq_append_split .tok r1 (treeFringe sllPt) [.tok .endT] hr1
      obtain ⟨_, hsllEq⟩ :=
        specLineList_ok sllPt t2 ⟨hchildren sllPt (by simp), hthsll, ht2⟩
      refine ⟨(), ?_⟩
      simp [ptreeSignatureValueHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
        Misc.Grammar.destTokSym, hsllEq]

/-- The pattern reader is `none` on a tree whose head is a different
    nonterminal. -/
private theorem ptreePatternHOL_none_of_nt {loc : Type} {nm m : Nonterminal}
    {pt : TokenTree Nonterminal loc} (h : treeHead pt = .nt (.inl m)) (hne : m ≠ nm) :
    ptreePatternHOL nm pt = none := by
  cases pt with
  | leaf e => simp [ptreePatternHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreePatternHOL.eq_def]
      simp [hne]

/-- The constructor-name reader is `none` on a tree whose head is a different
    nonterminal. -/
private theorem ptreeConstructorNameHOL_none_of_nt {loc : Type} {m : Nonterminal}
    {pt : TokenTree Nonterminal loc} (h : treeHead pt = .nt (.inl m))
    (hne : m ≠ .nConstructorName) : ptreeConstructorNameHOL pt = none := by
  cases pt with
  | leaf e => simp [ptreeConstructorNameHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreeConstructorNameHOL.eq_def]
      simp [hne]

/-- The joint induction statement of HOL's `Pattern_OK0`: for every nonterminal
    in the pattern family the reader succeeds, and the comma-separated pattern
    list reads back non-empty. -/
private def PatternStmt {loc : Type} (pt : TokenTree Nonterminal loc) : Prop :=
  ∀ (N : Nonterminal) (toks : List Token),
    validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
    ((N ∈ [.nPattern, .nPtuple, .nPapp, .nPbase, .nPcons, .nPConApp, .nPas] ∧
        treeHead pt = .nt (.inl N)) → ∃ p : Pat, ptreePatternHOL N pt = some p) ∧
    (treeHead pt = .nt (.inl .nPatternList) →
        ∃ pl : List Pat, ptreePlistHOL pt = some pl ∧ pl ≠ [])

/-- HOL's `ptree_ind` over the mutually recursive pattern readers, with the
    joint statement `PatternStmt` for the tree and its list motive. -/
private theorem pattern_ok0_aux {loc : Type} :
    ∀ pt : TokenTree Nonterminal loc, PatternStmt pt := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := PatternStmt)
    (motive_2 := fun ts => ∀ t, t ∈ ts → PatternStmt t)
    ?_ ?_ ?_ ?_ pt
  · intro p N toks hval hfr
    exact ⟨fun hc => (leaf_nt_head_false hc.2 hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim⟩
  · intro rl children ih N toks hval hfr
    obtain ⟨r, l⟩ := rl
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    constructor
    · rintro ⟨hNmem, hhead⟩
      simp only [treeHead, Symbol.nt.injEq] at hhead
      subst hhead
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hNmem
      rcases hNmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- N = nPattern
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPattern).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPas]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨pas, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthpas : treeHead pas = .nt (.inl .nPas) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe pas := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨p, hp⟩ :=
            (ih pas (by simp) .nPas toks (hchildren pas (by simp)) hfr').1 ⟨by simp, hthpas⟩
          exact ⟨p, by simp [ptreePatternHOL, hp]⟩
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPas,
               CakeParser.CfgGrammar.Atom.terminal .colonT,
               CakeParser.CfgGrammar.Atom.nonterminal .nType]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨pasPt, coltok, typePt, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hpas, hcol, htype⟩ := hm
          have hthpas : treeHead pasPt = .nt (.inl .nPas) :=
            matchesAtom_nonterminal (by simpa using hpas)
          have hthcol : treeHead coltok = .tok .colonT :=
            matchesAtom_terminal (by simpa using hcol)
          have hthtype : treeHead typePt = .nt (.inl .nType) :=
            matchesAtom_nonterminal (by simpa using htype)
          obtain ⟨lcol, rfl⟩ := (treeHead_tok coltok .colonT).1.mp hthcol
          have hfr' : toks.map .tok =
              treeFringe pasPt ++ ([.tok .colonT] ++ treeFringe typePt) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe pasPt)
            ([.tok .colonT] ++ treeFringe typePt) hfr'
          obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .colonT]
            (treeFringe typePt) ht2
          obtain ⟨pc, hpc⟩ :=
            (ih pasPt (by simp) .nPas t1 (hchildren pasPt (by simp)) ht1).1 ⟨by simp, hthpas⟩
          obtain ⟨ty, htyEq, _⟩ :=
            type_ok typePt t4 ⟨hchildren typePt (by simp), ht4, hthtype⟩
          exact ⟨.ptannot pc ty, by
            simp [hpc, htyEq, ptreePatternHOL, tokcheckHOL, Misc.Grammar.destLf,
              Misc.Grammar.destTokSym]⟩
      · -- N = nPtuple
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPtuple).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lparT,
               CakeParser.CfgGrammar.Atom.terminal .rparT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lp, rp, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hlp, hrp⟩ := hm
          have hthlp : treeHead lp = .tok .lparT :=
            matchesAtom_terminal (by simpa using hlp)
          have hthrp : treeHead rp = .tok .rparT :=
            matchesAtom_terminal (by simpa using hrp)
          obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
          obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
          exact ⟨.pcon none [], by
            simp [ptreePatternHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
              Misc.Grammar.destTokSym]⟩
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lparT,
               CakeParser.CfgGrammar.Atom.nonterminal .nPatternList,
               CakeParser.CfgGrammar.Atom.terminal .rparT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lp, plPt, rp, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hlp, hpl, hrp⟩ := hm
          have hthlp : treeHead lp = .tok .lparT :=
            matchesAtom_terminal (by simpa using hlp)
          have hthpl : treeHead plPt = .nt (.inl .nPatternList) :=
            matchesAtom_nonterminal (by simpa using hpl)
          have hthrp : treeHead rp = .tok .rparT :=
            matchesAtom_terminal (by simpa using hrp)
          obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
          obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
          have hfr' : toks.map .tok =
              [.tok .lparT] ++ (treeFringe plPt ++ [.tok .rparT]) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .lparT]
            (treeFringe plPt ++ [.tok .rparT]) hfr'
          obtain ⟨t2, _, _, ht2, _⟩ :=
            map_eq_append_split .tok r1 (treeFringe plPt) [.tok .rparT] hr1
          obtain ⟨pl, hplEq, hne⟩ :=
            (ih plPt (by simp) .nPatternList t2 (hchildren plPt (by simp)) ht2).2 hthpl
          cases pl with
          | nil => exact absurd rfl hne
          | cons p ptl =>
              cases ptl with
              | nil =>
                  exact ⟨p, by
                    simp [hplEq, ptreePatternHOL, tokchecklHOL, tokcheckHOL,
                      Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
              | cons q rest =>
                  exact ⟨.pcon none (p :: q :: rest), by
                    simp [hplEq, ptreePatternHOL, tokchecklHOL, tokcheckHOL,
                      Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
      · -- N = nPapp
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPapp).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPConApp,
               CakeParser.CfgGrammar.Atom.nonterminal .nPbase]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨cappPt, basePt, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hcapp, hbase⟩ := hm
          have hthcapp : treeHead cappPt = .nt (.inl .nPConApp) :=
            matchesAtom_nonterminal (by simpa using hcapp)
          have hthbase : treeHead basePt = .nt (.inl .nPbase) :=
            matchesAtom_nonterminal (by simpa using hbase)
          have hfr' : toks.map .tok = treeFringe cappPt ++ treeFringe basePt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ :=
            map_eq_append_split .tok toks (treeFringe cappPt) (treeFringe basePt) hfr'
          obtain ⟨capp, hcappEq⟩ :=
            (ih cappPt (by simp) .nPConApp t1 (hchildren cappPt (by simp)) ht1).1
              ⟨by simp, hthcapp⟩
          obtain ⟨b, hbEq⟩ :=
            (ih basePt (by simp) .nPbase t2 (hchildren basePt (by simp)) ht2).1
              ⟨by simp, hthbase⟩
          exact ⟨maybeHandleRefHOL (papplyHOL capp b), by
            simp [hcappEq, hbEq, ptreePatternHOL]⟩
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPbase]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨basePt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthbase : treeHead basePt = .nt (.inl .nPbase) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe basePt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨b, hbEq⟩ :=
            (ih basePt (by simp) .nPbase toks (hchildren basePt (by simp)) hfr').1
              ⟨by simp, hthbase⟩
          exact ⟨b, by
            simp [hbEq, ptreePatternHOL]⟩
      · -- N = nPbase
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPbase).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
        · -- [nV]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nV]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthvic : treeHead vic = .nt (.inl .nV) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe vic := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨vname, hvname⟩ :=
            v_ok vic toks ⟨hchildren vic (by simp), hthvic, hfr'⟩
          have hpn : ptreePatternHOL .nPtuple vic = none :=
            ptreePatternHOL_none_of_nt hthvic (by simp)
          have hcn : ptreeConstructorNameHOL vic = none :=
            ptreeConstructorNameHOL_none_of_nt hthvic (by simp)
          exact ⟨.pvar vname, by simp [hvname, hpn, hcn, ptreePatternHOL]⟩
        · -- [nConstructorName]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nConstructorName]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthvic : treeHead vic = .nt (.inl .nConstructorName) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe vic := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨cname, hcname⟩ :=
            constructorName_ok vic toks ⟨hchildren vic (by simp), hthvic, hfr'⟩
          have hpn : ptreePatternHOL .nPtuple vic = none :=
            ptreePatternHOL_none_of_nt hthvic (by simp)
          exact ⟨.pcon (some cname) [], by simp [hcname, hpn, ptreePatternHOL]⟩
        · -- [check isInt]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.check .isInt]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          obtain ⟨i, hth⟩ := matchesAtom_check_isInt (by simpa using hm)
          obtain ⟨lvic, rfl⟩ := (treeHead_tok vic (.intT i)).1.mp hth
          exact ⟨.plit (.intLit i), by
            simp [ptreePatternHOL, ptreeConstructorNameHOL, ptreeVHOL, tokcheckHOL,
              Misc.Grammar.destLf, Misc.Grammar.destTokSym, CakeParser.destIntT,
              CakeParser.destStringT, CakeParser.destCharT]⟩
        · -- [check isString]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.check .isString]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          obtain ⟨s, hth⟩ := matchesAtom_check_isString (by simpa using hm)
          obtain ⟨lvic, rfl⟩ := (treeHead_tok vic (.stringT s)).1.mp hth
          exact ⟨.plit (.strLit s), by
            simp [ptreePatternHOL, ptreeConstructorNameHOL, ptreeVHOL, tokcheckHOL,
              Misc.Grammar.destLf, Misc.Grammar.destTokSym, CakeParser.destIntT,
              CakeParser.destStringT, CakeParser.destCharT]⟩
        · -- [check isChar]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.check .isChar]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          obtain ⟨c, hth⟩ := matchesAtom_check_isChar (by simpa using hm)
          obtain ⟨lvic, rfl⟩ := (treeHead_tok vic (.charT c)).1.mp hth
          exact ⟨.plit (.char c), by
            simp [ptreePatternHOL, ptreeConstructorNameHOL, ptreeVHOL, tokcheckHOL,
              Misc.Grammar.destLf, Misc.Grammar.destTokSym, CakeParser.destIntT,
              CakeParser.destStringT, CakeParser.destCharT]⟩
        · -- [nPtuple]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPtuple]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthvic : treeHead vic = .nt (.inl .nPtuple) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe vic := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨p, hp⟩ :=
            (ih vic (by simp) .nPtuple toks (hchildren vic (by simp)) hfr').1
              ⟨by simp, hthvic⟩
          exact ⟨p, by
            simp [hp, ptreePatternHOL]⟩
        · -- [underbarT]
          have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .underbarT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vic, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthvic : treeHead vic = .tok .underbarT :=
            matchesAtom_terminal (by simpa using hm)
          obtain ⟨lvic, rfl⟩ := (treeHead_tok vic .underbarT).1.mp hthvic
          exact ⟨.pany, by
            simp [ptreePatternHOL, ptreeConstructorNameHOL, ptreeVHOL, tokcheckHOL,
              Misc.Grammar.destLf, Misc.Grammar.destTokSym, CakeParser.destIntT,
              CakeParser.destStringT, CakeParser.destCharT]⟩
        · -- [lbrackT, rbrackT]
          have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lbrackT,
               CakeParser.CfgGrammar.Atom.terminal .rbrackT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lb, rb, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hlb, hrb⟩ := hm
          have hthlb : treeHead lb = .tok .lbrackT :=
            matchesAtom_terminal (by simpa using hlb)
          have hthrb : treeHead rb = .tok .rbrackT :=
            matchesAtom_terminal (by simpa using hrb)
          obtain ⟨llb, rfl⟩ := (treeHead_tok lb .lbrackT).1.mp hthlb
          obtain ⟨lrb, rfl⟩ := (treeHead_tok rb .rbrackT).1.mp hthrb
          exact ⟨.pcon (some (.short (ofString "[]"))) [], by
            simp [ptreePatternHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
              Misc.Grammar.destTokSym]⟩
        · -- [lbrackT, nPatternList, rbrackT]
          have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .lbrackT,
               CakeParser.CfgGrammar.Atom.nonterminal .nPatternList,
               CakeParser.CfgGrammar.Atom.terminal .rbrackT]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lb, plPt, rb, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hlb, hpl, hrb⟩ := hm
          have hthlb : treeHead lb = .tok .lbrackT :=
            matchesAtom_terminal (by simpa using hlb)
          have hthpl : treeHead plPt = .nt (.inl .nPatternList) :=
            matchesAtom_nonterminal (by simpa using hpl)
          have hthrb : treeHead rb = .tok .rbrackT :=
            matchesAtom_terminal (by simpa using hrb)
          obtain ⟨llb, rfl⟩ := (treeHead_tok lb .lbrackT).1.mp hthlb
          obtain ⟨lrb, rfl⟩ := (treeHead_tok rb .rbrackT).1.mp hthrb
          have hfr' : toks.map .tok =
              [.tok .lbrackT] ++ (treeFringe plPt ++ [.tok .rbrackT]) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .lbrackT]
            (treeFringe plPt ++ [.tok .rbrackT]) hfr'
          obtain ⟨t2, _, _, ht2, _⟩ :=
            map_eq_append_split .tok r1 (treeFringe plPt) [.tok .rbrackT] hr1
          obtain ⟨pl, hplEq, _⟩ :=
            (ih plPt (by simp) .nPatternList t2 (hchildren plPt (by simp)) ht2).2 hthpl
          exact ⟨pl.foldr
              (fun p a => .pcon (some (.short (ofString "::"))) [p, a])
              (.pcon (some (.short (ofString "[]"))) []), by
            simp [hplEq, ptreePatternHOL, tokchecklHOL, tokcheckHOL,
              Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
        · -- [opT, nOpID]
          have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.terminal .opT,
               CakeParser.CfgGrammar.Atom.nonterminal .nOpID]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨lb, rb, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hlb, hrb⟩ := hm
          have hthlb : treeHead lb = .tok .opT :=
            matchesAtom_terminal (by simpa using hlb)
          have hthrb : treeHead rb = .nt (.inl .nOpID) :=
            matchesAtom_nonterminal (by simpa using hrb)
          obtain ⟨llb, rfl⟩ := (treeHead_tok lb .opT).1.mp hthlb
          have hfr' : toks.map .tok = [.tok .opT] ++ treeFringe rb := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .opT]
            (treeFringe rb) hfr'
          obtain ⟨astv, hastv, hshape⟩ :=
            opID_ok rb t2 ⟨hthrb, ht2, hchildren rb (by simp)⟩
          rcases hshape with ⟨cnm, rfl⟩ | ⟨v, rfl⟩
          · exact ⟨.pcon cnm [], by
              simp [hastv, ptreePatternHOL, etoPatHOL, tokchecklHOL, tokcheckHOL,
                Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
          · cases v with
            | short n =>
                exact ⟨.pvar n, by
                  simp [hastv, ptreePatternHOL, etoPatHOL, tokchecklHOL, tokcheckHOL,
                    Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
            | long str n =>
                exact ⟨.pcon (some (.long str n)) [], by
                  simp [hastv, ptreePatternHOL, etoPatHOL, tokchecklHOL, tokcheckHOL,
                    Misc.Grammar.destLf, Misc.Grammar.destTokSym]⟩
      · -- N = nPcons
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPcons).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPapp,
               CakeParser.CfgGrammar.Atom.terminal (.symbolT (ofString "::")),
               CakeParser.CfgGrammar.Atom.nonterminal .nPcons]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨papt, consTok, pconsPt, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hpapt, hcons, hpcons⟩ := hm
          have hthpapt : treeHead papt = .nt (.inl .nPapp) :=
            matchesAtom_nonterminal (by simpa using hpapt)
          have hthcons : treeHead consTok = .tok (.symbolT (ofString "::")) :=
            matchesAtom_terminal (by simpa using hcons)
          have hthpcons : treeHead pconsPt = .nt (.inl .nPcons) :=
            matchesAtom_nonterminal (by simpa using hpcons)
          obtain ⟨lcons, rfl⟩ := (treeHead_tok consTok (.symbolT (ofString "::"))).1.mp hthcons
          have hfr' : toks.map .tok =
              treeFringe papt ++ ([.tok (.symbolT (ofString "::"))] ++ treeFringe pconsPt) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe papt)
            ([.tok (.symbolT (ofString "::"))] ++ treeFringe pconsPt) hfr'
          obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2
            [.tok (.symbolT (ofString "::"))] (treeFringe pconsPt) ht2
          obtain ⟨pa, hpa⟩ :=
            (ih papt (by simp) .nPapp t1 (hchildren papt (by simp)) ht1).1
              ⟨by simp, hthpapt⟩
          obtain ⟨patt, hpatt⟩ :=
            (ih pconsPt (by simp) .nPcons t4 (hchildren pconsPt (by simp)) ht4).1
              ⟨by simp, hthpcons⟩
          exact ⟨.pcon (some (.short (ofString "::"))) [pa, patt], by
            simp [hpa, hpatt, ptreePatternHOL, tokcheckHOL, Misc.Grammar.destLf,
              Misc.Grammar.destTokSym]⟩
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPapp]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨papt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthpapt : treeHead papt = .nt (.inl .nPapp) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe papt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨pa, hpa⟩ :=
            (ih papt (by simp) .nPapp toks (hchildren papt (by simp)) hfr').1
              ⟨by simp, hthpapt⟩
          exact ⟨pa, by
            simp [hpa, ptreePatternHOL]⟩
      · -- N = nPConApp
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPConApp).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nConstructorName]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨cnPt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthcn : treeHead cnPt = .nt (.inl .nConstructorName) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe cnPt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨cname, hcname⟩ :=
            constructorName_ok cnPt toks ⟨hchildren cnPt (by simp), hthcn, hfr'⟩
          exact ⟨.pcon (some cname) [], by
            simp [hcname, ptreePatternHOL]⟩
        · have hlen : children.length = 2 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPConApp,
               CakeParser.CfgGrammar.Atom.nonterminal .nPbase]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨cappPt, basePt, rfl⟩ := list_eq_two hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hcapp, hbase⟩ := hm
          have hthcapp : treeHead cappPt = .nt (.inl .nPConApp) :=
            matchesAtom_nonterminal (by simpa using hcapp)
          have hthbase : treeHead basePt = .nt (.inl .nPbase) :=
            matchesAtom_nonterminal (by simpa using hbase)
          have hfr' : toks.map .tok = treeFringe cappPt ++ treeFringe basePt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ :=
            map_eq_append_split .tok toks (treeFringe cappPt) (treeFringe basePt) hfr'
          obtain ⟨capp, hcappEq⟩ :=
            (ih cappPt (by simp) .nPConApp t1 (hchildren cappPt (by simp)) ht1).1
              ⟨by simp, hthcapp⟩
          obtain ⟨b, hbEq⟩ :=
            (ih basePt (by simp) .nPbase t2 (hchildren basePt (by simp)) ht2).1
              ⟨by simp, hthbase⟩
          exact ⟨papplyHOL capp b, by
            simp [hcappEq, hbEq, ptreePatternHOL]⟩
      · -- N = nPas
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions .nPas).any
              (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
          Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
        rcases hm with hm | hm
        · have hlen : children.length = 3 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nV,
               CakeParser.CfgGrammar.Atom.terminal .asT,
               CakeParser.CfgGrammar.Atom.nonterminal .nPcons]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨vt, asTok, papt, rfl⟩ := list_eq_three hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
            Bool.and_true] at hm
          obtain ⟨hvt, hasTok, hpapt⟩ := hm
          have hthvt : treeHead vt = .nt (.inl .nV) :=
            matchesAtom_nonterminal (by simpa using hvt)
          have hthas : treeHead asTok = .tok .asT :=
            matchesAtom_terminal (by simpa using hasTok)
          have hthpapt : treeHead papt = .nt (.inl .nPcons) :=
            matchesAtom_nonterminal (by simpa using hpapt)
          obtain ⟨las, rfl⟩ := (treeHead_tok asTok .asT).1.mp hthas
          have hfr' : toks.map .tok = treeFringe vt ++ ([.tok .asT] ++ treeFringe papt) := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe vt)
            ([.tok .asT] ++ treeFringe papt) hfr'
          obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .asT]
            (treeFringe papt) ht2
          obtain ⟨vtt, hvtt⟩ := v_ok vt t1 ⟨hchildren vt (by simp), hthvt, ht1⟩
          obtain ⟨pa, hpa⟩ :=
            (ih papt (by simp) .nPcons t4 (hchildren papt (by simp)) ht4).1
              ⟨by simp, hthpapt⟩
          exact ⟨.pas pa vtt, by
            simp [hvtt, hpa, ptreePatternHOL, tokcheckHOL, Misc.Grammar.destLf,
              Misc.Grammar.destTokSym]⟩
        · have hlen : children.length = 1 := by
            have h := matchesProduction_length
              [CakeParser.CfgGrammar.Atom.nonterminal .nPcons]
              (children.map treeHead) hm
            simp only [List.length_cons, List.length_nil, List.length_map] at h
            omega
          obtain ⟨papt, rfl⟩ := list_eq_one hlen
          simp only [List.map_cons, List.map_nil] at hm
          simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
          have hthpapt : treeHead papt = .nt (.inl .nPcons) :=
            matchesAtom_nonterminal (by simpa using hm)
          have hfr' : toks.map .tok = treeFringe papt := by
            rw [hfr]
            simp [treeFringe, treesFringe]
          obtain ⟨pa, hpa⟩ :=
            (ih papt (by simp) .nPcons toks (hchildren papt (by simp)) hfr').1
              ⟨by simp, hthpapt⟩
          exact ⟨pa, by
            simp [hpa, ptreePatternHOL]⟩
    · intro hhead2
      simp only [treeHead, Symbol.nt.injEq] at hhead2
      subst hhead2
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
      have hprods : prods = fun rhs =>
          (CakeParser.CfgGrammar.productions .nPatternList).any
            (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
        (Option.some.inj hlook).symm
      rw [hprods] at hm
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
      rcases hm with hm | hm
      · have hlen : children.length = 1 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nPattern]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨pPt, rfl⟩ := list_eq_one hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
        have hthp : treeHead pPt = .nt (.inl .nPattern) :=
          matchesAtom_nonterminal (by simpa using hm)
        have hfr' : toks.map .tok = treeFringe pPt := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨p, hp⟩ :=
          (ih pPt (by simp) .nPattern toks (hchildren pPt (by simp)) hfr').1
            ⟨by simp, hthp⟩
        exact ⟨[p], by
          simp [hp, ptreePlistHOL]⟩
      · have hlen : children.length = 3 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
             CakeParser.CfgGrammar.Atom.terminal .commaT,
             CakeParser.CfgGrammar.Atom.nonterminal .nPatternList]
            (children.map treeHead) hm
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨pPt, comTok, plPt, rfl⟩ := list_eq_three hlen
        simp only [List.map_cons, List.map_nil] at hm
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hm
        obtain ⟨hp, hcom, hpl⟩ := hm
        have hthp : treeHead pPt = .nt (.inl .nPattern) :=
          matchesAtom_nonterminal (by simpa using hp)
        have hthcom : treeHead comTok = .tok .commaT :=
          matchesAtom_terminal (by simpa using hcom)
        have hthpl : treeHead plPt = .nt (.inl .nPatternList) :=
          matchesAtom_nonterminal (by simpa using hpl)
        obtain ⟨lcom, rfl⟩ := (treeHead_tok comTok .commaT).1.mp hthcom
        have hfr' : toks.map .tok = treeFringe pPt ++ ([.tok .commaT] ++ treeFringe plPt) := by
          rw [hfr]
          simp [treeFringe, treesFringe]
        obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe pPt)
          ([.tok .commaT] ++ treeFringe plPt) hfr'
        obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .commaT]
          (treeFringe plPt) ht2
        obtain ⟨p, hpEq⟩ :=
          (ih pPt (by simp) .nPattern t1 (hchildren pPt (by simp)) ht1).1
            ⟨by simp, hthp⟩
        obtain ⟨pl, hplEq, _⟩ :=
          (ih plPt (by simp) .nPatternList t4 (hchildren plPt (by simp)) ht4).2 hthpl
        exact ⟨p :: pl, by
          simp [hpEq, hplEq, ptreePlistHOL, tokcheckHOL, Misc.Grammar.destLf,
            Misc.Grammar.destTokSym]⟩
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `Pattern_OK0`: for every nonterminal in the pattern
    family a valid `cmlG` tree with that head reads back as a pattern, and a
    `nPatternList` tree reads back as a non-empty pattern list. Proof length
    (Q27): about 480 Lean lines against HOL's 34-line script (roughly 14x);
    the extra length is the explicit production and atom decomposition. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Pattern_OK0"]
theorem pattern_ok0 {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (N : Nonterminal)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt) :
    (N ∈ [.nPattern, .nPtuple, .nPapp, .nPbase, .nPcons, .nPConApp, .nPas] ∧
        treeHead pt = .nt (.inl N) → ∃ p : Pat, ptreePatternHOL N pt = some p) ∧
      (treeHead pt = .nt (.inl .nPatternList) →
        ∃ pl : List Pat, ptreePlistHOL pt = some pl ∧ pl ≠ []) := by
  obtain ⟨hval, hfr⟩ := h
  exact pattern_ok0_aux pt N toks hval hfr

/-- Exact port of HOL `Pattern_OK`: a valid `cmlG` tree with head `nPattern`
    reads back as a pattern. HOL derives this mechanically from the first
    conjunct of `Pattern_OK0` at `N = nPattern`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Pattern_OK"]
theorem pattern_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      toks.map .tok = treeFringe pt ∧ treeHead pt = .nt (.inl .nPattern)) :
    ∃ p : Pat, ptreePatternHOL .nPattern pt = some p := by
  obtain ⟨hval, hfr, hhead⟩ := h
  exact (pattern_ok0 pt toks .nPattern ⟨hval, hfr⟩).1 ⟨by simp, hhead⟩

/-- The non-empty `nPbase` list reader, by structural induction on the tree,
    mirroring HOL's `ptree_ind` with a list motive. -/
private theorem pbaseList1_ok_aux {loc : Type} :
    ∀ (pt : TokenTree Nonterminal loc) (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nPbaseList1) →
      ∃ pl : List Pat, ptreePbaseList1HOL pt = some pl ∧ 0 < pl.length := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := fun pt => ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
      treeHead pt = .nt (.inl .nPbaseList1) →
      ∃ pl : List Pat, ptreePbaseList1HOL pt = some pl ∧ 0 < pl.length)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ∀ (toks : List Token),
      validPtree CakeParser.CfgGrammar.cmlGrammar t → toks.map .tok = treeFringe t →
      treeHead t = .nt (.inl .nPbaseList1) →
      ∃ pl : List Pat, ptreePbaseList1HOL t = some pl ∧ 0 < pl.length)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr hhead
    exact (leaf_nt_head_false hhead hfr).elim
  · intro rl children ih toks hval hfr hhead
    obtain ⟨r, l⟩ := rl
    simp only [treeHead, Symbol.nt.injEq] at hhead
    subst hhead
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
    have hprods : prods = fun rhs =>
        (CakeParser.CfgGrammar.productions .nPbaseList1).any
          (fun pattern => CakeParser.CfgGrammar.matchesProduction pattern rhs) = true :=
      (Option.some.inj hlook).symm
    rw [hprods] at hm
    simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
      Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
    rcases hm with hm | hm
    · have hlen : children.length = 1 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nPbase]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨pPt, rfl⟩ := list_eq_one hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
      have hthp : treeHead pPt = .nt (.inl .nPbase) :=
        matchesAtom_nonterminal (by simpa using hm)
      have hfr' : toks.map .tok = treeFringe pPt := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨p, hp⟩ :=
        (pattern_ok0 pPt toks .nPbase ⟨hchildren pPt (by simp), hfr'⟩).1
          ⟨by simp, hthp⟩
      refine ⟨[p], ?_⟩
      rw [ptreePbaseList1HOL.eq_def]
      simp [hp]
    · have hlen : children.length = 2 := by
        have h := matchesProduction_length
          [CakeParser.CfgGrammar.Atom.nonterminal .nPbase,
           CakeParser.CfgGrammar.Atom.nonterminal .nPbaseList1]
          (children.map treeHead) hm
        simp only [List.length_cons, List.length_nil, List.length_map] at h
        omega
      obtain ⟨pPt, plPt, rfl⟩ := list_eq_two hlen
      simp only [List.map_cons, List.map_nil] at hm
      simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
        Bool.and_true] at hm
      obtain ⟨hp, hpl⟩ := hm
      have hthp : treeHead pPt = .nt (.inl .nPbase) :=
        matchesAtom_nonterminal (by simpa using hp)
      have hthpl : treeHead plPt = .nt (.inl .nPbaseList1) :=
        matchesAtom_nonterminal (by simpa using hpl)
      have hfr' : toks.map .tok = treeFringe pPt ++ treeFringe plPt := by
        rw [hfr]
        simp [treeFringe, treesFringe]
      obtain ⟨t1, t2, _, ht1, ht2⟩ :=
        map_eq_append_split .tok toks (treeFringe pPt) (treeFringe plPt) hfr'
      obtain ⟨p, hpEq⟩ :=
        (pattern_ok0 pPt t1 .nPbase ⟨hchildren pPt (by simp), ht1⟩).1 ⟨by simp, hthp⟩
      obtain ⟨pl, hplEq, _⟩ :=
        ih plPt (by simp) t2 (hchildren plPt (by simp)) ht2 hthpl
      refine ⟨p :: pl, ?_⟩
      rw [ptreePbaseList1HOL.eq_def]
      simp [hpEq, hplEq]
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `PbaseList1_OK`: a valid `cmlG` tree with head
    `nPbaseList1` reads back as a non-empty pattern list. Proof length (Q27):
    about 100 Lean lines against HOL's 18-line script (roughly 6x); the extra
    length is the explicit `ptree_ind`-with-list-motive recursion. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "PbaseList1_OK"]
theorem pbaseList1_ok {loc : Type} (pt : TokenTree Nonterminal loc) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧
      toks.map .tok = treeFringe pt ∧ treeHead pt = .nt (.inl .nPbaseList1)) :
    ∃ pl : List Pat, ptreePbaseList1HOL pt = some pl ∧ 0 < pl.length := by
  obtain ⟨hval, hfr, hhead⟩ := h
  exact pbaseList1_ok_aux pt toks hval hfr hhead

open Flapjack.AstHOL

local notation "Exp" => AstHOL.Exp

/-- The joint induction statement of HOL's `E_OK0`: every expression
    nonterminal reads back as an expression, and the auxiliary nonterminals
    (`nEseq`, `nPEs`, `nElist2`, `nElist1`, `nLetDecs`, `nPE`, `nLetDec`,
    `nAndFDecls`, `nFDecl`, `nPEsfx`) read back as their payloads. -/
private def ExprStmt (pt : Mlptree) : Prop :=
  ∀ (N : Nonterminal) (toks : List Token),
    validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
    ((N ∈ [.nE, .nEhandle, .nElogicOR, .nElogicAND, .nEtuple, .nEmult, .nEadd,
          .nElistop, .nErel, .nEcomp, .nEbefore, .nEtyped, .nEapp, .nEbase] ∧
        treeHead pt = .nt (.inl N)) → ∃ t : Exp, ptreeExprHOL N pt = some t) ∧
    (treeHead pt = .nt (.inl .nEseq) →
        ∃ el : List Exp, ptreeEseqHOL pt = some el ∧ el ≠ []) ∧
    (treeHead pt = .nt (.inl .nPEs) →
        ∃ pes : List (Pat × Exp), ptreePEsHOL pt = some pes) ∧
    (treeHead pt = .nt (.inl .nElist2) →
        ∃ el : List Exp, ptreeExprlistHOL .nElist2 pt = some el) ∧
    (treeHead pt = .nt (.inl .nElist1) →
        ∃ el : List Exp, ptreeExprlistHOL .nElist1 pt = some el) ∧
    (treeHead pt = .nt (.inl .nLetDecs) →
        ∃ lds : List (Sum (Pat × Exp) (List (MlString × MlString × Exp))),
          ptreeLetDecsHOL pt = some lds) ∧
    (treeHead pt = .nt (.inl .nPE) →
        ∃ pe : Exp × List (Pat × Exp), ptreePEHOL pt = some pe) ∧
    (treeHead pt = .nt (.inl .nLetDec) →
        ∃ ld : Sum (Pat × Exp) (List (MlString × MlString × Exp)),
          ptreeLetDecHOL pt = some ld) ∧
    (treeHead pt = .nt (.inl .nAndFDecls) →
        ∃ fds : List (MlString × MlString × Exp), ptreeAndFDeclsHOL pt = some fds) ∧
    (treeHead pt = .nt (.inl .nFDecl) →
        ∃ fd : MlString × MlString × Exp, ptreeFDeclHOL pt = some fd) ∧
    (treeHead pt = .nt (.inl .nPEsfx) →
        ∃ hp : Bool, ∃ pes : List (Pat × Exp), ptreePEsfxHOL pt = some (hp, pes))

private theorem exprStmt_expr {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hmem : N ∈ [.nE, .nEhandle, .nElogicOR, .nElogicAND, .nEtuple, .nEmult, .nEadd,
      .nElistop, .nErel, .nEcomp, .nEbefore, .nEtyped, .nEapp, .nEbase])
    (hhead : treeHead pt = .nt (.inl N)) :
    ∃ t : Exp, ptreeExprHOL N pt = some t :=
  (h N toks hval hfr).1 ⟨hmem, hhead⟩

private theorem exprStmt_eSeq {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nEseq)) :
    ∃ el : List Exp, ptreeEseqHOL pt = some el ∧ el ≠ [] :=
  (h N toks hval hfr).2.1 hhead

private theorem exprStmt_pEs {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nPEs)) :
    ∃ pes : List (Pat × Exp), ptreePEsHOL pt = some pes :=
  (h N toks hval hfr).2.2.1 hhead

private theorem exprStmt_eList2 {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nElist2)) :
    ∃ el : List Exp, ptreeExprlistHOL .nElist2 pt = some el :=
  (h N toks hval hfr).2.2.2.1 hhead

private theorem exprStmt_eList1 {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nElist1)) :
    ∃ el : List Exp, ptreeExprlistHOL .nElist1 pt = some el :=
  (h N toks hval hfr).2.2.2.2.1 hhead

private theorem exprStmt_letDecs {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nLetDecs)) :
    ∃ lds : List (Sum (Pat × Exp) (List (MlString × MlString × Exp))),
      ptreeLetDecsHOL pt = some lds :=
  (h N toks hval hfr).2.2.2.2.2.1 hhead

private theorem exprStmt_pE {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nPE)) :
    ∃ pe : Exp × List (Pat × Exp), ptreePEHOL pt = some pe :=
  (h N toks hval hfr).2.2.2.2.2.2.1 hhead

private theorem exprStmt_letDec {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nLetDec)) :
    ∃ ld : Sum (Pat × Exp) (List (MlString × MlString × Exp)),
      ptreeLetDecHOL pt = some ld :=
  (h N toks hval hfr).2.2.2.2.2.2.2.1 hhead

private theorem exprStmt_andFDecls {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nAndFDecls)) :
    ∃ fds : List (MlString × MlString × Exp), ptreeAndFDeclsHOL pt = some fds :=
  (h N toks hval hfr).2.2.2.2.2.2.2.2.1 hhead

private theorem exprStmt_fDecl {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nFDecl)) :
    ∃ fd : MlString × MlString × Exp, ptreeFDeclHOL pt = some fd :=
  (h N toks hval hfr).2.2.2.2.2.2.2.2.2.1 hhead

private theorem exprStmt_pEsfx {pt : Mlptree} (h : ExprStmt pt) (N : Nonterminal)
    (toks : List Token) (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt) (hhead : treeHead pt = .nt (.inl .nPEsfx)) :
    ∃ hp : Bool, ∃ pes : List (Pat × Exp), ptreePEsfxHOL pt = some (hp, pes) :=
  (h N toks hval hfr).2.2.2.2.2.2.2.2.2.2 hhead

/-- `nEhandle`: either a bare `nElogicOR` or `e handle pes`. -/
private theorem expr_node_nEhandle (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEhandle).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEhandle, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEhandle (.node (.inl .nEhandle, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicOR]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nElogicOR) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nElogicOR toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicOR,
         CakeParser.CfgGrammar.Atom.terminal .handleT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, htok, pesPt, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, ht, hpes⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nElogicOR) :=
      matchesAtom_nonterminal (by simpa using h1)
    have htht : treeHead htok = .tok .handleT :=
      matchesAtom_terminal (by simpa using ht)
    have hthpes : treeHead pesPt = .nt (.inl .nPEs) :=
      matchesAtom_nonterminal (by simpa using hpes)
    obtain ⟨lhtok, rfl⟩ := (treeHead_tok htok .handleT).1.mp htht
    have hfr' : toks.map .tok = treeFringe e1 ++ ([.tok .handleT] ++ treeFringe pesPt) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe e1)
      ([.tok .handleT] ++ treeFringe pesPt) hfr'
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .handleT]
      (treeFringe pesPt) ht2
    obtain ⟨e, he⟩ := exprStmt_expr (ih e1 (by simp)) .nElogicOR t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨pes, hpesEq⟩ := exprStmt_pEs (ih pesPt (by simp)) .nPEs t4
      (hchildren pesPt (by simp)) ht4 hthpes
    refine ⟨bindLoc (.handle e pes) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
      he, hpesEq]

/-- `nElogicOR`: either a bare `nElogicAND` or `a orelse b`. -/
private theorem expr_node_nElogicOR (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nElogicOR).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nElogicOR, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nElogicOR (.node (.inl .nElogicOR, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicOR,
         CakeParser.CfgGrammar.Atom.terminal .orelseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nElogicAND]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, htok, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, ht, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nElogicOR) :=
      matchesAtom_nonterminal (by simpa using h1)
    have htht : treeHead htok = .tok .orelseT :=
      matchesAtom_terminal (by simpa using ht)
    have hth2 : treeHead e2 = .nt (.inl .nElogicAND) :=
      matchesAtom_nonterminal (by simpa using h2)
    obtain ⟨lhtok, rfl⟩ := (treeHead_tok htok .orelseT).1.mp htht
    have hfr' : toks.map .tok = treeFringe e1 ++ ([.tok .orelseT] ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe e1)
      ([.tok .orelseT] ++ treeFringe e2) hfr'
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .orelseT]
      (treeFringe e2) ht2
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nElogicOR t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nElogicAND t4
      (hchildren e2 (by simp)) ht4 (by simp) hth2
    refine ⟨bindLoc (.log .orelse a1 a2) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
      ha1, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicAND]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nElogicAND) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nElogicAND toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nElogicAND`: either a bare `nEtyped` or `a andalso b`. -/
private theorem expr_node_nElogicAND (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nElogicAND).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nElogicAND, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nElogicAND (.node (.inl .nElogicAND, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicAND,
         CakeParser.CfgGrammar.Atom.terminal .andalsoT,
         CakeParser.CfgGrammar.Atom.nonterminal .nEtyped]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, htok, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, ht, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nElogicAND) :=
      matchesAtom_nonterminal (by simpa using h1)
    have htht : treeHead htok = .tok .andalsoT :=
      matchesAtom_terminal (by simpa using ht)
    have hth2 : treeHead e2 = .nt (.inl .nEtyped) :=
      matchesAtom_nonterminal (by simpa using h2)
    obtain ⟨lhtok, rfl⟩ := (treeHead_tok htok .andalsoT).1.mp htht
    have hfr' : toks.map .tok = treeFringe e1 ++ ([.tok .andalsoT] ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe e1)
      ([.tok .andalsoT] ++ treeFringe e2) hfr'
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .andalsoT]
      (treeFringe e2) ht2
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nElogicAND t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nEtyped t4
      (hchildren e2 (by simp)) ht4 (by simp) hth2
    refine ⟨bindLoc (.log .andalso a1 a2) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
      ha1, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEtyped]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEtyped) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEtyped toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEtyped`: either a bare `nEbefore` or `e : ty`. -/
private theorem expr_node_nEtyped (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEtyped).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEtyped, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEtyped (.node (.inl .nEtyped, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEbefore]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEbefore) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEbefore toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEbefore,
         CakeParser.CfgGrammar.Atom.terminal .colonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nType]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, htok, tyPt, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, ht, hty⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEbefore) :=
      matchesAtom_nonterminal (by simpa using h1)
    have htht : treeHead htok = .tok .colonT :=
      matchesAtom_terminal (by simpa using ht)
    have hthty : treeHead tyPt = .nt (.inl .nType) :=
      matchesAtom_nonterminal (by simpa using hty)
    obtain ⟨lhtok, rfl⟩ := (treeHead_tok htok .colonT).1.mp htht
    have hfr' : toks.map .tok = treeFringe e1 ++ ([.tok .colonT] ++ treeFringe tyPt) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe e1)
      ([.tok .colonT] ++ treeFringe tyPt) hfr'
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2 [.tok .colonT]
      (treeFringe tyPt) ht2
    obtain ⟨e, he⟩ := exprStmt_expr (ih e1 (by simp)) .nEbefore t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨ty, htyEq, _⟩ := type_ok tyPt t4 ⟨hchildren tyPt (by simp), ht4, hthty⟩
    refine ⟨bindLoc (.tannot e ty) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
      he, htyEq]

/-- `nEbefore`: either a bare `nEcomp` or `a before b`. -/
private theorem expr_node_nEbefore (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEbefore).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEbefore, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEbefore (.node (.inl .nEbefore, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEbefore,
         CakeParser.CfgGrammar.Atom.terminal (.alphaT (ofString "before")),
         CakeParser.CfgGrammar.Atom.nonterminal .nEcomp]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, htok, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, ht, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEbefore) :=
      matchesAtom_nonterminal (by simpa using h1)
    have htht : treeHead htok = .tok (.alphaT (ofString "before")) :=
      matchesAtom_terminal (by simpa using ht)
    have hth2 : treeHead e2 = .nt (.inl .nEcomp) :=
      matchesAtom_nonterminal (by simpa using h2)
    obtain ⟨lhtok, rfl⟩ := (treeHead_tok htok (.alphaT (ofString "before"))).1.mp htht
    have hfr' : toks.map .tok =
        treeFringe e1 ++ ([.tok (.alphaT (ofString "before"))] ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ := map_eq_append_split .tok toks (treeFringe e1)
      ([.tok (.alphaT (ofString "before"))] ++ treeFringe e2) hfr'
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok t2
      [.tok (.alphaT (ofString "before"))] (treeFringe e2) ht2
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEbefore t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nEcomp t4
      (hchildren e2 (by simp)) ht4 (by simp) hth2
    refine ⟨bindLoc (mkBinop (.short (ofString "before")) a1 a2) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym,
      ha1, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEcomp]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEcomp) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEcomp toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEtuple`: `(e1, ..., en)` reads back as a constructor application with no
    name. -/
private theorem expr_node_nEtuple (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEtuple).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEtuple, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEtuple (.node (.inl .nEtuple, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  have hlen : children.length = 3 := by
    have h := matchesProduction_length
      [CakeParser.CfgGrammar.Atom.terminal .lparT,
       CakeParser.CfgGrammar.Atom.nonterminal .nElist2,
       CakeParser.CfgGrammar.Atom.terminal .rparT]
      (children.map treeHead) hm
    simp only [List.length_cons, List.length_nil, List.length_map] at h
    omega
  obtain ⟨lp, el2, rp, rfl⟩ := list_eq_three hlen
  simp only [List.map_cons, List.map_nil] at hm
  simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
    Bool.and_true] at hm
  obtain ⟨hlp, hel2, hrp⟩ := hm
  have hthlp : treeHead lp = .tok .lparT :=
    matchesAtom_terminal (by simpa using hlp)
  have hthel2 : treeHead el2 = .nt (.inl .nElist2) :=
    matchesAtom_nonterminal (by simpa using hel2)
  have hthrp : treeHead rp = .tok .rparT :=
    matchesAtom_terminal (by simpa using hrp)
  obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
  obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
  have hfr' : toks.map .tok =
      [.tok .lparT] ++ (treeFringe el2 ++ [.tok .rparT]) := by
    rw [hfr]
    simp [treeFringe, treesFringe]
  obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .lparT]
    (treeFringe el2 ++ [.tok .rparT]) hfr'
  obtain ⟨t2, _, _, ht2, _⟩ :=
    map_eq_append_split .tok r1 (treeFringe el2) [.tok .rparT] hr1
  obtain ⟨es, hes⟩ := exprStmt_eList2 (ih el2 (by simp)) .nElist2 t2
    (hchildren el2 (by simp)) ht2 hthel2
  refine ⟨bindLoc (.con none es) l, ?_⟩
  simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
    Misc.Grammar.destTokSym, hes]

/-- `nEcomp`: either a bare `nErel` or `a op b` with `op` from `nCompOps`. -/
private theorem expr_node_nEcomp (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEcomp).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEcomp, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEcomp (.node (.inl .nEcomp, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEcomp,
         CakeParser.CfgGrammar.Atom.nonterminal .nCompOps,
         CakeParser.CfgGrammar.Atom.nonterminal .nErel]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, opt, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, hop, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEcomp) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hthop : treeHead opt = .nt (.inl .nCompOps) :=
      matchesAtom_nonterminal (by simpa using hop)
    have hth2 : treeHead e2 = .nt (.inl .nErel) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok =
        treeFringe e1 ++ (treeFringe opt ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ :=
      map_eq_append_split .tok toks (treeFringe e1)
        (treeFringe opt ++ treeFringe e2) hfr'
    obtain ⟨t2, t3, _, ht2, ht3⟩ :=
      map_eq_append_split .tok r1 (treeFringe opt) (treeFringe e2) hr1
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEcomp t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨aop, haop⟩ := ops_ok0 (α := MlString) .nCompOps opt t2
      ⟨by simp, hchildren opt (by simp), ht2, hthop⟩
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nErel t3
      (hchildren e2 (by simp)) ht3 (by simp) hth2
    refine ⟨bindLoc (mkBinop aop a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, haop, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nErel]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nErel) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nErel toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nErel`: either a bare `nElistop` or `a op b` with `op` from `nRelOps`. -/
private theorem expr_node_nErel (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nErel).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nErel, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nErel (.node (.inl .nErel, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nErel,
         CakeParser.CfgGrammar.Atom.nonterminal .nRelOps,
         CakeParser.CfgGrammar.Atom.nonterminal .nElistop]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, opt, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, hop, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nErel) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hthop : treeHead opt = .nt (.inl .nRelOps) :=
      matchesAtom_nonterminal (by simpa using hop)
    have hth2 : treeHead e2 = .nt (.inl .nElistop) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok =
        treeFringe e1 ++ (treeFringe opt ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ :=
      map_eq_append_split .tok toks (treeFringe e1)
        (treeFringe opt ++ treeFringe e2) hfr'
    obtain ⟨t2, t3, _, ht2, ht3⟩ :=
      map_eq_append_split .tok r1 (treeFringe opt) (treeFringe e2) hr1
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nErel t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨aop, haop⟩ := ops_ok0 (α := MlString) .nRelOps opt t2
      ⟨by simp, hchildren opt (by simp), ht2, hthop⟩
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nElistop t3
      (hchildren e2 (by simp)) ht3 (by simp) hth2
    refine ⟨bindLoc (mkBinop aop a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, haop, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElistop]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nElistop) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nElistop toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nElistop`: either a bare `nEadd` or `a op b` with `op` from `nListOps`.
    Its one-child production reads `nEadd`. -/
private theorem expr_node_nElistop (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nElistop).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nElistop, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nElistop (.node (.inl .nElistop, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEadd,
         CakeParser.CfgGrammar.Atom.nonterminal .nListOps,
         CakeParser.CfgGrammar.Atom.nonterminal .nElistop]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, opt, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, hop, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEadd) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hthop : treeHead opt = .nt (.inl .nListOps) :=
      matchesAtom_nonterminal (by simpa using hop)
    have hth2 : treeHead e2 = .nt (.inl .nElistop) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok =
        treeFringe e1 ++ (treeFringe opt ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ :=
      map_eq_append_split .tok toks (treeFringe e1)
        (treeFringe opt ++ treeFringe e2) hfr'
    obtain ⟨t2, t3, _, ht2, ht3⟩ :=
      map_eq_append_split .tok r1 (treeFringe opt) (treeFringe e2) hr1
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEadd t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨aop, haop⟩ := ops_ok0 (α := MlString) .nListOps opt t2
      ⟨by simp, hchildren opt (by simp), ht2, hthop⟩
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nElistop t3
      (hchildren e2 (by simp)) ht3 (by simp) hth2
    refine ⟨bindLoc (mkBinop aop a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, haop, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEadd]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEadd) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEadd toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEadd`: either a bare `nEmult` or `a op b` with `op` from `nAddOps`. -/
private theorem expr_node_nEadd (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEadd).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEadd, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEadd (.node (.inl .nEadd, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEadd,
         CakeParser.CfgGrammar.Atom.nonterminal .nAddOps,
         CakeParser.CfgGrammar.Atom.nonterminal .nEmult]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, opt, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, hop, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEadd) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hthop : treeHead opt = .nt (.inl .nAddOps) :=
      matchesAtom_nonterminal (by simpa using hop)
    have hth2 : treeHead e2 = .nt (.inl .nEmult) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok =
        treeFringe e1 ++ (treeFringe opt ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ :=
      map_eq_append_split .tok toks (treeFringe e1)
        (treeFringe opt ++ treeFringe e2) hfr'
    obtain ⟨t2, t3, _, ht2, ht3⟩ :=
      map_eq_append_split .tok r1 (treeFringe opt) (treeFringe e2) hr1
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEadd t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨aop, haop⟩ := ops_ok0 (α := MlString) .nAddOps opt t2
      ⟨by simp, hchildren opt (by simp), ht2, hthop⟩
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nEmult t3
      (hchildren e2 (by simp)) ht3 (by simp) hth2
    refine ⟨bindLoc (mkBinop aop a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, haop, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEmult]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEmult) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEmult toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEmult`: either a bare `nEapp` or `a op b` with `op` from `nMultOps`. -/
private theorem expr_node_nEmult (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEmult).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEmult, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEmult (.node (.inl .nEmult, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEmult,
         CakeParser.CfgGrammar.Atom.nonterminal .nMultOps,
         CakeParser.CfgGrammar.Atom.nonterminal .nEapp]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, opt, e2, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, hop, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEmult) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hthop : treeHead opt = .nt (.inl .nMultOps) :=
      matchesAtom_nonterminal (by simpa using hop)
    have hth2 : treeHead e2 = .nt (.inl .nEapp) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok =
        treeFringe e1 ++ (treeFringe opt ++ treeFringe e2) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ :=
      map_eq_append_split .tok toks (treeFringe e1)
        (treeFringe opt ++ treeFringe e2) hfr'
    obtain ⟨t2, t3, _, ht2, ht3⟩ :=
      map_eq_append_split .tok r1 (treeFringe opt) (treeFringe e2) hr1
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEmult t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨aop, haop⟩ := ops_ok0 (α := MlString) .nMultOps opt t2
      ⟨by simp, hchildren opt (by simp), ht2, hthop⟩
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nEapp t3
      (hchildren e2 (by simp)) ht3 (by simp) hth2
    refine ⟨bindLoc (mkBinop aop a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, haop, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEapp]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEapp) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEapp toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEapp`: either a bare `nEbase` or `f a`. -/
private theorem expr_node_nEapp (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEapp).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEapp, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEapp (.node (.inl .nEapp, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEapp,
         CakeParser.CfgGrammar.Atom.nonterminal .nEbase]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨e1, e2, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨h1, h2⟩ := hm
    have hth1 : treeHead e1 = .nt (.inl .nEapp) :=
      matchesAtom_nonterminal (by simpa using h1)
    have hth2 : treeHead e2 = .nt (.inl .nEbase) :=
      matchesAtom_nonterminal (by simpa using h2)
    have hfr' : toks.map .tok = treeFringe e1 ++ treeFringe e2 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe e1) (treeFringe e2) hfr'
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih e1 (by simp)) .nEapp t1
      (hchildren e1 (by simp)) ht1 (by simp) hth1
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih e2 (by simp)) .nEbase t2
      (hchildren e2 (by simp)) ht2 (by simp) hth2
    refine ⟨bindLoc (mkAstApp a1 a2) l, ?_⟩
    simp [ptreeExprHOL, ha1, ha2]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEbase]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEbase) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEbase toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- The literal reader is `none` on a tree whose head is a different
    nonterminal. -/
private theorem ptreeEliteralHOL_none_of_nt {loc : Type} {m : Nonterminal}
    {pt : TokenTree Nonterminal loc} (h : treeHead pt = .nt (.inl m))
    (hne : m ≠ .nEliteral) : ptreeEliteralHOL pt = none := by
  cases pt with
  | leaf e => simp [ptreeEliteralHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreeEliteralHOL.eq_def]
      simp [hne]

/-- The free-variable reader is `none` on a tree whose head is a different
    nonterminal. -/
private theorem ptreeFQVHOL_none_of_nt {loc : Type} {m : Nonterminal}
    {pt : TokenTree Nonterminal loc} (h : treeHead pt = .nt (.inl m))
    (hne : m ≠ .nFQV) : ptreeFQVHOL pt = none := by
  cases pt with
  | leaf e => simp [ptreeFQVHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreeFQVHOL.eq_def]
      simp [hne]

/-- `nEbase`: the ten base-expression productions (parenthesised sequence,
    tuple, unit, free variable, constructor, literal, `let`, list literals and
    a bare operator expression). -/
private theorem expr_node_nEbase (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEbase).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEbase, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nEbase (.node (.inl .nEbase, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .lparT,
         CakeParser.CfgGrammar.Atom.nonterminal .nEseq,
         CakeParser.CfgGrammar.Atom.terminal .rparT]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lp, seqPt, rp, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlp, hseq, hrp⟩ := hm
    have hthlp : treeHead lp = .tok .lparT :=
      matchesAtom_terminal (by simpa using hlp)
    have hthseq : treeHead seqPt = .nt (.inl .nEseq) :=
      matchesAtom_nonterminal (by simpa using hseq)
    have hthrp : treeHead rp = .tok .rparT :=
      matchesAtom_terminal (by simpa using hrp)
    obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
    obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
    have hfr' : toks.map .tok =
        [.tok .lparT] ++ (treeFringe seqPt ++ [.tok .rparT]) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .lparT]
      (treeFringe seqPt ++ [.tok .rparT]) hfr'
    obtain ⟨t2, _, _, ht2, _⟩ :=
      map_eq_append_split .tok r1 (treeFringe seqPt) [.tok .rparT] hr1
    obtain ⟨eseq, heseq, hne⟩ := exprStmt_eSeq (ih seqPt (by simp)) .nEseq t2
      (hchildren seqPt (by simp)) ht2 hthseq
    obtain ⟨enc, henc⟩ := eseq_encode_ok eseq hne
    refine ⟨bindLoc enc l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heseq, henc]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEtuple]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEtuple) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEtuple toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    have h1 := ptreeEliteralHOL_none_of_nt hth (by simp)
    have h2 := ptreeFQVHOL_none_of_nt hth (by simp)
    have h3 := ptreeConstructorNameHOL_none_of_nt hth (by simp)
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, h1, h2, h3, he]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .lparT,
         CakeParser.CfgGrammar.Atom.terminal .rparT]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lp, rp, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlp, hrp⟩ := hm
    have hthlp : treeHead lp = .tok .lparT :=
      matchesAtom_terminal (by simpa using hlp)
    have hthrp : treeHead rp = .tok .rparT :=
      matchesAtom_terminal (by simpa using hrp)
    obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lparT).1.mp hthlp
    obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rparT).1.mp hthrp
    refine ⟨bindLoc (.con none []) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nFQV]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nFQV) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨s, hs⟩ := fqv_ok c1 toks ⟨hchildren c1 (by simp), hth, hfr'⟩
    have h1 := ptreeEliteralHOL_none_of_nt hth (by simp)
    refine ⟨bindLoc (.var s) l, ?_⟩
    simp [ptreeExprHOL, h1, hs]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nConstructorName]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nConstructorName) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨cname, hc⟩ :=
      constructorName_ok c1 toks ⟨hchildren c1 (by simp), hth, hfr'⟩
    have h1 := ptreeEliteralHOL_none_of_nt hth (by simp)
    have h2 := ptreeFQVHOL_none_of_nt hth (by simp)
    refine ⟨bindLoc (.con (some cname) []) l, ?_⟩
    simp [ptreeExprHOL, h1, h2, hc]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEliteral]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEliteral) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := eliteral_ok c1 toks ⟨hchildren c1 (by simp), hfr', hth⟩
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]
  · have hlen : children.length = 5 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .letT,
         CakeParser.CfgGrammar.Atom.nonterminal .nLetDecs,
         CakeParser.CfgGrammar.Atom.terminal .inT,
         CakeParser.CfgGrammar.Atom.nonterminal .nEseq,
         CakeParser.CfgGrammar.Atom.terminal .endT]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lett, ldsPt, intok, ept, endt, rfl⟩ :=
      list_eq_five hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlet, hlds, hint, hept, hend⟩ := hm
    have hthlet : treeHead lett = .tok .letT :=
      matchesAtom_terminal (by simpa using hlet)
    have hthlds : treeHead ldsPt = .nt (.inl .nLetDecs) :=
      matchesAtom_nonterminal (by simpa using hlds)
    have hthint : treeHead intok = .tok .inT :=
      matchesAtom_terminal (by simpa using hint)
    have hthept : treeHead ept = .nt (.inl .nEseq) :=
      matchesAtom_nonterminal (by simpa using hept)
    have hthend : treeHead endt = .tok .endT :=
      matchesAtom_terminal (by simpa using hend)
    obtain ⟨llet, rfl⟩ := (treeHead_tok lett .letT).1.mp hthlet
    obtain ⟨lint, rfl⟩ := (treeHead_tok intok .inT).1.mp hthint
    obtain ⟨lend, rfl⟩ := (treeHead_tok endt .endT).1.mp hthend
    have hfr' : toks.map .tok =
        [.tok .letT] ++ (treeFringe ldsPt ++
          ([.tok .inT] ++ (treeFringe ept ++ [.tok .endT]))) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .letT]
      (treeFringe ldsPt ++ ([.tok .inT] ++ (treeFringe ept ++ [.tok .endT]))) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe ldsPt)
      ([.tok .inT] ++ (treeFringe ept ++ [.tok .endT])) hr1
    obtain ⟨_, r3, _, _, hr3⟩ := map_eq_append_split .tok r2 [.tok .inT]
      (treeFringe ept ++ [.tok .endT]) hr2
    obtain ⟨t4, _, _, ht4, _⟩ :=
      map_eq_append_split .tok r3 (treeFringe ept) [.tok .endT] hr3
    obtain ⟨lds, hldsEq⟩ := exprStmt_letDecs (ih ldsPt (by simp)) .nLetDecs t2
      (hchildren ldsPt (by simp)) ht2 hthlds
    obtain ⟨eseq, heseq, hne⟩ := exprStmt_eSeq (ih ept (by simp)) .nEseq t4
      (hchildren ept (by simp)) ht4 hthept
    obtain ⟨enc, henc⟩ := eseq_encode_ok eseq hne
    refine ⟨bindLoc (lds.foldr
        (fun df acc =>
          match df with
          | .inl (p, e0) => letFromPat p e0 acc
          | .inr fds => .letrec fds acc) enc) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hldsEq, heseq, henc]
    rfl
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .lbrackT,
         CakeParser.CfgGrammar.Atom.terminal .rbrackT]        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lp, rp, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlp, hrp⟩ := hm
    have hthlp : treeHead lp = .tok .lbrackT :=
      matchesAtom_terminal (by simpa using hlp)
    have hthrp : treeHead rp = .tok .rbrackT :=
      matchesAtom_terminal (by simpa using hrp)
    obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lbrackT).1.mp hthlp
    obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rbrackT).1.mp hthrp
    refine ⟨bindLoc (.con (some (.short (ofString "[]"))) []) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym]
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .lbrackT,
         CakeParser.CfgGrammar.Atom.nonterminal .nElist1,
         CakeParser.CfgGrammar.Atom.terminal .rbrackT]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lp, el1, rp, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlp, hel1, hrp⟩ := hm
    have hthlp : treeHead lp = .tok .lbrackT :=
      matchesAtom_terminal (by simpa using hlp)
    have hthel1 : treeHead el1 = .nt (.inl .nElist1) :=
      matchesAtom_nonterminal (by simpa using hel1)
    have hthrp : treeHead rp = .tok .rbrackT :=
      matchesAtom_terminal (by simpa using hrp)
    obtain ⟨llp, rfl⟩ := (treeHead_tok lp .lbrackT).1.mp hthlp
    obtain ⟨lrp, rfl⟩ := (treeHead_tok rp .rbrackT).1.mp hthrp
    have hfr' : toks.map .tok =
        [.tok .lbrackT] ++ (treeFringe el1 ++ [.tok .rbrackT]) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .lbrackT]
      (treeFringe el1 ++ [.tok .rbrackT]) hfr'
    obtain ⟨t2, _, _, ht2, _⟩ :=
      map_eq_append_split .tok r1 (treeFringe el1) [.tok .rbrackT] hr1
    obtain ⟨elist, helist⟩ := exprStmt_eList1 (ih el1 (by simp)) .nElist1 t2
      (hchildren el1 (by simp)) ht2 hthel1
    refine ⟨bindLoc (elist.foldr
        (fun e acc => .con (some (.short (ofString "::"))) [e, acc])
        (.con (some (.short (ofString "[]"))) [])) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, helist]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .opT,
         CakeParser.CfgGrammar.Atom.nonterminal .nOpID]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨lp, rp, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hlp, hrp⟩ := hm
    have hthlp : treeHead lp = .tok .opT :=
      matchesAtom_terminal (by simpa using hlp)
    have hthrp : treeHead rp = .nt (.inl .nOpID) :=
      matchesAtom_nonterminal (by simpa using hrp)
    obtain ⟨llp, rfl⟩ := (treeHead_tok lp .opT).1.mp hthlp
    have hfr' : toks.map .tok = [.tok .opT] ++ treeFringe rp := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .opT]
      (treeFringe rp) hfr'
    obtain ⟨astv, hastv, _⟩ :=
      opID_ok rp t2 ⟨hthrp, ht2, hchildren rp (by simp)⟩
    refine ⟨bindLoc astv l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hastv]

/-- `nE`: the five top-level expression productions (`if`, `case`, `fn`,
    `raise` and a bare handle expression). -/
private theorem expr_node_nE (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nE).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nE, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL .nE (.node (.inl .nE, l) children) = some t := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm
  · have hlen : children.length = 6 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .ifT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .thenT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .elseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ift, g, thent, te, elset, ee, rfl⟩ := list_eq_six hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hif, hg, hthen, hte, helse, hee⟩ := hm
    have hthif : treeHead ift = .tok .ifT :=
      matchesAtom_terminal (by simpa using hif)
    have hthg : treeHead g = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hg)
    have hththen : treeHead thent = .tok .thenT :=
      matchesAtom_terminal (by simpa using hthen)
    have hthte : treeHead te = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hte)
    have hthelse : treeHead elset = .tok .elseT :=
      matchesAtom_terminal (by simpa using helse)
    have hthee : treeHead ee = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hee)
    obtain ⟨lif, rfl⟩ := (treeHead_tok ift .ifT).1.mp hthif
    obtain ⟨lthen, rfl⟩ := (treeHead_tok thent .thenT).1.mp hththen
    obtain ⟨lelse, rfl⟩ := (treeHead_tok elset .elseT).1.mp hthelse
    have hfr' : toks.map .tok =
        [.tok .ifT] ++ (treeFringe g ++
          ([.tok .thenT] ++ (treeFringe te ++
            ([.tok .elseT] ++ treeFringe ee)))) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .ifT]
      (treeFringe g ++ ([.tok .thenT] ++ (treeFringe te ++
        ([.tok .elseT] ++ treeFringe ee)))) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe g)
      ([.tok .thenT] ++ (treeFringe te ++ ([.tok .elseT] ++ treeFringe ee))) hr1
    obtain ⟨_, r3, _, _, hr3⟩ := map_eq_append_split .tok r2 [.tok .thenT]
      (treeFringe te ++ ([.tok .elseT] ++ treeFringe ee)) hr2
    obtain ⟨t4, r4, _, ht4, hr4⟩ :=
      map_eq_append_split .tok r3 (treeFringe te)
        ([.tok .elseT] ++ treeFringe ee) hr3
    obtain ⟨_, t6, _, _, ht6⟩ := map_eq_append_split .tok r4 [.tok .elseT]
      (treeFringe ee) hr4
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih g (by simp)) .nE t2
      (hchildren g (by simp)) ht2 (by simp) hthg
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih te (by simp)) .nE t4
      (hchildren te (by simp)) ht4 (by simp) hthte
    obtain ⟨a3, ha3⟩ := exprStmt_expr (ih ee (by simp)) .nE t6
      (hchildren ee (by simp)) ht6 (by simp) hthee
    refine ⟨bindLoc (.if_ a1 a2 a3) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, ha1, ha2, ha3]
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .caseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .ofT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨caset, ept, oft, pesPt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hcase, he, hof, hpes⟩ := hm
    have hthcase : treeHead caset = .tok .caseT :=
      matchesAtom_terminal (by simpa using hcase)
    have hthe : treeHead ept = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    have hthof : treeHead oft = .tok .ofT :=
      matchesAtom_terminal (by simpa using hof)
    have hthpes : treeHead pesPt = .nt (.inl .nPEs) :=
      matchesAtom_nonterminal (by simpa using hpes)
    obtain ⟨lcase, rfl⟩ := (treeHead_tok caset .caseT).1.mp hthcase
    obtain ⟨lof, rfl⟩ := (treeHead_tok oft .ofT).1.mp hthof
    have hfr' : toks.map .tok =
        [.tok .caseT] ++ (treeFringe ept ++
          ([.tok .ofT] ++ treeFringe pesPt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .caseT]
      (treeFringe ept ++ ([.tok .ofT] ++ treeFringe pesPt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe ept)
      ([.tok .ofT] ++ treeFringe pesPt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .ofT]
      (treeFringe pesPt) hr2
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ept (by simp)) .nE t2
      (hchildren ept (by simp)) ht2 (by simp) hthe
    obtain ⟨pes, hpesEq⟩ := exprStmt_pEs (ih pesPt (by simp)) .nPEs t4
      (hchildren pesPt (by simp)) ht4 hthpes
    refine ⟨bindLoc (.mat e pes) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heExpr, hpesEq]
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .fnT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
         CakeParser.CfgGrammar.Atom.terminal .darrowT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨fnt, pnt, arrowt, entPt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hfn, hp, harrow, he⟩ := hm
    have hthfn : treeHead fnt = .tok .fnT :=
      matchesAtom_terminal (by simpa using hfn)
    have hthp : treeHead pnt = .nt (.inl .nPattern) :=
      matchesAtom_nonterminal (by simpa using hp)
    have htharrow : treeHead arrowt = .tok .darrowT :=
      matchesAtom_terminal (by simpa using harrow)
    have hthe : treeHead entPt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    obtain ⟨lfn, rfl⟩ := (treeHead_tok fnt .fnT).1.mp hthfn
    obtain ⟨larrow, rfl⟩ := (treeHead_tok arrowt .darrowT).1.mp htharrow
    have hfr' : toks.map .tok =
        [.tok .fnT] ++ (treeFringe pnt ++
          ([.tok .darrowT] ++ treeFringe entPt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .fnT]
      (treeFringe pnt ++ ([.tok .darrowT] ++ treeFringe entPt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe pnt)
      ([.tok .darrowT] ++ treeFringe entPt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .darrowT]
      (treeFringe entPt) hr2
    obtain ⟨p, hpEq⟩ :=
      pattern_ok pnt t2 ⟨hchildren pnt (by simp), ht2, hthp⟩
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih entPt (by simp)) .nE t4
      (hchildren entPt (by simp)) ht4 (by simp) hthe
    refine ⟨bindLoc (mkFun p e) l, ?_⟩
    simp [ptreeExprHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpEq, heExpr]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .raiseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨raiset, ept, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hr, he⟩ := hm
    have hthr : treeHead raiset = .tok .raiseT :=
      matchesAtom_terminal (by simpa using hr)
    have hthe : treeHead ept = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    obtain ⟨lr, rfl⟩ := (treeHead_tok raiset .raiseT).1.mp hthr
    have hfr' : toks.map .tok = [.tok .raiseT] ++ treeFringe ept := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .raiseT]
      (treeFringe ept) hfr'
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ept (by simp)) .nE t2
      (hchildren ept (by simp)) ht2 (by simp) hthe
    refine ⟨bindLoc (.raise e) l, ?_⟩
    simp [ptreeExprHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heExpr]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nEhandle]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nEhandle) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nEhandle toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨bindLoc e l, ?_⟩
    simp [ptreeExprHOL, he]

/-- `nEseq`: the two sequence productions (a single expression, or an
    expression followed by a semicolon and a sequence). -/
private theorem expr_node_nEseq (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nEseq).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nEseq, l) children : Mlptree)) :
    ∃ el : List Exp, ptreeEseqHOL (.node (.inl .nEseq, l) children) = some el ∧ el ≠ [] := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nEseq]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ePt, semi, seqPt, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨he, hsemi, hseq⟩ := hm
    have hthe : treeHead ePt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthseq : treeHead seqPt = .nt (.inl .nEseq) :=
      matchesAtom_nonterminal (by simpa using hseq)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok =
        treeFringe ePt ++ ([.tok .semicolonT] ++ treeFringe seqPt) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe ePt)
      ([.tok .semicolonT] ++ treeFringe seqPt) hfr'
    obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .semicolonT]
      (treeFringe seqPt) hr1
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ePt (by simp)) .nE t1
      (hchildren ePt (by simp)) ht1 (by simp) hthe
    obtain ⟨seq, hseqEq, _⟩ := exprStmt_eSeq (ih seqPt (by simp)) .nEseq t3
      (hchildren seqPt (by simp)) ht3 hthseq
    refine ⟨e :: seq, ?_, ?_⟩
    · simp [ptreeEseqHOL, tokcheckHOL, Misc.Grammar.destLf,
        Misc.Grammar.destTokSym, heExpr, hseqEq]
    · simp
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nE toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨[e], ?_, ?_⟩
    · simp [ptreeEseqHOL, he]
    · simp

/-- `nElist1`: the two non-empty expression-list productions. -/
private theorem expr_node_nElist1 (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nElist1).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nElist1, l) children : Mlptree)) :
    ∃ el : List Exp,
      ptreeExprlistHOL .nElist1 (.node (.inl .nElist1, l) children) = some el := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨e, he⟩ := exprStmt_expr (ih c1 (by simp)) .nE toks
      (hchildren c1 (by simp)) hfr' (by simp) hth
    refine ⟨[e], ?_⟩
    simp [ptreeExprlistHOL, he]
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .commaT,
         CakeParser.CfgGrammar.Atom.nonterminal .nElist1]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ePt, ct, el1, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨he, hct, hel1⟩ := hm
    have hthe : treeHead ePt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    have hthct : treeHead ct = .tok .commaT :=
      matchesAtom_terminal (by simpa using hct)
    have hthel1 : treeHead el1 = .nt (.inl .nElist1) :=
      matchesAtom_nonterminal (by simpa using hel1)
    obtain ⟨lct, rfl⟩ := (treeHead_tok ct .commaT).1.mp hthct
    have hfr' : toks.map .tok =
        treeFringe ePt ++ ([.tok .commaT] ++ treeFringe el1) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe ePt)
      ([.tok .commaT] ++ treeFringe el1) hfr'
    obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .commaT]
      (treeFringe el1) hr1
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ePt (by simp)) .nE t1
      (hchildren ePt (by simp)) ht1 (by simp) hthe
    obtain ⟨back, hback⟩ := exprStmt_eList1 (ih el1 (by simp)) .nElist1 t3
      (hchildren el1 (by simp)) ht3 hthel1
    refine ⟨e :: back, ?_⟩
    simp [ptreeExprlistHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heExpr, hback]

/-- `nElist2`: the two-element expression-list production. -/
private theorem expr_node_nElist2 (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nElist2).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nElist2, l) children : Mlptree)) :
    ∃ el : List Exp,
      ptreeExprlistHOL .nElist2 (.node (.inl .nElist2, l) children) = some el := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  have hlen : children.length = 3 := by
    have h := matchesProduction_length
      [CakeParser.CfgGrammar.Atom.nonterminal .nE,
       CakeParser.CfgGrammar.Atom.terminal .commaT,
       CakeParser.CfgGrammar.Atom.nonterminal .nElist1]
      (children.map treeHead) hm
    simp only [List.length_cons, List.length_nil, List.length_map] at h
    omega
  obtain ⟨ePt, ct, el1, rfl⟩ := list_eq_three hlen
  simp only [List.map_cons, List.map_nil] at hm
  simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
    Bool.and_true] at hm
  obtain ⟨he, hct, hel1⟩ := hm
  have hthe : treeHead ePt = .nt (.inl .nE) :=
    matchesAtom_nonterminal (by simpa using he)
  have hthct : treeHead ct = .tok .commaT :=
    matchesAtom_terminal (by simpa using hct)
  have hthel1 : treeHead el1 = .nt (.inl .nElist1) :=
    matchesAtom_nonterminal (by simpa using hel1)
  obtain ⟨lct, rfl⟩ := (treeHead_tok ct .commaT).1.mp hthct
  have hfr' : toks.map .tok =
      treeFringe ePt ++ ([.tok .commaT] ++ treeFringe el1) := by
    rw [hfr]
    simp [treeFringe, treesFringe]
  obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe ePt)
    ([.tok .commaT] ++ treeFringe el1) hfr'
  obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .commaT]
    (treeFringe el1) hr1
  obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ePt (by simp)) .nE t1
    (hchildren ePt (by simp)) ht1 (by simp) hthe
  obtain ⟨back, hback⟩ := exprStmt_eList1 (ih el1 (by simp)) .nElist1 t3
    (hchildren el1 (by simp)) ht3 hthel1
  refine ⟨e :: back, ?_⟩
  simp [ptreeExprlistHOL, tokcheckHOL, Misc.Grammar.destLf,
    Misc.Grammar.destTokSym, heExpr, hback]

/-- `nPEsfx`: the pattern-match suffix (empty, `handle`, or `bar`). -/
private theorem expr_node_nPEsfx (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nPEsfx).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nPEsfx, l) children : Mlptree)) :
    ∃ hp : Bool, ∃ pes : List (Pat × Exp),
      ptreePEsfxHOL (.node (.inl .nPEsfx, l) children) = some (hp, pes) := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm
  · have hlen : children.length = 0 := by
      have h := matchesProduction_length [] (children.map treeHead) hm
      simp only [List.length_nil, List.length_map] at h
      omega
    have hempty : children = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    have hfr' : toks.map .tok = ([] : List (Symbol Token Nonterminal)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    refine ⟨false, [], ?_⟩
    simp [ptreePEsfxHOL]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .handleT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨htok, pesPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hh, hpes⟩ := hm
    have hthh : treeHead htok = .tok .handleT :=
      matchesAtom_terminal (by simpa using hh)
    have hthpes : treeHead pesPt = .nt (.inl .nPEs) :=
      matchesAtom_nonterminal (by simpa using hpes)
    obtain ⟨lh, rfl⟩ := (treeHead_tok htok .handleT).1.mp hthh
    have hfr' : toks.map .tok = [.tok .handleT] ++ treeFringe pesPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .handleT]
      (treeFringe pesPt) hfr'
    obtain ⟨pes, hpesEq⟩ := exprStmt_pEs (ih pesPt (by simp)) .nPEs t2
      (hchildren pesPt (by simp)) ht2 hthpes
    refine ⟨true, pes, ?_⟩
    simp [ptreePEsfxHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpesEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .barT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨htok, pesPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hh, hpes⟩ := hm
    have hthh : treeHead htok = .tok .barT :=
      matchesAtom_terminal (by simpa using hh)
    have hthpes : treeHead pesPt = .nt (.inl .nPEs) :=
      matchesAtom_nonterminal (by simpa using hpes)
    obtain ⟨lh, rfl⟩ := (treeHead_tok htok .barT).1.mp hthh
    have hfr' : toks.map .tok = [.tok .barT] ++ treeFringe pesPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .barT]
      (treeFringe pesPt) hfr'
    obtain ⟨pes, hpesEq⟩ := exprStmt_pEs (ih pesPt (by simp)) .nPEs t2
      (hchildren pesPt (by simp)) ht2 hthpes
    refine ⟨false, pes, ?_⟩
    simp [ptreePEsfxHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpesEq]

/-- `nLetDecs`: the declaration-sequence productions (empty, a declaration
    followed by more declarations, or a leading semicolon). -/
private theorem expr_node_nLetDecs (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nLetDecs).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nLetDecs, l) children : Mlptree)) :
    ∃ lds : List (Sum (Pat × Exp) (List (MlString × MlString × Exp))),
      ptreeLetDecsHOL (.node (.inl .nLetDecs, l) children) = some lds := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nLetDec,
         CakeParser.CfgGrammar.Atom.nonterminal .nLetDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ldPt, ldsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hld, hlds⟩ := hm
    have hthld : treeHead ldPt = .nt (.inl .nLetDec) :=
      matchesAtom_nonterminal (by simpa using hld)
    have hthlds : treeHead ldsPt = .nt (.inl .nLetDecs) :=
      matchesAtom_nonterminal (by simpa using hlds)
    have hfr' : toks.map .tok = treeFringe ldPt ++ treeFringe ldsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe ldPt) (treeFringe ldsPt) hfr'
    obtain ⟨ld, hldEq⟩ := exprStmt_letDec (ih ldPt (by simp)) .nLetDec t1
      (hchildren ldPt (by simp)) ht1 hthld
    obtain ⟨lds, hldsEq⟩ := exprStmt_letDecs (ih ldsPt (by simp)) .nLetDecs t2
      (hchildren ldsPt (by simp)) ht2 hthlds
    cases ldPt with
    | leaf e => exact (leaf_nt_head_false hthld ht1).elim
    | node rl sub =>
        obtain ⟨r, ll⟩ := rl
        simp only [treeHead, Symbol.nt.injEq] at hthld
        subst hthld
        refine ⟨ld :: lds, ?_⟩
        simp [ptreeLetDecsHOL, tokcheckHOL, Misc.Grammar.destLf, hldEq, hldsEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nLetDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨semi, ldsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hsemi, hlds⟩ := hm
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthlds : treeHead ldsPt = .nt (.inl .nLetDecs) :=
      matchesAtom_nonterminal (by simpa using hlds)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok = [.tok .semicolonT] ++ treeFringe ldsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .semicolonT]
      (treeFringe ldsPt) hfr'
    obtain ⟨lds, hldsEq⟩ := exprStmt_letDecs (ih ldsPt (by simp)) .nLetDecs t2
      (hchildren ldsPt (by simp)) ht2 hthlds
    refine ⟨lds, ?_⟩
    simp [ptreeLetDecsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hldsEq]
  · have hlen : children.length = 0 := by
      have h := matchesProduction_length [] (children.map treeHead) hm
      simp only [List.length_nil, List.length_map] at h
      omega
    have hempty : children = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    refine ⟨[], ?_⟩
    simp [ptreeLetDecsHOL]

/-- `nLetDec`: the two let-declaration productions (`fun` or `val`). -/
private theorem expr_node_nLetDec (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nLetDec).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nLetDec, l) children : Mlptree)) :
    ∃ ld : Sum (Pat × Exp) (List (MlString × MlString × Exp)),
      ptreeLetDecHOL (.node (.inl .nLetDec, l) children) = some ld := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .valT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
         CakeParser.CfgGrammar.Atom.terminal .equalsT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨valtok, pPt, eqtok, ePt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hval, hp, heq, he⟩ := hm
    have hthval : treeHead valtok = .tok .valT :=
      matchesAtom_terminal (by simpa using hval)
    have hthp : treeHead pPt = .nt (.inl .nPattern) :=
      matchesAtom_nonterminal (by simpa using hp)
    have htheq : treeHead eqtok = .tok .equalsT :=
      matchesAtom_terminal (by simpa using heq)
    have hthe : treeHead ePt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    obtain ⟨lval, rfl⟩ := (treeHead_tok valtok .valT).1.mp hthval
    obtain ⟨leq, rfl⟩ := (treeHead_tok eqtok .equalsT).1.mp htheq
    have hfr' : toks.map .tok =
        [.tok .valT] ++ (treeFringe pPt ++
          ([.tok .equalsT] ++ treeFringe ePt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .valT]
      (treeFringe pPt ++ ([.tok .equalsT] ++ treeFringe ePt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe pPt)
      ([.tok .equalsT] ++ treeFringe ePt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .equalsT]
      (treeFringe ePt) hr2
    obtain ⟨p, hpEq⟩ :=
      pattern_ok pPt t2 ⟨hchildren pPt (by simp), ht2, hthp⟩
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ePt (by simp)) .nE t4
      (hchildren ePt (by simp)) ht4 (by simp) hthe
    refine ⟨.inl (p, e), ?_⟩
    simp [ptreeLetDecHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpEq, heExpr]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .funT,
         CakeParser.CfgGrammar.Atom.nonterminal .nAndFDecls]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨funtok, fdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hfun, hfds⟩ := hm
    have hthfun : treeHead funtok = .tok .funT :=
      matchesAtom_terminal (by simpa using hfun)
    have hthfds : treeHead fdsPt = .nt (.inl .nAndFDecls) :=
      matchesAtom_nonterminal (by simpa using hfds)
    obtain ⟨lfun, rfl⟩ := (treeHead_tok funtok .funT).1.mp hthfun
    have hfr' : toks.map .tok = [.tok .funT] ++ treeFringe fdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .funT]
      (treeFringe fdsPt) hfr'
    obtain ⟨fds, hfdsEq⟩ := exprStmt_andFDecls (ih fdsPt (by simp)) .nAndFDecls t2
      (hchildren fdsPt (by simp)) ht2 hthfds
    refine ⟨.inr fds, ?_⟩
    simp [ptreeLetDecHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hfdsEq]

/-- `nAndFDecls`: the function-declaration list (`f` or `f and g`). -/
private theorem expr_node_nAndFDecls (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nAndFDecls).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nAndFDecls, l) children : Mlptree)) :
    ∃ fds : List (MlString × MlString × Exp),
      ptreeAndFDeclsHOL (.node (.inl .nAndFDecls, l) children) = some fds := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nFDecl]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nFDecl) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨fdec, hfdec⟩ := exprStmt_fDecl (ih c1 (by simp)) .nFDecl toks
      (hchildren c1 (by simp)) hfr' hth
    refine ⟨[fdec], ?_⟩
    simp [ptreeAndFDeclsHOL, hfdec]
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nAndFDecls,
         CakeParser.CfgGrammar.Atom.terminal .andT,
         CakeParser.CfgGrammar.Atom.nonterminal .nFDecl]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨fdsPt, andt, fdecPt, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hfds, hand, hfdec⟩ := hm
    have hthfds : treeHead fdsPt = .nt (.inl .nAndFDecls) :=
      matchesAtom_nonterminal (by simpa using hfds)
    have hthand : treeHead andt = .tok .andT :=
      matchesAtom_terminal (by simpa using hand)
    have hthfdec : treeHead fdecPt = .nt (.inl .nFDecl) :=
      matchesAtom_nonterminal (by simpa using hfdec)
    obtain ⟨land, rfl⟩ := (treeHead_tok andt .andT).1.mp hthand
    have hfr' : toks.map .tok =
        treeFringe fdsPt ++ ([.tok .andT] ++ treeFringe fdecPt) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe fdsPt)
      ([.tok .andT] ++ treeFringe fdecPt) hfr'
    obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .andT]
      (treeFringe fdecPt) hr1
    obtain ⟨fds, hfdsEq⟩ := exprStmt_andFDecls (ih fdsPt (by simp)) .nAndFDecls t1
      (hchildren fdsPt (by simp)) ht1 hthfds
    obtain ⟨fdec, hfdecEq⟩ := exprStmt_fDecl (ih fdecPt (by simp)) .nFDecl t3
      (hchildren fdecPt (by simp)) ht3 hthfdec
    refine ⟨fds ++ [fdec], ?_⟩
    simp [ptreeAndFDeclsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hfdsEq, hfdecEq]

/-- `nFDecl`: a single function declaration `f pats = e`. -/
private theorem expr_node_nFDecl (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nFDecl).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nFDecl, l) children : Mlptree)) :
    ∃ fd : MlString × MlString × Exp,
      ptreeFDeclHOL (.node (.inl .nFDecl, l) children) = some fd := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  have hlen : children.length = 4 := by
    have h := matchesProduction_length
      [CakeParser.CfgGrammar.Atom.nonterminal .nV,
       CakeParser.CfgGrammar.Atom.nonterminal .nPbaseList1,
       CakeParser.CfgGrammar.Atom.terminal .equalsT,
       CakeParser.CfgGrammar.Atom.nonterminal .nE]
      (children.map treeHead) hm
    simp only [List.length_cons, List.length_nil, List.length_map] at h
    omega
  obtain ⟨fnamePt, patsPt, eqt, bodyPt, rfl⟩ := list_eq_four hlen
  simp only [List.map_cons, List.map_nil] at hm
  simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
    Bool.and_true] at hm
  obtain ⟨hname, hpats, heq, hbody⟩ := hm
  have hthname : treeHead fnamePt = .nt (.inl .nV) :=
    matchesAtom_nonterminal (by simpa using hname)
  have hthpats : treeHead patsPt = .nt (.inl .nPbaseList1) :=
    matchesAtom_nonterminal (by simpa using hpats)
  have htheq : treeHead eqt = .tok .equalsT :=
    matchesAtom_terminal (by simpa using heq)
  have hthbody : treeHead bodyPt = .nt (.inl .nE) :=
    matchesAtom_nonterminal (by simpa using hbody)
  obtain ⟨leq, rfl⟩ := (treeHead_tok eqt .equalsT).1.mp htheq
  have hfr' : toks.map .tok =
      treeFringe fnamePt ++ (treeFringe patsPt ++
        ([.tok .equalsT] ++ treeFringe bodyPt)) := by
    rw [hfr]
    simp [treeFringe, treesFringe]
  obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe fnamePt)
    (treeFringe patsPt ++ ([.tok .equalsT] ++ treeFringe bodyPt)) hfr'
  obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe patsPt)
    ([.tok .equalsT] ++ treeFringe bodyPt) hr1
  obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .equalsT]
    (treeFringe bodyPt) hr2
  obtain ⟨fname, hfnameEq⟩ := v_ok fnamePt t1 ⟨hchildren fnamePt (by simp), hthname, ht1⟩
  obtain ⟨ps, hpsEq, hpsLen⟩ :=
    pbaseList1_ok patsPt t2 ⟨hchildren patsPt (by simp), ht2, hthpats⟩
  obtain ⟨p1, rest, hpsNil⟩ : ∃ p1 rest, ps = p1 :: rest := by
    cases ps with
    | nil => simp at hpsLen
    | cons p1 rest => exact ⟨p1, rest, rfl⟩
  subst hpsNil
  obtain ⟨body0, hbodyEq⟩ := exprStmt_expr (ih bodyPt (by simp)) .nE t4
    (hchildren bodyPt (by simp)) ht4 (by simp) hthbody
  refine ⟨(fname, dePat p1 (rest.foldr mkFun body0)), ?_⟩
  simp [ptreeFDeclHOL, tokcheckHOL, Misc.Grammar.destLf,
    Misc.Grammar.destTokSym, hfnameEq, hpsEq, hbodyEq, Flapjack.oHD]

/-- `nPEs`: a pattern-match arm `pat => e`. -/
private theorem expr_node_nPEs (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nPEs).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nPEs, l) children : Mlptree)) :
    ∃ pes : List (Pat × Exp),
      ptreePEsHOL (.node (.inl .nPEs, l) children) = some pes := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  have hlen : children.length = 3 := by
    have h := matchesProduction_length
      [CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
       CakeParser.CfgGrammar.Atom.terminal .darrowT,
       CakeParser.CfgGrammar.Atom.nonterminal .nPE]
      (children.map treeHead) hm
    simp only [List.length_cons, List.length_nil, List.length_map] at h
    omega
  obtain ⟨patPt, arrowt, pePt, rfl⟩ := list_eq_three hlen
  simp only [List.map_cons, List.map_nil] at hm
  simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
    Bool.and_true] at hm
  obtain ⟨hpat, harrow, hpe⟩ := hm
  have hthpat : treeHead patPt = .nt (.inl .nPattern) :=
    matchesAtom_nonterminal (by simpa using hpat)
  have htharrow : treeHead arrowt = .tok .darrowT :=
    matchesAtom_terminal (by simpa using harrow)
  have hthpe : treeHead pePt = .nt (.inl .nPE) :=
    matchesAtom_nonterminal (by simpa using hpe)
  obtain ⟨larrow, rfl⟩ := (treeHead_tok arrowt .darrowT).1.mp htharrow
  have hfr' : toks.map .tok =
      treeFringe patPt ++ ([.tok .darrowT] ++ treeFringe pePt) := by
    rw [hfr]
    simp [treeFringe, treesFringe]
  obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe patPt)
    ([.tok .darrowT] ++ treeFringe pePt) hfr'
  obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .darrowT]
    (treeFringe pePt) hr1
  obtain ⟨pat, hpatEq⟩ :=
    pattern_ok patPt t1 ⟨hchildren patPt (by simp), ht1, hthpat⟩
  obtain ⟨pe, hpeEq⟩ := exprStmt_pE (ih pePt (by simp)) .nPE t3
    (hchildren pePt (by simp)) ht3 hthpe
  obtain ⟨e, pes⟩ := pe
  refine ⟨(pat, e) :: pes, ?_⟩
  simp [ptreePEsHOL, tokcheckHOL, Misc.Grammar.destLf,
    Misc.Grammar.destTokSym, hpatEq, hpeEq]

/-- `nPE`: the five pattern-match expression productions. -/
private theorem expr_node_nPE (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nPE).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nPE, l) children : Mlptree)) :
    ∃ pe : Exp × List (Pat × Exp),
      ptreePEHOL (.node (.inl .nPE, l) children) = some pe := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .caseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .ofT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨caset, ept, oft, pesPt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hcase, he, hof, hpes⟩ := hm
    have hthcase : treeHead caset = .tok .caseT :=
      matchesAtom_terminal (by simpa using hcase)
    have hthe : treeHead ept = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    have hthof : treeHead oft = .tok .ofT :=
      matchesAtom_terminal (by simpa using hof)
    have hthpes : treeHead pesPt = .nt (.inl .nPEs) :=
      matchesAtom_nonterminal (by simpa using hpes)
    obtain ⟨lcase, rfl⟩ := (treeHead_tok caset .caseT).1.mp hthcase
    obtain ⟨lof, rfl⟩ := (treeHead_tok oft .ofT).1.mp hthof
    have hfr' : toks.map .tok =
        [.tok .caseT] ++ (treeFringe ept ++
          ([.tok .ofT] ++ treeFringe pesPt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .caseT]
      (treeFringe ept ++ ([.tok .ofT] ++ treeFringe pesPt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe ept)
      ([.tok .ofT] ++ treeFringe pesPt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .ofT]
      (treeFringe pesPt) hr2
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih ept (by simp)) .nE t2
      (hchildren ept (by simp)) ht2 (by simp) hthe
    obtain ⟨pes, hpesEq⟩ := exprStmt_pEs (ih pesPt (by simp)) .nPEs t4
      (hchildren pesPt (by simp)) ht4 hthpes
    refine ⟨(.mat e pes, []), ?_⟩
    simp [ptreePEHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heExpr, hpesEq]
  · have hlen : children.length = 6 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .ifT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .thenT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .elseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ift, g, thent, te, elset, ee, rfl⟩ := list_eq_six hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hif, hg, hthen, hte, helse, hee⟩ := hm
    have hthif : treeHead ift = .tok .ifT :=
      matchesAtom_terminal (by simpa using hif)
    have hthg : treeHead g = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hg)
    have hththen : treeHead thent = .tok .thenT :=
      matchesAtom_terminal (by simpa using hthen)
    have hthte : treeHead te = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using hte)
    have hthelse : treeHead elset = .tok .elseT :=
      matchesAtom_terminal (by simpa using helse)
    have hthee : treeHead ee = .nt (.inl .nPE) :=
      matchesAtom_nonterminal (by simpa using hee)
    obtain ⟨lif, rfl⟩ := (treeHead_tok ift .ifT).1.mp hthif
    obtain ⟨lthen, rfl⟩ := (treeHead_tok thent .thenT).1.mp hththen
    obtain ⟨lelse, rfl⟩ := (treeHead_tok elset .elseT).1.mp hthelse
    have hfr' : toks.map .tok =
        [.tok .ifT] ++ (treeFringe g ++
          ([.tok .thenT] ++ (treeFringe te ++
            ([.tok .elseT] ++ treeFringe ee)))) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .ifT]
      (treeFringe g ++ ([.tok .thenT] ++ (treeFringe te ++
        ([.tok .elseT] ++ treeFringe ee)))) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe g)
      ([.tok .thenT] ++ (treeFringe te ++ ([.tok .elseT] ++ treeFringe ee))) hr1
    obtain ⟨_, r3, _, _, hr3⟩ := map_eq_append_split .tok r2 [.tok .thenT]
      (treeFringe te ++ ([.tok .elseT] ++ treeFringe ee)) hr2
    obtain ⟨t4, r4, _, ht4, hr4⟩ :=
      map_eq_append_split .tok r3 (treeFringe te)
        ([.tok .elseT] ++ treeFringe ee) hr3
    obtain ⟨_, t6, _, _, ht6⟩ := map_eq_append_split .tok r4 [.tok .elseT]
      (treeFringe ee) hr4
    obtain ⟨a1, ha1⟩ := exprStmt_expr (ih g (by simp)) .nE t2
      (hchildren g (by simp)) ht2 (by simp) hthg
    obtain ⟨a2, ha2⟩ := exprStmt_expr (ih te (by simp)) .nE t4
      (hchildren te (by simp)) ht4 (by simp) hthte
    obtain ⟨pe, hpeEq⟩ := exprStmt_pE (ih ee (by simp)) .nPE t6
      (hchildren ee (by simp)) ht6 hthee
    obtain ⟨a3, rest⟩ := pe
    refine ⟨(.if_ a1 a2 a3, rest), ?_⟩
    simp [ptreePEHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, ha1, ha2, hpeEq]
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .fnT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
         CakeParser.CfgGrammar.Atom.terminal .darrowT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨fnt, pnt, arrowt, entPt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hfn, hp, harrow, he⟩ := hm
    have hthfn : treeHead fnt = .tok .fnT :=
      matchesAtom_terminal (by simpa using hfn)
    have hthp : treeHead pnt = .nt (.inl .nPattern) :=
      matchesAtom_nonterminal (by simpa using hp)
    have htharrow : treeHead arrowt = .tok .darrowT :=
      matchesAtom_terminal (by simpa using harrow)
    have hthe : treeHead entPt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    obtain ⟨lfn, rfl⟩ := (treeHead_tok fnt .fnT).1.mp hthfn
    obtain ⟨larrow, rfl⟩ := (treeHead_tok arrowt .darrowT).1.mp htharrow
    have hfr' : toks.map .tok =
        [.tok .fnT] ++ (treeFringe pnt ++
          ([.tok .darrowT] ++ treeFringe entPt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .fnT]
      (treeFringe pnt ++ ([.tok .darrowT] ++ treeFringe entPt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe pnt)
      ([.tok .darrowT] ++ treeFringe entPt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .darrowT]
      (treeFringe entPt) hr2
    obtain ⟨p, hpEq⟩ :=
      pattern_ok pnt t2 ⟨hchildren pnt (by simp), ht2, hthp⟩
    obtain ⟨e, heExpr⟩ := exprStmt_expr (ih entPt (by simp)) .nE t4
      (hchildren entPt (by simp)) ht4 (by simp) hthe
    refine ⟨(mkFun p e, []), ?_⟩
    simp [ptreePEHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpEq, heExpr]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .raiseT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨raiset, pePt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hr, hpe⟩ := hm
    have hthr : treeHead raiset = .tok .raiseT :=
      matchesAtom_terminal (by simpa using hr)
    have hthpe : treeHead pePt = .nt (.inl .nPE) :=
      matchesAtom_nonterminal (by simpa using hpe)
    obtain ⟨lr, rfl⟩ := (treeHead_tok raiset .raiseT).1.mp hthr
    have hfr' : toks.map .tok = [.tok .raiseT] ++ treeFringe pePt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .raiseT]
      (treeFringe pePt) hfr'
    obtain ⟨pe, hpeEq⟩ := exprStmt_pE (ih pePt (by simp)) .nPE t2
      (hchildren pePt (by simp)) ht2 hthpe
    obtain ⟨e, pes⟩ := pe
    refine ⟨(.raise e, pes), ?_⟩
    simp [ptreePEHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpeEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nElogicOR,
         CakeParser.CfgGrammar.Atom.nonterminal .nPEsfx]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨eor, sfxPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨heor, hsfx⟩ := hm
    have htheor : treeHead eor = .nt (.inl .nElogicOR) :=
      matchesAtom_nonterminal (by simpa using heor)
    have hthsfx : treeHead sfxPt = .nt (.inl .nPEsfx) :=
      matchesAtom_nonterminal (by simpa using hsfx)
    have hfr' : toks.map .tok = treeFringe eor ++ treeFringe sfxPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe eor) (treeFringe sfxPt) hfr'
    cases eor with
    | leaf e => exact (leaf_nt_head_false htheor ht1).elim
    | node rl sub =>
        obtain ⟨r, ll⟩ := rl
        simp only [treeHead, Symbol.nt.injEq] at htheor
        subst htheor
        have hmem : Nonterminal.nElogicOR ∈ [.nE, .nEhandle, .nElogicOR, .nElogicAND,
            .nEtuple, .nEmult, .nEadd, .nElistop, .nErel, .nEcomp, .nEbefore,
            .nEtyped, .nEapp, .nEbase] := by simp
        have hhead : treeHead
            (.node (.inl .nElogicOR, ll) sub : Mlptree) = .nt (.inl .nElogicOR) := by
          simp [treeHead]
        obtain ⟨e, heExpr⟩ := exprStmt_expr
          (ih (.node (.inl .nElogicOR, ll) sub) (by simp)) .nElogicOR t1
          (hchildren (.node (.inl .nElogicOR, ll) sub) (by simp)) ht1 hmem hhead
        obtain ⟨hp, pes, hsfxEq⟩ := exprStmt_pEsfx (ih sfxPt (by simp)) .nPEsfx t2
          (hchildren sfxPt (by simp)) ht2 hthsfx
        cases hp
        · refine ⟨(e, pes), ?_⟩
          simp [ptreePEHOL, tokcheckHOL, Misc.Grammar.destLf, heExpr, hsfxEq]
        · refine ⟨(.handle e pes, []), ?_⟩
          simp [ptreePEHOL, tokcheckHOL, Misc.Grammar.destLf, heExpr, hsfxEq]

/-- The head of a node whose rule is `inl M`. -/
private theorem treeHead_node_inl (M : Nonterminal) (l : Misc.Location.Locs)
    (children : List Mlptree) :
    treeHead (.node (.inl M, l) children : Mlptree) = .nt (.inl M) := by
  simp [treeHead]

/-- Two head equations determine the nonterminal. -/
private theorem head_nt_inj {pt : Mlptree} {M N : Nonterminal}
    (h1 : treeHead pt = .nt (.inl M)) (h2 : treeHead pt = .nt (.inl N)) : M = N := by
  rw [h1] at h2
  simpa using h2

/-- Dispatch the fourteen expression-family nonterminals to their chain
    lemmas. -/
private theorem expr_node_any {M : Nonterminal}
    (hM : M ∈ [.nE, .nEhandle, .nElogicOR, .nElogicAND, .nEtuple, .nEmult, .nEadd,
      .nElistop, .nErel, .nEcomp, .nEbefore, .nEtyped, .nEapp, .nEbase])
    (l : Misc.Location.Locs) (children : List Mlptree) (toks : List Token)
    (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions M).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl M, l) children : Mlptree)) :
    ∃ t : Exp, ptreeExprHOL M (.node (.inl M, l) children) = some t := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact expr_node_nE l children toks ih hchildren hm hfr
  · exact expr_node_nEhandle l children toks ih hchildren hm hfr
  · exact expr_node_nElogicOR l children toks ih hchildren hm hfr
  · exact expr_node_nElogicAND l children toks ih hchildren hm hfr
  · exact expr_node_nEtuple l children toks ih hchildren hm hfr
  · exact expr_node_nEmult l children toks ih hchildren hm hfr
  · exact expr_node_nEadd l children toks ih hchildren hm hfr
  · exact expr_node_nElistop l children toks ih hchildren hm hfr
  · exact expr_node_nErel l children toks ih hchildren hm hfr
  · exact expr_node_nEcomp l children toks ih hchildren hm hfr
  · exact expr_node_nEbefore l children toks ih hchildren hm hfr
  · exact expr_node_nEtyped l children toks ih hchildren hm hfr
  · exact expr_node_nEapp l children toks ih hchildren hm hfr
  · exact expr_node_nEbase l children toks ih hchildren hm hfr

/-- A valid node with a `cmlG` production satisfies `ExprStmt`: only the
    conjunct matching the node's nonterminal is non-vacuous, and it is
    discharged by the corresponding chain lemma. -/
private theorem exprStmt_of_node {M : Nonterminal} (l : Misc.Location.Locs)
    (children : List Mlptree)
    (ih : ∀ t, t ∈ children → ExprStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions M).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true) :
    ExprStmt (.node (.inl M, l) children) := by
  intro N toks' hval hfr'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hmem, hhead⟩
    have hNM : N = M := (head_nt_inj (treeHead_node_inl M l children) hhead).symm
    subst hNM
    exact expr_node_any hmem l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nEseq := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nEseq l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nPEs := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nPEs l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nElist2 := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nElist2 l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nElist1 := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nElist1 l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nLetDecs := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nLetDecs l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nPE := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nPE l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nLetDec := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nLetDec l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nAndFDecls := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nAndFDecls l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nFDecl := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nFDecl l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nPEsfx := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact expr_node_nPEsfx l children toks' ih hchildren hm hfr'

/-- HOL's `ptree_ind` over the mutually recursive expression readers, with the
    joint statement `ExprStmt` for the tree and its list motive. -/
private theorem expr_ok0_aux :
    ∀ pt : Mlptree, ExprStmt pt := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := ExprStmt)
    (motive_2 := fun ts => ∀ t, t ∈ ts → ExprStmt t)
    ?_ ?_ ?_ ?_ pt
  · intro p N toks hval hfr
    refine ⟨fun hc => (leaf_nt_head_false hc.2 hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim⟩
  · intro rl children ih N toks hval hfr
    obtain ⟨r, l⟩ := rl
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    have hvalNode : validPtree CakeParser.CfgGrammar.cmlGrammar
        (.node (r, l) children : Mlptree) := by
      rw [validPtree.eq_2]
      exact ⟨⟨prods, hlook, hm⟩, hchildren⟩
    cases r with
    | inl M =>
        rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions M).any
              (fun p => CakeParser.CfgGrammar.matchesProduction p rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        exact exprStmt_of_node l children ih hchildren hm N toks hvalNode hfr
    | inr n =>
        rw [CakeParser.CfgGrammar.lookup_auxiliary] at hlook
        simp at hlook
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `E_OK0`: for every nonterminal in the expression family a
    valid `cmlG` tree with that head reads back as an expression, and the nine
    auxiliary expression readers succeed on their heads. Proof length (Q27):
    about 1100 Lean lines against HOL's 60-line script (roughly 18x); the extra
    length is the explicit production and atom decomposition, one lemma per
    production of every reader. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "E_OK0"]
theorem expr_ok0 (pt : Mlptree) (toks : List Token)
    (N : Nonterminal)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt) :
    ((N ∈ [.nE, .nEhandle, .nElogicOR, .nElogicAND, .nEtuple, .nEmult, .nEadd,
          .nElistop, .nErel, .nEcomp, .nEbefore, .nEtyped, .nEapp, .nEbase] ∧
        treeHead pt = .nt (.inl N)) → ∃ t : Exp, ptreeExprHOL N pt = some t) ∧
      (treeHead pt = .nt (.inl .nEseq) →
        ∃ el : List Exp, ptreeEseqHOL pt = some el ∧ el ≠ []) ∧
      (treeHead pt = .nt (.inl .nPEs) →
        ∃ pes : List (Pat × Exp), ptreePEsHOL pt = some pes) ∧
      (treeHead pt = .nt (.inl .nElist2) →
        ∃ el : List Exp, ptreeExprlistHOL .nElist2 pt = some el) ∧
      (treeHead pt = .nt (.inl .nElist1) →
        ∃ el : List Exp, ptreeExprlistHOL .nElist1 pt = some el) ∧
      (treeHead pt = .nt (.inl .nLetDecs) →
        ∃ lds : List (Sum (Pat × Exp) (List (MlString × MlString × Exp))),
          ptreeLetDecsHOL pt = some lds) ∧
      (treeHead pt = .nt (.inl .nPE) →
        ∃ pe : Exp × List (Pat × Exp), ptreePEHOL pt = some pe) ∧
      (treeHead pt = .nt (.inl .nLetDec) →
        ∃ ld : Sum (Pat × Exp) (List (MlString × MlString × Exp)),
          ptreeLetDecHOL pt = some ld) ∧
      (treeHead pt = .nt (.inl .nAndFDecls) →
        ∃ fds : List (MlString × MlString × Exp), ptreeAndFDeclsHOL pt = some fds) ∧
      (treeHead pt = .nt (.inl .nFDecl) →
        ∃ fd : MlString × MlString × Exp, ptreeFDeclHOL pt = some fd) ∧
      (treeHead pt = .nt (.inl .nPEsfx) →
        ∃ hp : Bool, ∃ pes : List (Pat × Exp), ptreePEsfxHOL pt = some (hp, pes)) := by
  obtain ⟨hval, hfr⟩ := h
  exact expr_ok0_aux pt N toks hval hfr

/-- Exact port of HOL `E_OK`: a valid `cmlG` tree with head `nE` reads back as
    an expression. HOL derives this mechanically from the first conjunct of
    `E_OK0` at `N = nE`. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "E_OK"]
theorem expr_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt ∧
      treeHead pt = .nt (.inl .nE)) :
    ∃ t : Exp, ptreeExprHOL .nE pt = some t := by
  obtain ⟨hval, hfr, hhead⟩ := h
  exact (expr_ok0 pt toks .nE ⟨hval, hfr⟩).1 ⟨by simp, hhead⟩

/-- Exact port of HOL `AndFDecls_OK`: a valid `cmlG` tree with head
    `nAndFDecls` reads back as a function-declaration list. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "AndFDecls_OK"]
theorem andFDecls_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt ∧
      treeHead pt = .nt (.inl .nAndFDecls)) :
    ∃ fds : List (MlString × MlString × Exp), ptreeAndFDeclsHOL pt = some fds := by
  obtain ⟨hval, hfr, hhead⟩ := h
  exact (expr_ok0 pt toks .nAndFDecls ⟨hval, hfr⟩).2.2.2.2.2.2.2.2.1 hhead

/-- The joint induction statement of HOL's `Decl_OK`: the `nDecl`, `nDecls`
    and `nStructure` readers succeed on a valid tree with the matching head. -/
private def DeclStmt (pt : Mlptree) : Prop :=
  ∀ (toks : List Token),
    validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
    (treeHead pt = .nt (.inl .nDecl) → ∃ d : Dec, ptreeDeclHOL pt = some d) ∧
    (treeHead pt = .nt (.inl .nDecls) → ∃ ds : List Dec, ptreeDeclsHOL pt = some ds) ∧
    (treeHead pt = .nt (.inl .nStructure) → ∃ d : Dec, ptreeStructureHOL pt = some d)

private theorem declStmt_decl {pt : Mlptree} (h : DeclStmt pt) (toks : List Token)
    (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hhead : treeHead pt = .nt (.inl .nDecl)) :
    ∃ d : Dec, ptreeDeclHOL pt = some d :=
  (h toks hval hfr).1 hhead

private theorem declStmt_decls {pt : Mlptree} (h : DeclStmt pt) (toks : List Token)
    (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hhead : treeHead pt = .nt (.inl .nDecls)) :
    ∃ ds : List Dec, ptreeDeclsHOL pt = some ds :=
  (h toks hval hfr).2.1 hhead

private theorem declStmt_structure {pt : Mlptree} (h : DeclStmt pt) (toks : List Token)
    (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hhead : treeHead pt = .nt (.inl .nStructure)) :
    ∃ d : Dec, ptreeStructureHOL pt = some d :=
  (h toks hval hfr).2.2 hhead

/-- The datatype-declaration reader is `none` on a tree whose head is a
    different nonterminal. -/
private theorem ptreeTypeDecHOL_none_of_nt {m : Nonterminal} {pt : Mlptree}
    (h : treeHead pt = .nt (.inl m)) (hne : m ≠ .nTypeDec) :
    ptreeTypeDecHOL pt = none := by
  cases pt with
  | leaf e => simp [ptreeTypeDecHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreeTypeDecHOL.eq_def]
      simp [hne]

/-- The type-abbreviation reader is `none` on a tree whose head is a different
    nonterminal. -/
private theorem ptreeTypeAbbrevDecHOL_none_of_nt {m : Nonterminal} {pt : Mlptree}
    (h : treeHead pt = .nt (.inl m)) (hne : m ≠ .nTypeAbbrevDec) :
    ptreeTypeAbbrevDecHOL pt = none := by
  cases pt with
  | leaf e => simp [ptreeTypeAbbrevDecHOL]
  | node rl children =>
      obtain ⟨r, l⟩ := rl
      simp only [treeHead, Symbol.nt.injEq] at h
      subst h
      rw [ptreeTypeAbbrevDecHOL.eq_def]
      simp [hne]

/-- `nDecl`: the seven declaration productions (`val`, `fun`, `datatype`,
    `exception`, `type`, `local` and `structure`). -/
private theorem decl_node_nDecl (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → DeclStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nDecl).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nDecl, l) children : Mlptree)) :
    ∃ d : Dec, ptreeDeclHOL (.node (.inl .nDecl, l) children) = some d := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm
  · have hlen : children.length = 4 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .valT,
         CakeParser.CfgGrammar.Atom.nonterminal .nPattern,
         CakeParser.CfgGrammar.Atom.terminal .equalsT,
         CakeParser.CfgGrammar.Atom.nonterminal .nE]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨valtok, pPt, eqtok, ePt, rfl⟩ := list_eq_four hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hval, hp, heq, he⟩ := hm
    have hthval : treeHead valtok = .tok .valT :=
      matchesAtom_terminal (by simpa using hval)
    have hthp : treeHead pPt = .nt (.inl .nPattern) :=
      matchesAtom_nonterminal (by simpa using hp)
    have htheq : treeHead eqtok = .tok .equalsT :=
      matchesAtom_terminal (by simpa using heq)
    have hthe : treeHead ePt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    obtain ⟨lval, rfl⟩ := (treeHead_tok valtok .valT).1.mp hthval
    obtain ⟨leq, rfl⟩ := (treeHead_tok eqtok .equalsT).1.mp htheq
    have hfr' : toks.map .tok =
        [.tok .valT] ++ (treeFringe pPt ++
          ([.tok .equalsT] ++ treeFringe ePt)) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .valT]
      (treeFringe pPt ++ ([.tok .equalsT] ++ treeFringe ePt)) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe pPt)
      ([.tok .equalsT] ++ treeFringe ePt) hr1
    obtain ⟨_, t4, _, _, ht4⟩ := map_eq_append_split .tok r2 [.tok .equalsT]
      (treeFringe ePt) hr2
    obtain ⟨p, hpEq⟩ :=
      pattern_ok pPt t2 ⟨hchildren pPt (by simp), ht2, hthp⟩
    obtain ⟨e, heExpr⟩ := expr_ok ePt t4 ⟨hchildren ePt (by simp), ht4, hthe⟩
    refine ⟨.dlet l p e, ?_⟩
    simp [ptreeDeclHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hpEq, heExpr]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .funT,
         CakeParser.CfgGrammar.Atom.nonterminal .nAndFDecls]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨funtok, fdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hfun, hfds⟩ := hm
    have hthfun : treeHead funtok = .tok .funT :=
      matchesAtom_terminal (by simpa using hfun)
    have hthfds : treeHead fdsPt = .nt (.inl .nAndFDecls) :=
      matchesAtom_nonterminal (by simpa using hfds)
    obtain ⟨lfun, rfl⟩ := (treeHead_tok funtok .funT).1.mp hthfun
    have hfr' : toks.map .tok = [.tok .funT] ++ treeFringe fdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .funT]
      (treeFringe fdsPt) hfr'
    obtain ⟨fds, hfdsEq⟩ :=
      andFDecls_ok fdsPt t2 ⟨hchildren fdsPt (by simp), ht2, hthfds⟩
    refine ⟨.dletrec l fds, ?_⟩
    simp [ptreeDeclHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hfdsEq]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nTypeDec]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nTypeDec) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨td, htdEq⟩ :=
      typeDec_ok c1 toks ⟨hchildren c1 (by simp), hth, hfr'⟩
    refine ⟨.dtype l td, ?_⟩
    simp [ptreeDeclHOL, htdEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .exceptionT,
         CakeParser.CfgGrammar.Atom.nonterminal .nDconstructor]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨extok, dcPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hex, hdc⟩ := hm
    have hthex : treeHead extok = .tok .exceptionT :=
      matchesAtom_terminal (by simpa using hex)
    have hthdc : treeHead dcPt = .nt (.inl .nDconstructor) :=
      matchesAtom_nonterminal (by simpa using hdc)
    obtain ⟨lex, rfl⟩ := (treeHead_tok extok .exceptionT).1.mp hthex
    have hfr' : toks.map .tok = [.tok .exceptionT] ++ treeFringe dcPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .exceptionT]
      (treeFringe dcPt) hfr'
    obtain ⟨⟨enm, etys⟩, hdcEq⟩ :=
      dconstructor_ok dcPt t2 ⟨hchildren dcPt (by simp), hthdc, ht2⟩
    refine ⟨.dexn l enm etys, ?_⟩
    simp [ptreeDeclHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hdcEq]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nTypeAbbrevDec]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nTypeAbbrevDec) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    have h1 := ptreeTypeDecHOL_none_of_nt hth (by simp)
    obtain ⟨td, htdEq⟩ :=
      typeAbbrevDec_ok c1 toks ⟨hchildren c1 (by simp), hth, hfr'⟩
    refine ⟨td, ?_⟩
    simp [ptreeDeclHOL, h1, htdEq]
  · have hlen : children.length = 5 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .localT,
         CakeParser.CfgGrammar.Atom.nonterminal .nDecls,
         CakeParser.CfgGrammar.Atom.terminal .inT,
         CakeParser.CfgGrammar.Atom.nonterminal .nDecls,
         CakeParser.CfgGrammar.Atom.terminal .endT]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨localtok, ds1, intok, ds2, endtok, rfl⟩ := list_eq_five hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hloc, hds1, hint, hds2, hend⟩ := hm
    have hthloc : treeHead localtok = .tok .localT :=
      matchesAtom_terminal (by simpa using hloc)
    have hthds1 : treeHead ds1 = .nt (.inl .nDecls) :=
      matchesAtom_nonterminal (by simpa using hds1)
    have hthint : treeHead intok = .tok .inT :=
      matchesAtom_terminal (by simpa using hint)
    have hthds2 : treeHead ds2 = .nt (.inl .nDecls) :=
      matchesAtom_nonterminal (by simpa using hds2)
    have hthend : treeHead endtok = .tok .endT :=
      matchesAtom_terminal (by simpa using hend)
    obtain ⟨lloc, rfl⟩ := (treeHead_tok localtok .localT).1.mp hthloc
    obtain ⟨lint, rfl⟩ := (treeHead_tok intok .inT).1.mp hthint
    obtain ⟨lend, rfl⟩ := (treeHead_tok endtok .endT).1.mp hthend
    have hfr' : toks.map .tok =
        [.tok .localT] ++ (treeFringe ds1 ++
          ([.tok .inT] ++ (treeFringe ds2 ++ [.tok .endT]))) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .localT]
      (treeFringe ds1 ++ ([.tok .inT] ++ (treeFringe ds2 ++ [.tok .endT]))) hfr'
    obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe ds1)
      ([.tok .inT] ++ (treeFringe ds2 ++ [.tok .endT])) hr1
    obtain ⟨_, r3, _, _, hr3⟩ := map_eq_append_split .tok r2 [.tok .inT]
      (treeFringe ds2 ++ [.tok .endT]) hr2
    obtain ⟨t4, _, _, ht4, _⟩ :=
      map_eq_append_split .tok r3 (treeFringe ds2) [.tok .endT] hr3
    obtain ⟨dsA, hdsAEq⟩ := declStmt_decls (ih ds1 (by simp)) t2
      (hchildren ds1 (by simp)) ht2 hthds1
    obtain ⟨dsB, hdsBEq⟩ := declStmt_decls (ih ds2 (by simp)) t4
      (hchildren ds2 (by simp)) ht4 hthds2
    refine ⟨.dlocal dsA dsB, ?_⟩
    simp [ptreeDeclHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hdsAEq, hdsBEq]
  · have hlen : children.length = 1 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nStructure]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨c1, rfl⟩ := list_eq_one hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_true] at hm
    have hth : treeHead c1 = .nt (.inl .nStructure) :=
      matchesAtom_nonterminal (by simpa using hm)
    have hfr' : toks.map .tok = treeFringe c1 := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    have h1 := ptreeTypeDecHOL_none_of_nt hth (by simp)
    have h2 := ptreeTypeAbbrevDecHOL_none_of_nt hth (by simp)
    obtain ⟨d, hdEq⟩ :=
      declStmt_structure (ih c1 (by simp)) toks
        (hchildren c1 (by simp)) hfr' hth
    refine ⟨d, ?_⟩
    simp [ptreeDeclHOL, h1, h2, hdEq]

/-- `nDecls`: the declaration-list productions (empty, a declaration followed
    by more declarations, or a leading semicolon). -/
private theorem decl_node_nDecls (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → DeclStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nDecls).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nDecls, l) children : Mlptree)) :
    ∃ ds : List Dec, ptreeDeclsHOL (.node (.inl .nDecls, l) children) = some ds := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nDecl,
         CakeParser.CfgGrammar.Atom.nonterminal .nDecls]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨dPt, dsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hd, hds⟩ := hm
    have hthd : treeHead dPt = .nt (.inl .nDecl) :=
      matchesAtom_nonterminal (by simpa using hd)
    have hthds : treeHead dsPt = .nt (.inl .nDecls) :=
      matchesAtom_nonterminal (by simpa using hds)
    have hfr' : toks.map .tok = treeFringe dPt ++ treeFringe dsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe dPt) (treeFringe dsPt) hfr'
    have htok : tokcheckHOL dPt .semicolonT = false := by
      cases dPt with
      | leaf e =>
          obtain ⟨s, lc⟩ := e
          cases s with
          | tok t =>
              simp [treeHead] at hthd
          | nt r =>
              simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym]
      | node rl sub => simp [tokcheckHOL, Misc.Grammar.destLf]
    obtain ⟨d, hdEq⟩ := declStmt_decl (ih dPt (by simp)) t1
      (hchildren dPt (by simp)) ht1 hthd
    obtain ⟨ds, hdsEq⟩ := declStmt_decls (ih dsPt (by simp)) t2
      (hchildren dsPt (by simp)) ht2 hthds
    refine ⟨d :: ds, ?_⟩
    simp [ptreeDeclsHOL, htok, hdEq, hdsEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nDecls]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨semi, dsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hsemi, hds⟩ := hm
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthds : treeHead dsPt = .nt (.inl .nDecls) :=
      matchesAtom_nonterminal (by simpa using hds)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok = [.tok .semicolonT] ++ treeFringe dsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .semicolonT]
      (treeFringe dsPt) hfr'
    obtain ⟨ds, hdsEq⟩ := declStmt_decls (ih dsPt (by simp)) t2
      (hchildren dsPt (by simp)) ht2 hthds
    refine ⟨ds, ?_⟩
    simp [ptreeDeclsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, hdsEq]
  · have hlen : children.length = 0 := by
      have h := matchesProduction_length [] (children.map treeHead) hm
      simp only [List.length_nil, List.length_map] at h
      omega
    have hempty : children = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    refine ⟨[], ?_⟩
    simp [ptreeDeclsHOL]

/-- `nStructure`: the single structure production. -/
private theorem decl_node_nStructure (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → DeclStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nStructure).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nStructure, l) children : Mlptree)) :
    ∃ d : Dec, ptreeStructureHOL (.node (.inl .nStructure, l) children) = some d := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  have hlen : children.length = 7 := by
    have h := matchesProduction_length
      [CakeParser.CfgGrammar.Atom.terminal .structureT,
       CakeParser.CfgGrammar.Atom.nonterminal .nStructName,
       CakeParser.CfgGrammar.Atom.nonterminal .nOptionalSignatureAscription,
       CakeParser.CfgGrammar.Atom.terminal .equalsT,
       CakeParser.CfgGrammar.Atom.terminal .structT,
       CakeParser.CfgGrammar.Atom.nonterminal .nDecls,
       CakeParser.CfgGrammar.Atom.terminal .endT]
      (children.map treeHead) hm
    simp only [List.length_cons, List.length_nil, List.length_map] at h
    omega
  obtain ⟨structuretok, snamePt, ascOpt, eqtok, structtok, dsPt, endtok, rfl⟩ :=
    list_eq_seven hlen
  simp only [List.map_cons, List.map_nil] at hm
  simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
    Bool.and_true] at hm
  obtain ⟨hstr, hsname, hasc, heq, hstruct, hds, hend⟩ := hm
  have hthstr : treeHead structuretok = .tok .structureT :=
    matchesAtom_terminal (by simpa using hstr)
  have hthsname : treeHead snamePt = .nt (.inl .nStructName) :=
    matchesAtom_nonterminal (by simpa using hsname)
  have hthasc : treeHead ascOpt = .nt (.inl .nOptionalSignatureAscription) :=
    matchesAtom_nonterminal (by simpa using hasc)
  have htheq : treeHead eqtok = .tok .equalsT :=
    matchesAtom_terminal (by simpa using heq)
  have hthstruct : treeHead structtok = .tok .structT :=
    matchesAtom_terminal (by simpa using hstruct)
  have hthds : treeHead dsPt = .nt (.inl .nDecls) :=
    matchesAtom_nonterminal (by simpa using hds)
  have hthend : treeHead endtok = .tok .endT :=
    matchesAtom_terminal (by simpa using hend)
  obtain ⟨lstr, rfl⟩ := (treeHead_tok structuretok .structureT).1.mp hthstr
  obtain ⟨leq, rfl⟩ := (treeHead_tok eqtok .equalsT).1.mp htheq
  obtain ⟨lstruct, rfl⟩ := (treeHead_tok structtok .structT).1.mp hthstruct
  obtain ⟨lend, rfl⟩ := (treeHead_tok endtok .endT).1.mp hthend
  have hfr' : toks.map .tok =
      [.tok .structureT] ++ (treeFringe snamePt ++
        (treeFringe ascOpt ++
          ([.tok .equalsT] ++ ([.tok .structT] ++
            (treeFringe dsPt ++ [.tok .endT]))))) := by
    rw [hfr]
    simp [treeFringe, treesFringe]
  obtain ⟨_, r1, _, _, hr1⟩ := map_eq_append_split .tok toks [.tok .structureT]
    (treeFringe snamePt ++ (treeFringe ascOpt ++
      ([.tok .equalsT] ++ ([.tok .structT] ++
        (treeFringe dsPt ++ [.tok .endT]))))) hfr'
  obtain ⟨t2, r2, _, ht2, hr2⟩ := map_eq_append_split .tok r1 (treeFringe snamePt)
    (treeFringe ascOpt ++ ([.tok .equalsT] ++ ([.tok .structT] ++
      (treeFringe dsPt ++ [.tok .endT])))) hr1
  obtain ⟨t3, r3, _, ht3, hr3⟩ := map_eq_append_split .tok r2 (treeFringe ascOpt)
    ([.tok .equalsT] ++ ([.tok .structT] ++ (treeFringe dsPt ++ [.tok .endT]))) hr2
  obtain ⟨_, r4, _, _, hr4⟩ := map_eq_append_split .tok r3 [.tok .equalsT]
    ([.tok .structT] ++ (treeFringe dsPt ++ [.tok .endT])) hr3
  obtain ⟨_, r5, _, _, hr5⟩ := map_eq_append_split .tok r4 [.tok .structT]
    (treeFringe dsPt ++ [.tok .endT]) hr4
  obtain ⟨t6, _, _, ht6, _⟩ :=
    map_eq_append_split .tok r5 (treeFringe dsPt) [.tok .endT] hr5
  obtain ⟨sname, hsnameEq⟩ :=
    structName_ok snamePt t2 ⟨hchildren snamePt (by simp), hthsname, ht2⟩
  obtain ⟨ds, hdsEq⟩ := declStmt_decls (ih dsPt (by simp)) t6
    (hchildren dsPt (by simp)) ht6 hthds
  cases ascOpt with
  | leaf e => exact (leaf_nt_head_false hthasc ht3).elim
  | node rlA inner =>
      obtain ⟨rA, lA⟩ := rlA
      simp only [treeHead, Symbol.nt.injEq] at hthasc
      subst hthasc
      have hvalA : validPtree CakeParser.CfgGrammar.cmlGrammar
          (.node (.inl .nOptionalSignatureAscription, lA) inner : Mlptree) :=
        hchildren (.node (.inl .nOptionalSignatureAscription, lA) inner) (by simp)
      rw [validPtree.eq_2] at hvalA
      obtain ⟨⟨prodsA, hlookA, hmA⟩, hchildrenA⟩ := hvalA
      rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlookA
      have hprodsA : prodsA = fun rhs =>
          (CakeParser.CfgGrammar.productions .nOptionalSignatureAscription).any
            (fun p => CakeParser.CfgGrammar.matchesProduction p rhs) = true :=
        (Option.some.inj hlookA).symm
      rw [hprodsA] at hmA
      simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
        Bool.or_eq_true, Bool.false_eq_true, or_false] at hmA
      rcases hmA with hmA | hmA
      · have hlenA : inner.length = 2 := by
          have h := matchesProduction_length
            [CakeParser.CfgGrammar.Atom.terminal .sealT,
             CakeParser.CfgGrammar.Atom.nonterminal .nSignatureValue]
            (inner.map treeHead) hmA
          simp only [List.length_cons, List.length_nil, List.length_map] at h
          omega
        obtain ⟨sealtok, sigPt, rfl⟩ := list_eq_two hlenA
        simp only [List.map_cons, List.map_nil] at hmA
        simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
          Bool.and_true] at hmA
        obtain ⟨hseal, hsig⟩ := hmA
        have hthseal : treeHead sealtok = .tok .sealT :=
          matchesAtom_terminal (by simpa using hseal)
        have hthsig : treeHead sigPt = .nt (.inl .nSignatureValue) :=
          matchesAtom_nonterminal (by simpa using hsig)
        obtain ⟨lseal, rfl⟩ := (treeHead_tok sealtok .sealT).1.mp hthseal
        have ht3' : t3.map .tok = [.tok .sealT] ++ treeFringe sigPt := by
          rw [ht3]
          simp [treeFringe, treesFringe]
        obtain ⟨_, tsig, _, _, htsig⟩ :=
          map_eq_append_split .tok t3 [.tok .sealT] (treeFringe sigPt) ht3'
        obtain ⟨sv, hsvEq⟩ :=
          signatureValue_ok sigPt tsig
            ⟨hchildrenA sigPt (by simp), hthsig, htsig⟩
        refine ⟨.dmod sname ds, ?_⟩
        simp [ptreeStructureHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, hsnameEq, hsvEq, hdsEq]
      · have hlenA : inner.length = 0 := by
          have h := matchesProduction_length [] (inner.map treeHead) hmA
          simp only [List.length_nil, List.length_map] at h
          omega
        have hempty : inner = [] := List.eq_nil_of_length_eq_zero hlenA
        subst hempty
        refine ⟨.dmod sname ds, ?_⟩
        simp [ptreeStructureHOL, tokchecklHOL, tokcheckHOL, Misc.Grammar.destLf,
          Misc.Grammar.destTokSym, hsnameEq, hdsEq]

/-- A valid node with a `cmlG` production satisfies `DeclStmt`: only the
    conjunct matching the node's nonterminal is non-vacuous. -/
private theorem declStmt_of_node {M : Nonterminal} (l : Misc.Location.Locs)
    (children : List Mlptree)
    (ih : ∀ t, t ∈ children → DeclStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions M).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true) :
    DeclStmt (.node (.inl M, l) children) := by
  intro toks' hval hfr'
  refine ⟨?_, ?_, ?_⟩
  · intro hhead
    have hM : M = .nDecl := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact decl_node_nDecl l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nDecls := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact decl_node_nDecls l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nStructure := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact decl_node_nStructure l children toks' ih hchildren hm hfr'

/-- HOL's `ptree_ind` over the declaration readers, with the joint statement
    `DeclStmt` for the tree and its list motive. -/
private theorem decl_ok0_aux :
    ∀ pt : Mlptree, DeclStmt pt := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := DeclStmt)
    (motive_2 := fun ts => ∀ t, t ∈ ts → DeclStmt t)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr
    refine ⟨fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim⟩
  · intro rl children ih toks hval hfr
    obtain ⟨r, l⟩ := rl
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    have hvalNode : validPtree CakeParser.CfgGrammar.cmlGrammar
        (.node (r, l) children : Mlptree) := by
      rw [validPtree.eq_2]
      exact ⟨⟨prods, hlook, hm⟩, hchildren⟩
    cases r with
    | inl M =>
        rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions M).any
              (fun p => CakeParser.CfgGrammar.matchesProduction p rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        exact declStmt_of_node l children ih hchildren hm toks hvalNode hfr
    | inr n =>
        rw [CakeParser.CfgGrammar.lookup_auxiliary] at hlook
        simp at hlook
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `Decl_OK`: on a valid `cmlG` tree, the `nDecl`,
    `nDecls` and `nStructure` readers succeed on their heads. Proof length
    (Q27): about 800 Lean lines against HOL's 45-line script (roughly 18x);
    the extra length is the explicit production and atom decomposition, one
    lemma per production of the three readers, plus the inline handling of the
    optional signature ascription child. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "Decl_OK"]
theorem decl_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt) :
    (treeHead pt = .nt (.inl .nDecl) → ∃ d : Dec, ptreeDeclHOL pt = some d) ∧
      (treeHead pt = .nt (.inl .nDecls) →
        ∃ ds : List Dec, ptreeDeclsHOL pt = some ds) ∧
      (treeHead pt = .nt (.inl .nStructure) →
        ∃ d : Dec, ptreeStructureHOL pt = some d) := by
  obtain ⟨hval, hfr⟩ := h
  exact decl_ok0_aux pt toks hval hfr

/-- The joint induction statement of HOL's `TopLevelDecs_OK`: the
    `nTopLevelDecs` and `nNonETopLevelDecs` readers both succeed. -/
private def TopStmt (pt : Mlptree) : Prop :=
  ∀ (toks : List Token),
    validPtree CakeParser.CfgGrammar.cmlGrammar pt → toks.map .tok = treeFringe pt →
    (treeHead pt = .nt (.inl .nTopLevelDecs) →
      ∃ ts : List Dec, ptreeTopLevelDecsHOL pt = some ts) ∧
    (treeHead pt = .nt (.inl .nNonETopLevelDecs) →
      ∃ ts : List Dec, ptreeNonETopLevelDecsHOL pt = some ts)

private theorem topStmt_topLevelDecs {pt : Mlptree} (h : TopStmt pt) (toks : List Token)
    (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hhead : treeHead pt = .nt (.inl .nTopLevelDecs)) :
    ∃ ts : List Dec, ptreeTopLevelDecsHOL pt = some ts :=
  (h toks hval hfr).1 hhead

private theorem topStmt_nonETopLevelDecs {pt : Mlptree} (h : TopStmt pt) (toks : List Token)
    (hval : validPtree CakeParser.CfgGrammar.cmlGrammar pt)
    (hfr : toks.map .tok = treeFringe pt)
    (hhead : treeHead pt = .nt (.inl .nNonETopLevelDecs)) :
    ∃ ts : List Dec, ptreeNonETopLevelDecsHOL pt = some ts :=
  (h toks hval hfr).2 hhead

/-- `nTopLevelDecs`: the four top-level declaration-sequence productions. -/
private theorem top_node_nTopLevelDecs (l : Misc.Location.Locs) (children : List Mlptree)
    (toks : List Token) (ih : ∀ t, t ∈ children → TopStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nTopLevelDecs).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok = treeFringe (.node (.inl .nTopLevelDecs, l) children : Mlptree)) :
    ∃ ts : List Dec,
      ptreeTopLevelDecsHOL (.node (.inl .nTopLevelDecs, l) children) = some ts := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm | hm
  · have hlen : children.length = 3 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nE,
         CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nTopLevelDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨ePt, semi, tdsPt, rfl⟩ := list_eq_three hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨he, hsemi, htds⟩ := hm
    have hthe : treeHead ePt = .nt (.inl .nE) :=
      matchesAtom_nonterminal (by simpa using he)
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthtds : treeHead tdsPt = .nt (.inl .nTopLevelDecs) :=
      matchesAtom_nonterminal (by simpa using htds)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok =
        treeFringe ePt ++ ([.tok .semicolonT] ++ treeFringe tdsPt) := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, r1, _, ht1, hr1⟩ := map_eq_append_split .tok toks (treeFringe ePt)
      ([.tok .semicolonT] ++ treeFringe tdsPt) hfr'
    obtain ⟨_, t3, _, _, ht3⟩ := map_eq_append_split .tok r1 [.tok .semicolonT]
      (treeFringe tdsPt) hr1
    obtain ⟨e, heExpr⟩ := expr_ok ePt t1 ⟨hchildren ePt (by simp), ht1, hthe⟩
    obtain ⟨tds, htdsEq⟩ := topStmt_topLevelDecs (ih tdsPt (by simp)) t3
      (hchildren tdsPt (by simp)) ht3 hthtds
    refine ⟨.dlet l (.pvar (ofString "it")) e :: tds, ?_⟩
    simp [ptreeTopLevelDecsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, heExpr, htdsEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nDecl,
         CakeParser.CfgGrammar.Atom.nonterminal .nNonETopLevelDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨dPt, tdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hd, htds⟩ := hm
    have hthd : treeHead dPt = .nt (.inl .nDecl) :=
      matchesAtom_nonterminal (by simpa using hd)
    have hthtds : treeHead tdsPt = .nt (.inl .nNonETopLevelDecs) :=
      matchesAtom_nonterminal (by simpa using htds)
    have hfr' : toks.map .tok = treeFringe dPt ++ treeFringe tdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe dPt) (treeFringe tdsPt) hfr'
    have htok : tokcheckHOL dPt .semicolonT = false := by
      cases dPt with
      | leaf e =>
          obtain ⟨s, lc⟩ := e
          cases s with
          | tok t =>
              simp [treeHead] at hthd
          | nt r =>
              simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym]
      | node rl sub => simp [tokcheckHOL, Misc.Grammar.destLf]
    obtain ⟨td, htdEq⟩ := (decl_ok dPt t1 ⟨hchildren dPt (by simp), ht1⟩).1 hthd
    obtain ⟨tds, htdsEq⟩ := topStmt_nonETopLevelDecs (ih tdsPt (by simp)) t2
      (hchildren tdsPt (by simp)) ht2 hthtds
    refine ⟨td :: tds, ?_⟩
    simp [ptreeTopLevelDecsHOL, htok, htdEq, htdsEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nTopLevelDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨semi, tdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hsemi, htds⟩ := hm
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthtds : treeHead tdsPt = .nt (.inl .nTopLevelDecs) :=
      matchesAtom_nonterminal (by simpa using htds)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok = [.tok .semicolonT] ++ treeFringe tdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .semicolonT]
      (treeFringe tdsPt) hfr'
    obtain ⟨tds, htdsEq⟩ := topStmt_topLevelDecs (ih tdsPt (by simp)) t2
      (hchildren tdsPt (by simp)) ht2 hthtds
    refine ⟨tds, ?_⟩
    simp [ptreeTopLevelDecsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, htdsEq]
  · have hlen : children.length = 0 := by
      have h := matchesProduction_length [] (children.map treeHead) hm
      simp only [List.length_nil, List.length_map] at h
      omega
    have hempty : children = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    refine ⟨[], ?_⟩
    simp [ptreeTopLevelDecsHOL]

/-- `nNonETopLevelDecs`: the three non-empty top-level declaration-sequence
    productions. -/
private theorem top_node_nNonETopLevelDecs (l : Misc.Location.Locs)
    (children : List Mlptree) (toks : List Token)
    (ih : ∀ t, t ∈ children → TopStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions .nNonETopLevelDecs).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true)
    (hfr : toks.map .tok =
      treeFringe (.node (.inl .nNonETopLevelDecs, l) children : Mlptree)) :
    ∃ ts : List Dec,
      ptreeNonETopLevelDecsHOL (.node (.inl .nNonETopLevelDecs, l) children) = some ts := by
  simp only [CakeParser.CfgGrammar.productions, List.any_cons, List.any_nil,
    Bool.or_eq_true, Bool.false_eq_true, or_false] at hm
  rcases hm with hm | hm | hm
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.nonterminal .nDecl,
         CakeParser.CfgGrammar.Atom.nonterminal .nNonETopLevelDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨dPt, tdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hd, htds⟩ := hm
    have hthd : treeHead dPt = .nt (.inl .nDecl) :=
      matchesAtom_nonterminal (by simpa using hd)
    have hthtds : treeHead tdsPt = .nt (.inl .nNonETopLevelDecs) :=
      matchesAtom_nonterminal (by simpa using htds)
    have hfr' : toks.map .tok = treeFringe dPt ++ treeFringe tdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨t1, t2, _, ht1, ht2⟩ :=
      map_eq_append_split .tok toks (treeFringe dPt) (treeFringe tdsPt) hfr'
    have htok : tokcheckHOL dPt .semicolonT = false := by
      cases dPt with
      | leaf e =>
          obtain ⟨s, lc⟩ := e
          cases s with
          | tok t =>
              simp [treeHead] at hthd
          | nt r =>
              simp [tokcheckHOL, Misc.Grammar.destLf, Misc.Grammar.destTokSym]
      | node rl sub => simp [tokcheckHOL, Misc.Grammar.destLf]
    obtain ⟨td, htdEq⟩ := (decl_ok dPt t1 ⟨hchildren dPt (by simp), ht1⟩).1 hthd
    obtain ⟨tds, htdsEq⟩ := topStmt_nonETopLevelDecs (ih tdsPt (by simp)) t2
      (hchildren tdsPt (by simp)) ht2 hthtds
    refine ⟨td :: tds, ?_⟩
    simp [ptreeNonETopLevelDecsHOL, htok, htdEq, htdsEq]
  · have hlen : children.length = 2 := by
      have h := matchesProduction_length
        [CakeParser.CfgGrammar.Atom.terminal .semicolonT,
         CakeParser.CfgGrammar.Atom.nonterminal .nTopLevelDecs]
        (children.map treeHead) hm
      simp only [List.length_cons, List.length_nil, List.length_map] at h
      omega
    obtain ⟨semi, tdsPt, rfl⟩ := list_eq_two hlen
    simp only [List.map_cons, List.map_nil] at hm
    simp only [CakeParser.CfgGrammar.matchesProduction, Bool.and_eq_true,
      Bool.and_true] at hm
    obtain ⟨hsemi, htds⟩ := hm
    have hthsemi : treeHead semi = .tok .semicolonT :=
      matchesAtom_terminal (by simpa using hsemi)
    have hthtds : treeHead tdsPt = .nt (.inl .nTopLevelDecs) :=
      matchesAtom_nonterminal (by simpa using htds)
    obtain ⟨lsemi, rfl⟩ := (treeHead_tok semi .semicolonT).1.mp hthsemi
    have hfr' : toks.map .tok = [.tok .semicolonT] ++ treeFringe tdsPt := by
      rw [hfr]
      simp [treeFringe, treesFringe]
    obtain ⟨_, t2, _, _, ht2⟩ := map_eq_append_split .tok toks [.tok .semicolonT]
      (treeFringe tdsPt) hfr'
    obtain ⟨tds, htdsEq⟩ := topStmt_topLevelDecs (ih tdsPt (by simp)) t2
      (hchildren tdsPt (by simp)) ht2 hthtds
    refine ⟨tds, ?_⟩
    simp [ptreeNonETopLevelDecsHOL, tokcheckHOL, Misc.Grammar.destLf,
      Misc.Grammar.destTokSym, htdsEq]
  · have hlen : children.length = 0 := by
      have h := matchesProduction_length [] (children.map treeHead) hm
      simp only [List.length_nil, List.length_map] at h
      omega
    have hempty : children = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    refine ⟨[], ?_⟩
    simp [ptreeNonETopLevelDecsHOL]

/-- A valid node with a `cmlG` production satisfies `TopStmt`: only the
    conjunct matching the node's nonterminal is non-vacuous. -/
private theorem topStmt_of_node {M : Nonterminal} (l : Misc.Location.Locs)
    (children : List Mlptree)
    (ih : ∀ t, t ∈ children → TopStmt t)
    (hchildren : ∀ t ∈ children, validPtree CakeParser.CfgGrammar.cmlGrammar t)
    (hm : (CakeParser.CfgGrammar.productions M).any
      (fun p => CakeParser.CfgGrammar.matchesProduction p (children.map treeHead)) = true) :
    TopStmt (.node (.inl M, l) children) := by
  intro toks' hval hfr'
  refine ⟨?_, ?_⟩
  · intro hhead
    have hM : M = .nTopLevelDecs := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact top_node_nTopLevelDecs l children toks' ih hchildren hm hfr'
  · intro hhead
    have hM : M = .nNonETopLevelDecs := head_nt_inj (treeHead_node_inl M l children) hhead
    subst hM
    exact top_node_nNonETopLevelDecs l children toks' ih hchildren hm hfr'

/-- HOL's `ptree_ind` over the top-level declaration readers, with the joint
    statement `TopStmt` for the tree and its list motive. -/
private theorem topLevelDecs_ok0_aux :
    ∀ pt : Mlptree, TopStmt pt := by
  intro pt
  refine Misc.Grammar.ParseTree.rec
    (motive_1 := TopStmt)
    (motive_2 := fun ts => ∀ t, t ∈ ts → TopStmt t)
    ?_ ?_ ?_ ?_ pt
  · intro p toks hval hfr
    refine ⟨fun h => (leaf_nt_head_false h hfr).elim,
      fun h => (leaf_nt_head_false h hfr).elim⟩
  · intro rl children ih toks hval hfr
    obtain ⟨r, l⟩ := rl
    rw [validPtree.eq_2] at hval
    obtain ⟨⟨prods, hlook, hm⟩, hchildren⟩ := hval
    have hvalNode : validPtree CakeParser.CfgGrammar.cmlGrammar
        (.node (r, l) children : Mlptree) := by
      rw [validPtree.eq_2]
      exact ⟨⟨prods, hlook, hm⟩, hchildren⟩
    cases r with
    | inl M =>
        rw [CakeParser.CfgGrammar.lookup_nonterminal] at hlook
        have hprods : prods = fun rhs =>
            (CakeParser.CfgGrammar.productions M).any
              (fun p => CakeParser.CfgGrammar.matchesProduction p rhs) = true :=
          (Option.some.inj hlook).symm
        rw [hprods] at hm
        exact topStmt_of_node l children ih hchildren hm toks hvalNode hfr
    | inr n =>
        rw [CakeParser.CfgGrammar.lookup_auxiliary] at hlook
        simp at hlook
  · intro t ht
    simp at ht
  · intro head tail ihhead ihtail t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

/-- Exact port of HOL `TopLevelDecs_OK`: on a valid `cmlG` tree, the
    `nTopLevelDecs` and `nNonETopLevelDecs` readers succeed on their heads.
    Proof length (Q27): about 380 Lean lines against HOL's 20-line script
    (roughly 19x); the extra length is the explicit production and atom
    decomposition, one lemma per production of the two readers. -/
@[hol "cakeml/semantics/proofs/cmlPtreeConversionPropsScript.sml" "TopLevelDecs_OK"]
theorem topLevelDecs_ok (pt : Mlptree) (toks : List Token)
    (h : validPtree CakeParser.CfgGrammar.cmlGrammar pt ∧ toks.map .tok = treeFringe pt) :
    (treeHead pt = .nt (.inl .nTopLevelDecs) →
      ∃ ts : List Dec, ptreeTopLevelDecsHOL pt = some ts) ∧
      (treeHead pt = .nt (.inl .nNonETopLevelDecs) →
        ∃ ts : List Dec, ptreeNonETopLevelDecsHOL pt = some ts) := by
  obtain ⟨hval, hfr⟩ := h
  exact topLevelDecs_ok0_aux pt toks hval hfr

end Flapjack.CakeParser.PtreeConversionProps
