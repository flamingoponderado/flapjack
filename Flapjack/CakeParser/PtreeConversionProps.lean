module

public import Flapjack.CakeParser.PtreeConversion
public import Flapjack.CakeParser.PtreeConversion.Exact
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

end Flapjack.CakeParser.PtreeConversionProps
