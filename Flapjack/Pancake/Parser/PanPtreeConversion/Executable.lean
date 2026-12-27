module

public import Flapjack.Pancake.Parser.PanPtreeConversion
public import Flapjack.Pancake.Parser.PanPEG.Executable
public import Flapjack.Basis.Pure.MlString.StringOrder

@[expose] public section

/-! Flapjack infrastructure: executable counterparts of the PanPtreeConversion
localisation and top-level parse. They have no standalone HOL originals; the
agreement theorems below relate them to the tagged definitions. -/

namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Pancake.PanLang
open PancakeNT

private theorem compareComputable_eq_compare :
    Flapjack.Basis.Pure.MlString.Order.compareComputable =
      Flapjack.Basis.Pure.MlString.Order.compare := by
  funext s1 s2
  exact (Flapjack.Basis.Pure.MlString.Order.compare_eq_compareComputable s1 s2).symm

private theorem empty_compareComputable :
    (Flapjack.Basis.Pure.Mlmap.empty (α := MlString) (β := Unit)
        Flapjack.Basis.Pure.MlString.Order.compareComputable) =
      (Flapjack.Basis.Pure.Mlmap.empty (α := MlString) (β := Unit)
        Flapjack.Basis.Pure.MlString.Order.compare) := by
  simp [Flapjack.Basis.Pure.Mlmap.empty, compareComputable_eq_compare]

/-- Computable global-declaration collector using the computable string order. -/
def collectGlobalsComputable {width : Nat} [NeZero width] :
    List (DeclHOL width) →
      Flapjack.Basis.Pure.Mlmap.Mlmap MlString Unit
  | [] => Flapjack.Basis.Pure.Mlmap.empty
      Flapjack.Basis.Pure.MlString.Order.compareComputable
  | d :: ds =>
      match d with
      | .decl _ v _ =>
          Flapjack.Basis.Pure.Mlmap.insert (collectGlobalsComputable ds) v ()
      | _ => collectGlobalsComputable ds

/-- Flapjack infrastructure: the computable global collector agrees with the
tagged `collectGlobals`. -/
theorem collectGlobalsComputable_eq {width : Nat} [NeZero width]
    (ds : List (DeclHOL width)) :
    collectGlobalsComputable ds = collectGlobals ds := by
  induction ds with
  | nil =>
      simp [collectGlobalsComputable, collectGlobals, empty_compareComputable]
  | cons d ds ih =>
      cases d with
      | decl shape v e =>
          simp [collectGlobalsComputable, collectGlobals, ih]
      | name n fields =>
          simp [collectGlobalsComputable, collectGlobals, ih]
      | exnDecl n shape =>
          simp [collectGlobalsComputable, collectGlobals, ih]
      | function f =>
          simp [collectGlobalsComputable, collectGlobals, ih]

/-- Computable top-level localisation using the computable string order. -/
def localiseTopDecsComputable {width : Nat} [NeZero width]
    (decs : List (DeclHOL width)) : List (DeclHOL width) :=
  decs.map
    (localiseTopDec (Flapjack.Basis.Pure.Mlmap.empty
      Flapjack.Basis.Pure.MlString.Order.compareComputable))

/-- Flapjack infrastructure: computable top-level localisation agrees with the
tagged `localiseTopDecs`. -/
theorem localiseTopDecsComputable_eq {width : Nat} [NeZero width]
    (decs : List (DeclHOL width)) :
    localiseTopDecsComputable decs = localiseTopDecs decs := by
  unfold localiseTopDecsComputable localiseTopDecs
  simp [empty_compareComputable]

/-- Executable `parse_topdecs_to_ast`: lex, fuel-parse and convert source to
localised top-level declarations. -/
def parseTopDecs {width : Nat} [NeZero width] (s : List HolChar) :
    Sum (List (DeclHOL width)) (List (MlString × Locs)) :=
  match safePancakeLex s with
  | .inl toks =>
      match parseComputable toks with
      | .inl e =>
          match convTopDecList e with
          | some funs => .inl (localiseTopDecsComputable funs)
          | none => .inr [(ofString "Parse tree conversion failed", unknownLoc)]
      | .inr err => .inr err
  | .inr err => .inr err

/-- Flapjack infrastructure: executable `parseTopDecs` agrees with the tagged
`parseTopDecsToAst` on every source character list. -/
theorem parseTopDecs_eq {width : Nat} [NeZero width] (s : List HolChar) :
    parseTopDecs (width := width) s = parseTopDecsToAst (width := width) s := by
  unfold parseTopDecs parseTopDecsToAst
  cases hs : safePancakeLex s with
  | inl toks =>
      simp only [parseComputable_eq_parse toks]
      cases hp : parse toks with
      | inl e =>
          cases hc : convTopDecList (width := width) e with
          | none => simp [hc]
          | some funs =>
              simp [hc, localiseTopDecsComputable_eq (width := width)]
      | inr err => simp
  | inr err => simp

end Flapjack.Pancake.Parser
