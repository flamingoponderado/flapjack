module

public import Flapjack.Misc.PegGrammar
public import Flapjack.CakeParser.Nonterminal
public import Flapjack.CakeParser.Tokens

@[expose] public section

/-! `cakeml/compiler/parsing/cmlPEGScript.sml`: the CakeML PEG's grammar-building
helpers.  The grammar is over `PegSym Token Nonterminal (List (ParseTree Token
Nonterminal Locs)) String`; HOL's `mkNT` overload is `Sum.inl`, `ptree_list_loc`
is `treeListLoc`, `Lf`/`Nd` are `ParseTree.leaf`/`.node`, `FOLDR` is
`List.foldr` and `FST`/`SND` are `Prod.fst`/`Prod.snd`.  The `cmlPEG` module
redefines `choicel` and `pegf` because its versions use `[]` where `pegScript`'s
use `ARB`, so those two are `choicelCml` and `pegfCml` here. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location

/-- Original `sumID_def` (`cmlPEGScript.sml:36`): the identity on a sum. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "sumID_def"]
def sumID {γ : Type} : Sum γ γ → γ
  | .inl x => x
  | .inr y => y

/-- Original `mktokLf_def` (`cmlPEGScript.sml:40`): a leaf tree from a token
    and its location. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "mktokLf_def"]
def mktokLf {α β loc : Type} (t : α × loc) : List (ParseTree α β loc) :=
  [.leaf (.tok t.1, t.2)]

/-- Original `mkNd_def` (`cmlPEGScript.sml:44`): a node whose location is the
    merge of its children's. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "mkNd_def"]
def mkNd {α β : Type} (ntnm : Sum β Nat) (l : List (ParseTree α β Locs)) :
    ParseTree α β Locs :=
  .node (ntnm, treeListLoc l) l

/-- Original `bindNT0_def` (`cmlPEGScript.sml:48`): a node headed by the
    nonterminal `ntnm` (HOL's `mkNT` is the `INL` injection). -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "bindNT0_def"]
def bindNT0 {α : Type} (ntnm : Nonterminal) (l : List (ParseTree α Nonterminal Locs)) :
    ParseTree α Nonterminal Locs :=
  .node (Sum.inl ntnm, treeListLoc l) l

/-- Original `bindNT_def` (`cmlPEGScript.sml:52`): the singleton list holding
    the nonterminal-headed node. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "bindNT_def"]
def bindNT {α : Type} (ntnm : Nonterminal) (l : List (ParseTree α Nonterminal Locs)) :
    List (ParseTree α Nonterminal Locs) :=
  [bindNT0 ntnm l]

/-- Original `mk_linfix_def` (`cmlPEGScript.sml:56`): fold the operator/operand
    pairs into left-nested nodes. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "mk_linfix_def"]
def mkLinfix {α β : Type} (tgt : Sum β Nat) :
    ParseTree α β Locs → List (ParseTree α β Locs) → ParseTree α β Locs
  | acc, [] => acc
  | acc, [_] => acc
  | acc, opt :: t :: rest => mkLinfix tgt (mkNd tgt [acc, opt, t]) rest

/-- Original `mk_rinfix_def` (`cmlPEGScript.sml:62`): fold the operand/operator
    pairs into right-nested nodes. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "mk_rinfix_def"]
def mkRinfix {α β : Type} (tgt : Sum β Nat) :
    List (ParseTree α β Locs) → ParseTree α β Locs
  | [] => mkNd tgt []
  | [t] => mkNd tgt [t]
  | t :: opt :: rest => mkNd tgt [t, opt, mkRinfix tgt rest]

/-- Original `peg_linfix_def` (`cmlPEGScript.sml:68`): a left-associative
    operator chain; HOL's `(++)` action is list append and `FLAT` is
    `List.flatten`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "peg_linfix_def"]
def pegLinfix {α β ε : Type} (tgtnt : Sum β Nat)
    (rptsym opsym : PegSym α β (List (ParseTree α β Locs)) ε) :
    PegSym α β (List (ParseTree α β Locs)) ε :=
  .seq rptsym (.rpt (.seq opsym rptsym (· ++ ·)) List.flatten)
    (fun a b => match a with
      | [] => []
      | h :: _ => [mkLinfix tgtnt (mkNd tgtnt [h]) b])

/-- Original `choicel_def` (`cmlPEGScript.sml:81`): `cmlPEG`'s ordered choice,
    whose empty list fails through `not (empty []) []`; HOL's `sum_CASE s I I`
    is `sumID`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "choicel_def"]
def choicelCml {α β δ ε : Type} : List (PegSym α β (List δ) ε) → PegSym α β (List δ) ε
  | [] => .not (.empty []) []
  | h :: t => .choice h (choicelCml t) sumID

/-- Original `pegf_def` (`cmlPEGScript.sml:86`): `cmlPEG`'s sequence keeping
    only the first value, with the discarded `empty []` value. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "pegf_def"]
def pegfCml {α β δ ε : Type} (sym : PegSym α β (List δ) ε) (f : List δ → List δ) :
    PegSym α β (List δ) ε :=
  .seq sym (.empty []) (fun l1 _ => f l1)

/-- Original `seql_def` (`cmlPEGScript.sml:90`): sequence a list of
    expressions; HOL's `FOLDR (λp acc. seq p acc (++)) (empty []) l`. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "seql_def"]
def seqlCml {α β δ ε : Type} (l : List (PegSym α β (List δ) ε)) (f : List δ → List δ) :
    PegSym α β (List δ) ε :=
  pegfCml (l.foldr (fun p acc => .seq p acc (· ++ ·)) (.empty [])) f

/-- Original `try_def` (`cmlPEGScript.sml:99`): try the expression, else the
    empty match. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "try_def"]
def tryCml {α β δ ε : Type} (sym : PegSym α β (List δ) ε) : PegSym α β (List δ) ε :=
  choicelCml [sym, .empty []]

/-- Original `tokeq_def` (`cmlPEGScript.sml:103`): match one specific token. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "tokeq_def"]
def tokeq {β ε : Type} (t : Token) : PegSym Token β (List (ParseTree Token β Locs)) ε :=
  .tok (fun x => x = t) (mktokLf (α := Token) (loc := Locs))

/-- Original `tokSymP_def` (`cmlPEGScript.sml:107`): match a token whose symbol
    text satisfies `P`; HOL's option monad is `Option.bind` and `assert` is the
    `if`-then-`some ()`-else-`none` guard. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "tokSymP_def"]
def tokSymP {β ε : Type} (P : Flapjack.Basis.Pure.MlString.MlString → Bool) :
    PegSym Token β (List (ParseTree Token β Locs)) ε :=
  .tok (fun t => (destSymbolT t).bind (fun s => if P s then some () else none) = some ())
    (mktokLf (α := Token) (loc := Locs))

/-- Original `pnt_def` (`cmlPEGScript.sml:112`): refer to a nonterminal. -/
@[hol "cakeml/compiler/parsing/cmlPEGScript.sml" "pnt_def"]
def pnt {α β ε : Type} (ntsym : Nonterminal) : PegSym α Nonterminal β ε :=
  .nt (Sum.inl ntsym) id

/-- Original `sym2peg_def` (`pegCompleteScript.sml:300`): the PEG expression a
    grammar symbol stands for. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "sym2peg_def"]
def sym2peg {ε : Type} :
    Flapjack.Misc.Grammar.Symbol Token Nonterminal →
      PegSym Token Nonterminal
        (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)) ε
  | .tok tk => tokeq tk
  | .nt N => .nt N id

/-- Original `peg_eval_choicel_NIL` (`pegSoundScript.sml:27`): the empty ordered
    choice always fails at the input location with the grammar's `notFAIL`
    message. -/
@[hol "cakeml/compiler/parsing/proofs/pegSoundScript.sml" "peg_eval_choicel_NIL"]
theorem pegEvalChoicelNil {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (x : PegResult (List (α × Locs)) (List δ) ε) :
    PegEval G (i0, choicelCml (α := α) (β := β) (δ := δ) (ε := ε) []) x ↔
      x = .failure (sloc i0) G.notFail := by
  rw [choicelCml]
  constructor
  · intro h
    cases h with
    | notFailure _ _ _ _ => rfl
    | notSuccess _ s c fr hinner hfail =>
      cases hinner with
      | empty _ _ => simp [isFailure] at hfail
  · intro hx
    subst hx
    exact PegEval.notFailure (.empty ([] : List δ)) i0 (.success i0 [] none) []
      (PegEval.empty i0 []) rfl

end Flapjack.CakeParser
