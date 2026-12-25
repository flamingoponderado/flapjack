module

public import Flapjack.HolRef
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.Misc.RichList

@[expose] public section

/-!
# Cake `mlstring$splitl` and `mlstring$tokens`

Lean counterparts of `splitl_aux_def`, `splitl_def`, `tokens_aux_def` and
`tokens_def` in `cakeml/basis/pure/mlstringScript.sml`, together with
`tokens_filter`.  HOL's `string` carrier is `List HolChar`, `strsub` is the
tagged `Flapjack.Basis.Pure.MlString.strsub` (`EL` on the character list) and
`extract` is the tagged `extract`, so the definitions are noncomputable like
them.  HOL's boolean conjunction in the `splitl_aux` guard is Lean's `&&`.
-/

namespace Flapjack.Basis.Pure.MlString

open MlString

/-- Original `splitl_aux_def`: consume characters while `P` holds, returning the
consumed prefix and the remaining suffix. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "splitl_aux_def"]
noncomputable def splitlAux (P : HolChar → Bool) (s : MlString) (i : Nat) :
    MlString × MlString :=
  if i < strlen s && P (strsub s i) then splitlAux P s (i + 1)
  else (extract s 0 (some i), extract s i none)
termination_by strlen s - i
decreasing_by
  simp_all only [Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Original `splitl_def`: split from the first character. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "splitl_def"]
noncomputable def splitl (P : HolChar → Bool) (s : MlString) : MlString × MlString :=
  splitlAux P s 0

/-- Original `tokens_aux_def`: collect the maximal runs of characters that do
not satisfy `f`, keeping the current run reversed in `ss`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_aux_def"]
noncomputable def tokensAux (f : HolChar → Bool) (s : MlString) (ss : List HolChar)
    (n : Nat) : Nat → List MlString
  | 0 => match ss with
      | [] => []
      | h :: t => [.implode (h :: t).reverse]
  | len + 1 => match ss with
      | [] =>
        if f (strsub s n) then tokensAux f s [] (n + 1) len
        else tokensAux f s [strsub s n] (n + 1) len
      | h :: t =>
        if f (strsub s n) then
          .implode (h :: t).reverse :: tokensAux f s [] (n + 1) len
        else tokensAux f s (strsub s n :: h :: t) (n + 1) len

/-- Original `tokens_def`: split the whole string at the characters satisfying
`f`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_def"]
noncomputable def tokens (f : HolChar → Bool) (s : MlString) : List MlString :=
  tokensAux f s [] 0 (strlen s)

/-- Lean-only specification function for `tokensAux`, used by the port of
    `TOKENS_eq_tokens_aux`. It walks the remaining characters exactly as
    `tokensAux` walks its fuel, and returns the tokens as character lists. -/
private def tokensAuxSpec (P : HolChar → Bool) (ss : List HolChar) :
    List HolChar → List (List HolChar)
  | [] => match ss with
      | [] => []
      | _ => [ss.reverse]
  | y :: ys =>
    if P y then
      match ss with
      | [] => tokensAuxSpec P [] ys
      | _ => ss.reverse :: tokensAuxSpec P [] ys
    else tokensAuxSpec P (y :: ss) ys

/-- Lean-only helper for the port of `TOKENS_eq_tokens_aux`: mapping `explode`
    over the fuel-driven `tokensAux` equals the specification function applied
    to the dropped suffix, whenever the fuel matches the suffix length. -/
private theorem tokensAux_spec (P : HolChar → Bool) (s : MlString) :
    ∀ (ss : List HolChar) (len n : Nat), n + len = (explode s).length →
      (tokensAux P s ss n len).map MlString.explode =
        tokensAuxSpec P ss ((explode s).drop n) := by
  intro ss len n
  revert ss n
  induction len with
  | zero =>
    intro ss n h
    have hn : (explode s).length ≤ n := by omega
    rw [List.drop_eq_nil_of_le hn]
    cases ss with
    | nil => simp only [tokensAux, tokensAuxSpec, List.map_nil]
    | cons h t =>
      simp only [tokensAux, tokensAuxSpec, List.map_cons, List.map_nil, explode_implode]
  | succ len ih =>
    intro ss n h
    have hn : n < (explode s).length := by omega
    have hnext : n + 1 + len = (explode s).length := by omega
    have hsub : strsub s n = (explode s)[n] := holEl_eq_getElem n (explode s) hn
    simp only [tokensAux, hsub, List.drop_eq_getElem_cons hn]
    by_cases hf : P (explode s)[n]
    · cases ss with
      | nil =>
        simp only [hf, ite_true, tokensAuxSpec]
        exact ih [] (n + 1) hnext
      | cons h t =>
        simp only [hf, ite_true, tokensAuxSpec, List.map_cons, explode_implode]
        rw [ih [] (n + 1) hnext]
    · cases ss with
      | nil =>
        simp only [hf, Bool.false_eq_true, ite_false, tokensAuxSpec]
        exact ih [(explode s)[n]] (n + 1) hnext
      | cons h t =>
        simp only [hf, Bool.false_eq_true, ite_false, tokensAuxSpec]
        exact ih ((explode s)[n] :: h :: t) (n + 1) hnext

/-- Concatenating the tokens drops the separator characters. -/
private theorem tokensAux_concat (f : HolChar → Bool) (s : MlString) :
    ∀ (ss : List HolChar) (len n : Nat), n + len = strlen s →
      concat (tokensAux f s ss n len) =
        .implode (ss.reverse ++ ((explode s).drop n).filter (fun c => !(f c))) := by
  intro ss len n
  revert ss n
  induction len with
  | zero =>
    intro ss n h
    have hn : (explode s).length ≤ n := by
      simp only [strlen_eq_explode_length] at h
      omega
    cases ss with
    | nil =>
      simp only [tokensAux, List.drop_eq_nil_of_le hn, List.filter_nil, List.append_nil,
        List.reverse_nil, concat_nil]
    | cons h t =>
      simp only [tokensAux, List.drop_eq_nil_of_le hn, List.filter_nil, List.append_nil,
        concat_cons, concat_nil, strcat_eq_implode_append, explode_implode]
  | succ len ih =>
    intro ss n h
    have hn : n < (explode s).length := by
      simp only [strlen_eq_explode_length] at h
      omega
    have hnext : n + 1 + len = strlen s := by omega
    have hsub : strsub s n = (explode s)[n] := holEl_eq_getElem n (explode s) hn
    simp only [tokensAux, hsub, List.drop_eq_getElem_cons hn]
    by_cases hf : f (explode s)[n]
    · cases ss with
      | nil =>
        simp only [hf, ite_true, List.filter_cons]
        rw [ih [] (n + 1) hnext]
        simp
      | cons h t =>
        simp only [hf, ite_true, List.filter_cons, concat_cons]
        rw [strcat_eq_implode_append, explode_implode, ih [] (n + 1) hnext]
        simp
    · cases ss with
      | nil =>
        simp only [hf, Bool.false_eq_true, ite_false, List.filter_cons,
          ih [(explode s)[n]] (n + 1) hnext]
        simp
      | cons h t =>
        simp only [hf, Bool.false_eq_true, ite_false, List.filter_cons,
          ih ((explode s)[n] :: h :: t) (n + 1) hnext]
        simp

/-- Original `tokens_filter`: concatenating the tokens drops the separators. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_filter"]
theorem tokens_concat (f : HolChar → Bool) (s : MlString) :
    concat (tokens f s) = .implode ((explode s).filter (fun c => !(f c))) := by
  unfold tokens
  simpa using tokensAux_concat f s [] (strlen s) 0 (by omega)

/-- Original `tokens_aux_filter` (a `[local]` theorem): concatenating the
auxiliary token walk drops the separators from the remaining suffix. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_aux_filter"]
theorem tokensAux_filter (f : HolChar → Bool) (s : MlString) (ss : List HolChar)
    (n len : Nat) (h : n + len = strlen s) :
    concat (tokensAux f s ss n len) =
      .implode (ss.reverse ++ ((explode s).drop n).filter (fun c => !(f c))) :=
  tokensAux_concat f s ss len n h

/-- Original `tokens_alt_aux_def`: collect the maximal runs of non-separator
characters while tracking the run start `i` and the scan position `j`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_alt_aux_def"]
noncomputable def tokensAltAux (f : HolChar → Bool) (s : MlString) (i j n : Nat) :
    List MlString :=
  if j < n then
    if f (strsub s j) then
      if i = j then tokensAltAux f s (i + 1) (j + 1) n
      else substring s i (j - i) :: tokensAltAux f s (j + 1) (j + 1) n
    else tokensAltAux f s i (j + 1) n
  else if i = j then [] else [substring s i (j - i)]
termination_by n - j
decreasing_by
  all_goals omega

/-- An empty substring is the empty string. -/
private theorem substring_zero_len (s : MlString) (off : Nat) :
    substring s off 0 = .implode [] := by
  simp only [substring]
  split
  · simp
  · split
    · omega
    · simp

/-- Extending the scanned prefix by one character appends that character. -/
private theorem explode_substring_succ (s : MlString) (i j : Nat) (hij : i ≤ j)
    (hjn : j < strlen s) :
    explode (substring s i (j + 1 - i)) =
      explode (substring s i (j - i)) ++ [strsub s j] := by
  have hstep : j + 1 - i = (j - i) + 1 := by omega
  have hbound : i + (j - i) + 1 ≤ strlen s := by omega
  have hij' : i + (j - i) = j := by omega
  rw [hstep, substring_add i (j - i) 1 s hbound, hij', substring_one_strsub j s hjn]
  simp only [explode_strcat, explode_implode_eq, chrToStr]

/-- The reversed prefix is empty exactly when the run start reached the scan
position. -/
private theorem acc_nil_iff (s : MlString) (i j : Nat) (hij : i ≤ j) (hjn : j ≤ strlen s) :
    (explode (substring s i (j - i))).reverse = [] ↔ i = j := by
  have hbound : i + (j - i) ≤ strlen s := by omega
  have hlen : strlen (substring s i (j - i)) = j - i := by
    rw [strlen_substring, ite_eq_left hbound]
  constructor
  · intro h
    have h0 : (explode (substring s i (j - i))).length = 0 := by
      have := congrArg List.length h
      simpa using this
    rw [← strlen_eq_explode_length, hlen] at h0
    omega
  · intro h
    have h0 : j - i = 0 := by omega
    have hlen0 : (explode (substring s i (j - i))).length = 0 := by
      rw [← strlen_eq_explode_length, hlen, h0]
    have hnil : explode (substring s i (j - i)) = [] := List.eq_nil_of_length_eq_zero hlen0
    rw [hnil]
    rfl

/-- A one-character prefix starting at `j` is that character. -/
private theorem singleton_eq_reverse_substring (s : MlString) (j : Nat) (hjn : j < strlen s) :
    [strsub s j] = (explode (substring s j (j + 1 - j))).reverse := by
  have h1 : j + 1 - j = 1 := by omega
  rw [h1, substring_one_strsub j s hjn]
  simp only [chrToStr, explode_implode_eq, List.reverse_singleton]

/-- Original `tokens_alt_tokens_alt_aux`: the scan-based tokenizer agrees with
`tokens_aux` at every starting point. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_alt_tokens_alt_aux"]
theorem tokensAlt_tokensAux (f : HolChar → Bool) (s : MlString) :
    ∀ (acc : List HolChar) (j l : Nat) (i : Nat),
      i ≤ j ∧ j ≤ strlen s ∧ strlen s - j = l ∧
        acc = (explode (substring s i (j - i))).reverse →
      tokensAux f s acc j l = tokensAltAux f s i j (strlen s) := by
  intro acc j l
  revert acc j
  induction l with
  | zero =>
      intro acc j i h
      obtain ⟨hij, hjn, hlen, hacc⟩ := h
      have hjeq : j = strlen s := by omega
      subst j
      cases acc with
      | nil =>
          have hieq : i = strlen s :=
            (acc_nil_iff s i (strlen s) hij (by omega)).mp hacc.symm
          subst i
          rw [tokensAux, tokensAltAux.eq_def, ite_eq_right (by omega : ¬ strlen s < strlen s)]
          rw [ite_eq_left rfl]
      | cons h t =>
          have hhead : .implode (h :: t).reverse = substring s i (strlen s - i) := by
            rw [hacc, List.reverse_reverse, implode_explode]
          have hne : i ≠ strlen s := by
            intro heq
            have hnil : (explode (substring s i (strlen s - i))).reverse = [] :=
              (acc_nil_iff s i (strlen s) hij (by omega)).mpr heq
            rw [hnil] at hacc
            exact List.cons_ne_nil h t hacc
          rw [tokensAux, tokensAltAux.eq_def, ite_eq_right (by omega : ¬ strlen s < strlen s)]
          rw [ite_eq_right hne, hhead]
  | succ l ih =>
      intro acc j i h
      obtain ⟨hij, hjn, hlen, hacc⟩ := h
      have hjn' : j < strlen s := by omega
      have hnext : strlen s - (j + 1) = l := by omega
      cases acc with
      | nil =>
          have hieq : i = j := (acc_nil_iff s i j hij hjn).mp hacc.symm
          subst i
          rw [tokensAux, tokensAltAux.eq_def, ite_eq_left hjn']
          by_cases hf : f (strsub s j)
          · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left rfl]
            refine ih [] (j + 1) (j + 1) ⟨by omega, by omega, hnext, ?_⟩
            rw [Nat.sub_self]
            simp only [substring_zero_len, explode_implode_eq, List.reverse_nil]
          · rw [ite_eq_right hf, ite_eq_right hf]
            refine ih [strsub s j] (j + 1) j ⟨by omega, by omega, hnext, ?_⟩
            exact singleton_eq_reverse_substring s j hjn'
      | cons h t =>
          have hne : i ≠ j := by
            intro heq
            have hnil : (explode (substring s i (j - i))).reverse = [] :=
              (acc_nil_iff s i j hij hjn).mpr heq
            rw [hnil] at hacc
            exact List.cons_ne_nil h t hacc
          rw [tokensAux, tokensAltAux.eq_def, ite_eq_left hjn']
          by_cases hf : f (strsub s j)
          · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_right hne]
            have hhead : .implode (h :: t).reverse = substring s i (j - i) := by
              rw [hacc, List.reverse_reverse, implode_explode]
            have htail :
                tokensAux f s [] (j + 1) l = tokensAltAux f s (j + 1) (j + 1) (strlen s) := by
              refine ih [] (j + 1) (j + 1) ⟨by omega, by omega, hnext, ?_⟩
              rw [Nat.sub_self]
              simp only [substring_zero_len, explode_implode_eq, List.reverse_nil]
            rw [hhead, htail]
          · rw [ite_eq_right hf, ite_eq_right hf]
            have hacc' :
                strsub s j :: h :: t = (explode (substring s i (j + 1 - i))).reverse := by
              rw [hacc, explode_substring_succ s i j hij hjn', List.reverse_append]
              rw [List.reverse_singleton]
              rfl
            exact ih (strsub s j :: h :: t) (j + 1) i ⟨by omega, by omega, hnext, hacc'⟩

/-- Original `tokens_alt`: tokenizing the whole string from position `0`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_alt"]
theorem tokens_alt (f : HolChar → Bool) (s : MlString) :
    tokens f s = tokensAltAux f s 0 0 (strlen s) := by
  rw [tokens]
  exact tokensAlt_tokensAux f s [] 0 (strlen s) 0 ⟨by omega, by omega, by omega, by simp⟩

/-- A substring starting at `0` is a prefix of the character list. -/
private theorem substring_zero_off (s : MlString) (len : Nat) :
    substring s 0 len = .implode ((explode s).take len) := by
  rw [substring, List.drop_zero]
  by_cases h : len ≤ strlen s
  · rw [ite_eq_left (by simpa using h)]
  · rw [ite_eq_right (by simpa using h)]
    have hle : strlen s ≤ len := by omega
    rw [ite_eq_left (Nat.zero_le _)]
    rw [List.take_of_length_le (by simpa [strlen_eq_explode_length] using hle)]

/-- A substring from `i` to the end is a suffix of the character list. -/
private theorem substring_suffix (s : MlString) (i : Nat) :
    substring s i (strlen s - i) = .implode ((explode s).drop i) := by
  rw [substring]
  by_cases hi : i ≤ strlen s
  · rw [ite_eq_left (by omega)]
    have hlen : ((explode s).drop i).length = strlen s - i := by
      rw [List.length_drop, strlen_eq_explode_length]
    rw [List.take_of_length_le (by omega)]
  · have hge : strlen s ≤ i := by omega
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using hge)]

/-- Taking the minimum of the list length and a bound is the same as taking the
bound. -/
private theorem take_min (l : List HolChar) (n : Nat) :
    l.take (min l.length n) = l.take n := by
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_right h]
  · have hle : l.length ≤ n := by omega
    rw [Nat.min_eq_left hle, List.take_of_length_le hle, List.take_length]

/-- The prefix extraction is the character-list prefix. -/
private theorem extract_zero_some (s : MlString) (i : Nat) :
    extract s 0 (some i) = .implode ((explode s).take i) := by
  rw [extract]
  by_cases h : strlen s ≤ 0
  · rw [ite_eq_left h]
    have h0 : (explode s).length = 0 := by
      simpa [strlen_eq_explode_length] using h
    rw [List.eq_nil_of_length_eq_zero h0]
    simp
  · rw [ite_eq_right h, Nat.sub_zero, substring_zero_off, strlen_eq_explode_length, take_min]

/-- The suffix extraction is the character-list suffix. -/
private theorem extract_none (s : MlString) (i : Nat) :
    extract s i none = .implode ((explode s).drop i) := by
  rw [extract]
  by_cases h : strlen s ≤ i
  · rw [ite_eq_left h, List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using h)]
  · rw [ite_eq_right h, substring_suffix]

/-- Original `splitl_aux_SPLITP`: the scan-based splitter is the `SPLITP` split
of the suffix, prefixed by the skipped characters. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "splitl_aux_SPLITP"]
theorem splitlAux_splitP (P : HolChar → Bool) (s : MlString) (i : Nat) :
    splitlAux P s i =
      Prod.map (fun l => MlString.implode ((explode s).take i ++ l)) MlString.implode
        (splitP (fun c => !(P c)) ((explode s).drop i)) := by
  fun_induction splitlAux P s i with
  | case1 i hn ih1 =>
      rw [Bool.and_eq_true] at hn
      have hlt : i < strlen s := of_decide_eq_true hn.1
      have hp : P (strsub s i) = true := hn.2
      have hi : i < (explode s).length := by
        simpa [strlen_eq_explode_length] using hlt
      have hsub : strsub s i = (explode s)[i] := holEl_eq_getElem i (explode s) hi
      have hdrop : (explode s).drop i = strsub s i :: (explode s).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons hi, hsub]
      have htake : (explode s).take (i + 1) = (explode s).take i ++ [strsub s i] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, hsub]
        rfl
      rw [ih1, hdrop, splitP, ite_eq_right (by simp [hp]), htake]
      simp only [List.append_assoc]
      rfl
  | case2 i hn =>
      by_cases hlt : i < strlen s
      · have hp : ¬(P (strsub s i) = true) := by
          intro hpt
          apply hn
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true_eq.mpr hlt, hpt⟩
        have hi : i < (explode s).length := by
          simpa [strlen_eq_explode_length] using hlt
        have hsub : strsub s i = (explode s)[i] := holEl_eq_getElem i (explode s) hi
        have hdrop : (explode s).drop i = strsub s i :: (explode s).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons hi, hsub]
        rw [extract_zero_some, extract_none, hdrop, splitP, ite_eq_left (by simp [hp])]
        simp
      · have hge : strlen s ≤ i := by omega
        rw [extract_zero_some, extract_none,
          List.drop_eq_nil_of_le (by simpa [strlen_eq_explode_length] using hge), splitP]
        simp

/-- Original `splitl_SPLITL`: splitting from the start is the `SPLITL` split of
the character list. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "splitl_SPLITL"]
theorem splitl_splitL (P : HolChar → Bool) (s : MlString) :
    splitl P s = Prod.map MlString.implode MlString.implode (splitL P (explode s)) := by
  rw [splitl, splitlAux_splitP, splitL, List.drop_zero, List.take_zero]
  cases splitP (fun c => !(P c)) (explode s) with
  | mk a b => rfl

/-- Original `TOKENS_def`: split a character list into maximal runs of
non-separator characters. HOL's `NULL l` test is `l = []` and `TL r` is
`r.tail`; the second pattern destructures the consumed run as a cons so its
nonemptiness is visible to the termination proof. -/
@[hol "HOL/src/string/stringScript.sml" "TOKENS_def"]
noncomputable def tokensHOL (P : HolChar → Bool) : List HolChar → List (List HolChar)
  | [] => []
  | h :: t =>
    match _hsplit : splitP P (h :: t) with
    | ([], r) => tokensHOL P r.tail
    | (a :: as, r) => (a :: as) :: tokensHOL P r
termination_by l => l.length
decreasing_by
  · have hr : r = h :: t := splitP_nil_fst P (h :: t) r _hsplit
    rw [hr]
    simp
  · have hjoin : h :: t = (a :: as) ++ r := splitP_join P (h :: t) (a :: as) r _hsplit
    rw [hjoin]
    simp only [List.length_cons, List.length_append]
    omega

/-- The empty list has no tokens. -/
theorem tokensHOL_nil (P : HolChar → Bool) : tokensHOL P [] = [] := by
  rw [tokensHOL]

/-- A separator at the head is skipped. -/
theorem tokensHOL_split_nil (P : HolChar → Bool) (h : HolChar) (t r : List HolChar)
    (hsp : splitP P (h :: t) = ([], r)) :
    tokensHOL P (h :: t) = tokensHOL P r.tail := by
  rw [tokensHOL, hsp]

/-- A non-separator at the head starts a new token. -/
theorem tokensHOL_split_cons (P : HolChar → Bool) (h : HolChar) (t : List HolChar)
    (a : HolChar) (as r : List HolChar) (hsp : splitP P (h :: t) = (a :: as, r)) :
    tokensHOL P (h :: t) = (a :: as) :: tokensHOL P r := by
  rw [tokensHOL, hsp]

/-- Original `TOKENS_NIL`: a character list has no tokens exactly when every
    character is a separator. HOL states it with the predicate `f` free and
    quantifies only over `ls`, so the Lean statement keeps `ls` as the explicit
    binder and puts `f` after it; `EVERY f ls` is `ls.all P`. -/
@[hol "HOL/src/string/stringScript.sml" "TOKENS_NIL"]
theorem tokensHOL_nil_iff (ls : List HolChar) (P : HolChar → Bool) :
    tokensHOL P ls = [] ↔ ls.all P = true := by
  induction ls with
  | nil => simp [tokensHOL]
  | cons h t ih =>
    by_cases hp : P h
    · rw [tokensHOL_split_nil P h t (h :: t) (by simp [splitP, hp])]
      simp [hp, ih]
    · have hsp : splitP P (h :: t) = (h :: (splitP P t).1, (splitP P t).2) := by
        simp [splitP, hp]
      rw [tokensHOL_split_cons P h t h (splitP P t).1 (splitP P t).2 hsp]
      simp [hp]

/-- A list with no `P` element splits into itself and an empty remainder. -/
private theorem splitP_any_false {P : HolChar → Bool} {t : List HolChar}
    (ht : t.any P = false) : splitP P t = (t, []) := by
  induction t with
  | nil => simp [splitP]
  | cons h tl ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at ht
    obtain ⟨hh, ht'⟩ := ht
    have hpf : P h = false := by simpa using hh
    rw [splitP, ite_eq_right (by simp [hpf])]
    rw [ih ht']

/-- Splitting `t ++ x :: l2` when `x` satisfies the predicate: the first
    component is unchanged and the remainder is extended, unless `t` has no
    satisfying element, in which case the whole of `t` is consumed. -/
private theorem splitP_append_sep (P : HolChar → Bool) (x : HolChar) (hx : P x = true)
    (t l2 : List HolChar) :
    splitP P (t ++ x :: l2) =
      if t.any P then ((splitP P t).1, (splitP P t).2 ++ x :: l2) else (t, x :: l2) := by
  rw [splitP_append]
  by_cases ht : t.any P
  · rw [ite_eq_left ht, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    simp [splitP, hx]

/-- Original `TOKENS_APPEND`: a separator `x` splits the tokens, so appending
    `x :: l2` after `l1` appends `l2`'s tokens. HOL proves it by `TOKENS_ind`
    with `SPLITP_APPEND`, `SPLITP_NIL_SND_EVERY` and `EXISTS` case splits in
    about 20 lines; the Lean proof makes those splits explicit and runs to
    about 60 lines (3x), the faithful-case-split allowance recorded beside the
    declaration and in the manifest reviewer field. -/
@[hol "HOL/src/string/stringScript.sml" "TOKENS_APPEND"]
theorem tokensHOL_append_sep (P : HolChar → Bool) (l1 : List HolChar) (x : HolChar)
    (l2 : List HolChar) (hx : P x = true) :
    tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
  have main : ∀ n, ∀ l1 : List HolChar, l1.length = n →
      ∀ l2, tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2 := by
    intro n
    refine Nat.strongRecOn (motive := fun n => ∀ l1 : List HolChar, l1.length = n →
      ∀ l2, tokensHOL P (l1 ++ x :: l2) = tokensHOL P l1 ++ tokensHOL P l2) n ?_
    intro n ih l1 hl l2
    cases l1 with
      | nil =>
        rw [List.nil_append]
        rw [tokensHOL_split_nil P x l2 (x :: l2) (by simp [splitP, hx])]
        simp [tokensHOL]
      | cons h t =>
        rw [List.cons_append]
        have ht_lt : t.length < n := by
          simp only [List.length_cons] at hl
          omega
        by_cases hp : P h
        · rw [tokensHOL_split_nil P h t (h :: t) (by simp [splitP, hp])]
          rw [tokensHOL_split_nil P h (t ++ x :: l2) (h :: (t ++ x :: l2))
            (by simp [splitP, hp])]
          exact ih t.length ht_lt t rfl l2
        · rw [tokensHOL_split_cons P h t h (splitP P t).1 (splitP P t).2
            (by simp [splitP, hp])]
          rw [tokensHOL_split_cons P h (t ++ x :: l2) h
            (splitP P (t ++ x :: l2)).1 (splitP P (t ++ x :: l2)).2
            (by simp [splitP, hp])]
          rw [splitP_append_sep P x hx t l2]
          by_cases ht : t.any P
          · rw [ite_eq_left ht]
            have hlen : (splitP P t).2.length < n := by
              have hle := splitP_snd_length_le P t
              omega
            rw [ih (splitP P t).2.length hlen (splitP P t).2 rfl l2]
            rw [List.cons_append]
          · rw [ite_eq_right ht]
            have htf : t.any P = false := by simpa using ht
            rw [splitP_any_false htf]
            rw [tokensHOL_split_nil P x l2 (x :: l2) (by simp [splitP, hx])]
            simp [tokensHOL]
  exact main l1.length l1 rfl l2

/-- Lean-only right-hand side of `TOKENS_eq_tokens_aux`: the tokens of the
    remaining characters `cs`, with the current run `ss` (stored reversed)
    completed and emitted first. HOL writes it as a `case ss of` on the
    fuel-driven `tokens_aux`, using `EL n`, `DROP n`, `HD`, `TL` and `TOKENS`.
    `holHd` renders `HD` and `.tail` renders `TL`. Public because the statement
    of the tagged `tokensAux_explode_TOKENS` names it. -/
noncomputable def tokensAuxSpecHOL (P : HolChar → Bool) (ss : List HolChar)
    (cs : List HolChar) : List (List HolChar) :=
  match ss with
  | [] => tokensHOL P cs
  | hd :: tl =>
    if cs ≠ [] ∧ !(P cs[0]!) then
      ((hd :: tl).reverse ++ holHd (tokensHOL P cs)) :: (tokensHOL P cs).tail
    else if cs ≠ [] then (hd :: tl).reverse :: tokensHOL P cs
    else [(hd :: tl).reverse]

/-- The cons step of `tokensHOL` when the head is a separator. -/
private theorem tokensHOL_cons_true (P : HolChar → Bool) (y : HolChar) (ys : List HolChar)
    (hp : P y = true) : tokensHOL P (y :: ys) = tokensHOL P ys := by
  have hsp : splitP P (y :: ys) = ([], y :: ys) := by simp [splitP, hp]
  rw [tokensHOL_split_nil P y ys (y :: ys) hsp, List.tail_cons]

/-- The cons step of `tokensHOL` when the head is not a separator. -/
private theorem tokensHOL_cons_false (P : HolChar → Bool) (y : HolChar) (ys : List HolChar)
    (hp : P y = false) :
    tokensHOL P (y :: ys) = (y :: (splitP P ys).1) :: tokensHOL P (splitP P ys).2 := by
  have hsp : splitP P (y :: ys) = (y :: (splitP P ys).1, (splitP P ys).2) := by
    simp [splitP, hp]
  rw [tokensHOL_split_cons P y ys y (splitP P ys).1 (splitP P ys).2 hsp]

/-- The fuel-driven specification `tokensAuxSpec` matches the `TOKENS`-based
    right-hand side of `TOKENS_eq_tokens_aux`, for every current run. -/
private theorem tokensAuxSpec_eq_HOL (P : HolChar → Bool) (ss : List HolChar) :
    ∀ cs, tokensAuxSpec P ss cs = tokensAuxSpecHOL P ss cs := by
  intro cs
  induction cs generalizing ss with
  | nil =>
    cases ss with
    | nil => simp only [tokensAuxSpec, tokensAuxSpecHOL, tokensHOL]
    | cons hd tl => simp [tokensAuxSpec, tokensAuxSpecHOL]
  | cons y ys ih =>
    cases hp : P y
    case false =>
      have hT := tokensHOL_cons_false P y ys hp
      simp only [tokensAuxSpec, hp]
      rw [ih (y :: ss)]
      cases ys with
      | nil =>
        cases ss with
        | nil => simp [tokensAuxSpecHOL, hT, splitP, tokensHOL_nil]
        | cons hd tl => simp [tokensAuxSpecHOL, hT, splitP, holHd, hp, tokensHOL_nil]
      | cons y0 ys' =>
        cases hp0 : P y0
        case false =>
          have hT0 := tokensHOL_cons_false P y0 ys' hp0
          cases ss with
          | nil => simp [tokensAuxSpecHOL, hT, hT0, splitP, hp0, holHd]
          | cons hd tl => simp [tokensAuxSpecHOL, hT, hT0, splitP, hp0, hp, holHd]
        case true =>
          have hT0 := tokensHOL_cons_true P y0 ys' hp0
          cases ss with
          | nil => simp [tokensAuxSpecHOL, hT, hT0, splitP, hp0]
          | cons hd tl => simp [tokensAuxSpecHOL, hT, hT0, splitP, hp0, hp, holHd]
    case true =>
      have hT := tokensHOL_cons_true P y ys hp
      cases ss with
      | nil => simp [tokensAuxSpec, tokensAuxSpecHOL, hp, hT, ih []]
      | cons hd tl =>
        simp [tokensAuxSpec, tokensAuxSpecHOL, hp, hT, ih []]

/-- Inside the drop, HOL's `EL n (explode ls)` is the head of the remaining
    characters. -/
private theorem holEl_drop_getElem_bang (l : List HolChar) (n : Nat) (hn : n < l.length) :
    holEl n l = (l.drop n)[0]! := by
  rw [holEl_eq_getElem n l hn, List.drop_eq_getElem_cons hn, List.getElem!_cons_zero]

/-- Bridge between the `TOKENS`-shaped helper and HOL's literal right-hand
    side of `TOKENS_eq_tokens_aux`: `DROP n` is empty exactly when `len` is
    zero, and `EL n (explode ls)` is the head of that drop. -/
private theorem tokensAuxSpecHOL_drop (P : HolChar → Bool) (ls : MlString)
    (n len : Nat) (h : n + len = (explode ls).length) :
    ∀ ss, tokensAuxSpecHOL P ss ((explode ls).drop n) =
      match ss with
      | [] => tokensHOL P ((explode ls).drop n)
      | hd :: tl =>
        if len ≠ 0 ∧ !(P (holEl n (explode ls))) then
          ((hd :: tl).reverse ++ holHd (tokensHOL P ((explode ls).drop n))) ::
            (tokensHOL P ((explode ls).drop n)).tail
        else if len ≠ 0 then
          (hd :: tl).reverse :: tokensHOL P ((explode ls).drop n)
        else [(hd :: tl).reverse] := by
  intro ss
  cases ss with
  | nil => simp only [tokensAuxSpecHOL]
  | cons hd tl =>
    show tokensAuxSpecHOL P (hd :: tl) ((explode ls).drop n) =
      (if len ≠ 0 ∧ !(P (holEl n (explode ls))) then
        ((hd :: tl).reverse ++ holHd (tokensHOL P ((explode ls).drop n))) ::
          (tokensHOL P ((explode ls).drop n)).tail
      else if len ≠ 0 then
        (hd :: tl).reverse :: tokensHOL P ((explode ls).drop n)
      else [(hd :: tl).reverse])
    have hlenlen : ((explode ls).drop n).length = len := by
      rw [List.length_drop]
      omega
    by_cases hlen : len = 0
    · have hnil : (explode ls).drop n = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [hlenlen, hlen]
      simp [tokensAuxSpecHOL, hnil, hlen]
    · have hne : (explode ls).drop n ≠ [] := by
        intro h0
        rw [h0, List.length_nil] at hlenlen
        omega
      have hn : n < (explode ls).length := by omega
      have hel : holEl n (explode ls) = ((explode ls).drop n)[0]! :=
        holEl_drop_getElem_bang (explode ls) n hn
      simp [tokensAuxSpecHOL, hne, hel, hlen]

/-- Original `TOKENS_eq_tokens_aux`: mapping `explode` over the fuel-driven
    token walk equals HOL's `TOKENS` of the remaining characters, with the
    current run completed. HOL proves it by induction on `tokens_aux`'s length
    argument with `SPLITP`/`DROP` case splits in about 55 lines. The Lean
    proof applies the module's private walk lemma `tokensAux_spec` and the
    private `TOKENS`-shaped specification lemmas. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "TOKENS_eq_tokens_aux"]
theorem tokensAux_explode_TOKENS (P : HolChar → Bool) (ls : MlString) (ss : List HolChar)
    (n len : Nat) (h : n + len = (explode ls).length) :
    (tokensAux P ls ss n len).map explode =
      match ss with
      | [] => tokensHOL P ((explode ls).drop n)
      | hd :: tl =>
        if len ≠ 0 ∧ !(P (holEl n (explode ls))) then
          ((hd :: tl).reverse ++ holHd (tokensHOL P ((explode ls).drop n))) ::
            (tokensHOL P ((explode ls).drop n)).tail
        else if len ≠ 0 then
          (hd :: tl).reverse :: tokensHOL P ((explode ls).drop n)
        else [(hd :: tl).reverse] := by
  rw [tokensAux_spec P ls ss len n h, tokensAuxSpec_eq_HOL]
  exact tokensAuxSpecHOL_drop P ls n len h ss

/-- Original `TOKENS_eq_tokens`: tokenising a string and exploding the tokens
    equals HOL's `TOKENS` of its character list. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "TOKENS_eq_tokens"]
theorem tokens_explode_TOKENS (P : HolChar → Bool) (ls : MlString) :
    (tokens P ls).map explode = tokensHOL P (explode ls) := by
  unfold tokens
  rw [tokensAux_spec P ls [] (strlen ls) 0
    (by rw [Nat.zero_add, strlen_eq_explode_length ls]), tokensAuxSpec_eq_HOL]
  simp only [tokensAuxSpecHOL, List.drop_zero]

/-- Original `TOKENS_eq_tokens_sym`: the symmetric form of
    `TOKENS_eq_tokens`, mapping `implode` back over the `TOKENS` list. HOL
    derives it from `TOKENS_eq_tokens` by `AP_TERM` on `MAP implode`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "TOKENS_eq_tokens_sym"]
theorem tokens_eq_MAP_implode_TOKENS (P : HolChar → Bool) (ls : MlString) :
    tokens P ls = (tokensHOL P (explode ls)).map implode := by
  have h := congrArg (List.map implode) (tokens_explode_TOKENS P ls)
  simp only [List.map_map, Function.comp_def] at h
  rw [show (fun s => implode (explode s)) = id from funext implode_explode, List.map_id] at h
  exact h

/-- Original `tokens_append`: a separating character splits the tokens, so
    appending its one-character string between `s1` and `s2` appends `s2`'s
    tokens. HOL derives it from `TOKENS_eq_tokens_sym` and `TOKENS_APPEND`
    through `explode`/`STRCAT` rewrites in about 10 lines. The Lean proof
    applies the same two tagged theorems plus `List.map_append`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "tokens_append"]
theorem tokens_strcat_chrToStr (P : HolChar → Bool) (s1 : MlString) (x : HolChar)
    (s2 : MlString) (hx : P x = true) :
    tokens P (strcat (strcat s1 (chrToStr x)) s2) = tokens P s1 ++ tokens P s2 := by
  have hexp : explode (strcat (strcat s1 (chrToStr x)) s2) = explode s1 ++ x :: explode s2 := by
    rw [explode_strcat, explode_strcat, explode_chrToStr, List.append_assoc,
      List.singleton_append]
  rw [tokens_eq_MAP_implode_TOKENS P (strcat (strcat s1 (chrToStr x)) s2),
    tokens_eq_MAP_implode_TOKENS P s1, tokens_eq_MAP_implode_TOKENS P s2, hexp,
    tokensHOL_append_sep P (explode s1) x (explode s2) hx, List.map_append]

end Flapjack.Basis.Pure.MlString