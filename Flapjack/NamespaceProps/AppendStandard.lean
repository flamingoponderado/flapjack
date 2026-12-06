module

public import Flapjack.NamespaceProps.Append

@[expose] public section

/-! A copy of `nsAll2_nsAppend` usable from modules whose `nsAll2` terms carry
the standard `DecidableEq` instances. `NamespaceProps.Append` declares
`nsAll2NsAppend` after a `local instance` that supplies classical `DecidableEq`,
so that theorem's instance arguments are classical and cannot be applied to
hypotheses elaborated with `instDecidableEqMlString` — the terms are equal
(`DecidableEq` is a subsingleton) but not definitionally equal, and neither `rw`
nor `convert` bridges them. The three facts the append proof needs
(`nsAll2Domains` there is private) are re-derived here as untagged
infrastructure. -/
namespace Flapjack.NamespaceHOL

/-- Related namespaces have the same lookup and module domains (untagged copy of
    the private helper in `NamespaceProps.Append`). -/
private theorem nsAll2DomainsStd {M N V W : Type} [DecidableEq M] [DecidableEq N]
    (R : Ident M N → V → W → Prop) (a : Namespace M N V) (b : Namespace M N W)
    (h : nsAll2 R a b) : nsDom a = nsDom b ∧ nsDomMod a = nsDomMod b := by
  constructor
  · funext id
    apply propext
    constructor
    · rintro ⟨v, found⟩
      obtain ⟨w, result, _⟩ := h.1.1 id v found
      exact ⟨w, result⟩
    · rintro ⟨w, found⟩
      obtain ⟨v, result, _⟩ := h.2.1 id w found
      exact ⟨v, result⟩
  · funext path
    apply propext
    constructor
    · rintro ⟨v, found⟩
      cases result : nsLookupMod b path with
      | none =>
        rw [h.1.2 path result] at found
        contradiction
      | some w => exact ⟨w, result⟩
    · rintro ⟨w, found⟩
      cases result : nsLookupMod a path with
      | none =>
        rw [h.2.2 path result] at found
        contradiction
      | some v => exact ⟨v, result⟩

/-- Flapjack infrastructure: `nsAll2_nsAppend` with the standard `DecidableEq`
    instances, so it applies to hypotheses whose `nsAll2` was elaborated outside
    `NamespaceProps.Append`. -/
theorem nsAll2NsAppendStd {M N V W : Type} [DecidableEq M] [DecidableEq N]
    (R : Ident M N → V → W → Prop) (a a' : Namespace M N V) (b b' : Namespace M N W) :
    nsAll2 R a b ∧ nsAll2 R a' b' → nsAll2 R (nsAppend a a') (nsAppend b b') := by
  rintro ⟨left, right⟩
  obtain ⟨domainLeft, modulesLeft⟩ := nsAll2DomainsStd R a b left
  obtain ⟨domainRight, modulesRight⟩ := nsAll2DomainsStd R a' b' right
  have appendDomains :=
    nsDom_nsAppend_equal a a' b b' ⟨domainLeft, domainRight, modulesLeft, modulesRight⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro id value found
    exact nsLookup_append_transfer b b' a a' domainLeft.symm modulesLeft.symm id value (R id)
      (left.1.1 id) (right.1.1 id) found
  · intro path absent
    have same := congrFun appendDomains.2 path
    change (∃ v, nsLookupMod (nsAppend a a') path = some v) =
      (∃ v, nsLookupMod (nsAppend b b') path = some v) at same
    cases h : nsLookupMod (nsAppend a a') path with
    | none => rfl
    | some v => simp_all
  · intro id value found
    exact nsLookup_append_transfer a a' b b' domainLeft modulesLeft id value (fun w v => R id v w)
      (left.2.1 id) (right.2.1 id) found
  · intro path absent
    have same := congrFun appendDomains.2 path
    change (∃ v, nsLookupMod (nsAppend a a') path = some v) =
      (∃ v, nsLookupMod (nsAppend b b') path = some v) at same
    cases h : nsLookupMod (nsAppend b b') path with
    | none => rfl
    | some v => simp_all

end Flapjack.NamespaceHOL
