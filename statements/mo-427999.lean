import Mathlib

/-!
# Visiting zero-sum triples in a vector space

Source: https://mathoverflow.net/questions/427999 (asked by Seva)

Question: is it true that for any set `A ⊂ 𝔽₅ⁿ` satisfying `A ∩ (-A) = ∅`, there is a subset
`A' ⊆ A` such that any triple `(a, b, c) ∈ A × A × A` with `a + b + c = 0` has exactly one or
two of its components lying in `A'`? That is, no zero-sum triple has all of its components in
`A'`, and no zero-sum triple is completely avoided by `A'`.

Formalization notes:
* `𝔽₅ⁿ` is modelled as `Fin n → ZMod 5`; `A` is a finite set (every subset of `𝔽₅ⁿ` is finite).
* `A ∩ (-A) = ∅` is written as `∀ a ∈ A, -a ∉ A`.
* Triples range over all of `A × A × A` (components need not be distinct), as in the question.
* `main` is the affirmative answer, quantified over all `n`.
-/

namespace OMA.S_mo_427999

/-- For every `n` and every `A ⊆ 𝔽₅ⁿ` with `A ∩ (-A) = ∅` there is `A' ⊆ A` meeting every
zero-sum triple of `A` in exactly one or two components. -/
theorem main : ∀ n : ℕ, ∀ A : Finset (Fin n → ZMod 5), (∀ a ∈ A, -a ∉ A) →
    ∃ A' ⊆ A, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 →
      (a ∈ A' ∨ b ∈ A' ∨ c ∈ A') ∧ ¬ (a ∈ A' ∧ b ∈ A' ∧ c ∈ A') := by
  sorry

end OMA.S_mo_427999
