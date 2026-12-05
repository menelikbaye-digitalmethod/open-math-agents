import Mathlib

/-!
# A348889: Numbers m such that there exists at least one integer k < m where m^2 + 2 and k^2 + 2 have the same prime factors.

Source: https://oeis.org/A348889
Credit: @Aryan-Poonacha

Formalized claim (comment on the OEIS page): if we consider the pairs (m, k), k is not
unique. That is, some m has two different integers k < m such that k^2 + 2 has the same
prime factors as m^2 + 2.

Reading: k ranges over positive integers, as in the pairs listed on the page, such as
(5, 1). The comparison with the m^2 + 1 problem (A282092) is not part of the claim.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a348889

/-- There is an m with two distinct positive k₁, k₂ < m such that k₁^2 + 2 and k₂^2 + 2
each have the same set of prime factors as m^2 + 2. -/
theorem main : ∃ m k₁ k₂ : ℕ, 1 ≤ k₁ ∧ 1 ≤ k₂ ∧ k₁ < m ∧ k₂ < m ∧ k₁ ≠ k₂ ∧
    (k₁ ^ 2 + 2).primeFactors = (m ^ 2 + 2).primeFactors ∧
    (k₂ ^ 2 + 2).primeFactors = (m ^ 2 + 2).primeFactors := by
  sorry

end OMA.S_oeis_a348889
