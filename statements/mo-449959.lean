import Mathlib

/-!
# Which monomials are leadable?

Source: https://mathoverflow.net/questions/449959 (asked by Pete L. Clark)

Let `k` be a field and `f ∈ k[t_1, ..., t_N]` a nonzero polynomial. A monomial
`m_a = t_1^{a_1} ⋯ t_N^{a_N}` appearing in `f` is called leadable if it is the leading monomial
of `f` with respect to some monomial order. An obvious necessary condition is that no other
monomial `m_b` of `f` satisfies `a ≤ b` componentwise. The question records the guess that this
condition is also sufficient: if `a` is a maximal element of the support of `f` for the
componentwise order, then `m_a` is the leading monomial of `f` for some monomial order.

Formalization notes:
* Polynomials are `MvPolynomial (Fin N) k`, exponent vectors are `Fin N →₀ ℕ` with the
  componentwise order, and monomial orders are Mathlib's `MonomialOrder (Fin N)`; the leading
  exponent of `f` for the order `m` is `m.degree f`.
* `main` is the guessed converse, for every field `k` and every `N`.
-/

namespace OMA.S_mo_449959

/-- If `a` is a componentwise-maximal exponent in the support of `f`, then `t^a` is the leading
monomial of `f` for some monomial order. -/
theorem main : ∀ (k : Type) [Field k] (N : ℕ) (f : MvPolynomial (Fin N) k) (a : Fin N →₀ ℕ),
    a ∈ f.support → (∀ b ∈ f.support, a ≤ b → b = a) →
      ∃ m : MonomialOrder (Fin N), m.degree f = a := by
  sorry

end OMA.S_mo_449959
