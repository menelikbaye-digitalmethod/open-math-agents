import Mathlib

namespace OMA.S_arxiv_2408_03836

open Polynomial

private noncomputable def radicandPolynomial (p r : ℕ) : ℚ[X] :=
  X ^ 2 - C ((p ^ (2 * r) + 1 : ℕ) : ℚ)

/-- Qi and Stokes, arXiv:2408.03836, the infinitude conjecture following
Theorem 1.2 (https://arxiv.org/html/2408.03836).
For a fixed odd non-Wieferich prime, infinitely many exponents yield a
real quadratic field of class number prime to that prime. The field is
represented by adjoining a root of the defining quadratic polynomial. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 ≤ p → ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1) →
      Set.Infinite {r : ℕ | 2 ≤ r ∧
        ∃ h : Irreducible (radicandPolynomial p r),
          letI : Fact (Irreducible (radicandPolynomial p r)) := ⟨h⟩
          ¬ p ∣ NumberField.classNumber (AdjoinRoot (radicandPolynomial p r))} := by
  sorry

end OMA.S_arxiv_2408_03836
