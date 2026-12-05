import Mathlib

namespace OMA.S_mo_137320

/-- Without symmetry, even in degree two, testing all nonnegative vectors
with fewer than `n` distinct coordinates can miss a negative value. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ p : MvPolynomial (Fin n) ℝ,
      p.totalDegree = 2 ∧ ¬ p.IsSymmetric ∧
      (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
        (Finset.univ.image x).card < n → 0 ≤ MvPolynomial.eval x p) ∧
      (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ MvPolynomial.eval x p < 0) := by
  sorry

end OMA.S_mo_137320
