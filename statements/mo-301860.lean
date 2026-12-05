import Mathlib

/-!
# Real-rooted polynomials with coefficient constraints

Source: https://mathoverflow.net/questions/301860 (KDD)
Credit: @flash631

The coefficients are strictly positive. Splitting over `ℝ` means that all the roots, counted
with multiplicity, are real.
-/

namespace OMA.S_mo_301860

theorem main :
    ∀ n : ℕ, 0 < n → ∃ P : Polynomial ℝ,
      P.natDegree = 2 * n - 1 ∧
      (∀ j : ℕ, j < 2 * n → 0 < P.coeff j) ∧
      (∀ k : ℕ, k < n →
        P.coeff (2 * k) + P.coeff (2 * k + 1) =
          (Nat.choose (3 * n - 1) (3 * k) : ℝ) +
            (Nat.choose (3 * n - 1) (3 * k + 1) : ℝ) +
            (Nat.choose (3 * n - 1) (3 * k + 2) : ℝ)) ∧
      P.Splits := by
  sorry

end OMA.S_mo_301860
