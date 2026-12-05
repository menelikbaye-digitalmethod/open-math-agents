import Mathlib

/-!
# Polynomial height for rank-one integer matrix combinations

Source: https://mathoverflow.net/questions/206492
Credit: @romechenko

The input size parameter bounds the absolute values of the matrix entries.
The polynomial is uniform over all input matrices of fixed dimensions
and over all coefficient bounds. Its constant and exponent may depend
on the number of matrices and their dimensions.
-/

namespace OMA.S_mo_206492

open scoped BigOperators

def combination {k rows cols : ℕ}
    (M : Fin k → Matrix (Fin rows) (Fin cols) ℤ) (coeff : Fin k → ℤ) :
    Matrix (Fin rows) (Fin cols) ℚ :=
  fun i j => ∑ s, (coeff s : ℚ) * (M s i j : ℚ)

theorem main :
    ∀ k rows cols : ℕ, ∃ C d : ℕ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N →
        ∀ M : Fin k → Matrix (Fin rows) (Fin cols) ℤ,
          (∀ s i j, (M s i j).natAbs < N) →
          (∃ coeff : Fin k → ℤ, (combination M coeff).rank = 1) →
          ∃ coeff : Fin k → ℤ, (combination M coeff).rank = 1 ∧
            ∀ s, (coeff s).natAbs ≤ C * N ^ d := by
  sorry

end OMA.S_mo_206492
