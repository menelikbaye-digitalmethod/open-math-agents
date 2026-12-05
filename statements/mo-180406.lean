import Mathlib

/-!
# Frobenius norm bounds for a rectangular matrix product

Source: https://mathoverflow.net/questions/180406
Credit: @marcusbuffett

For a full-row-rank S, its canonical right inverse R gives the positive
lower coefficient 1/‖R‖. Both coefficients depend only on S, so the
same inequality holds for every tall full-column-rank A. Nonnegativity
of S is entrywise as clarified by the question's author.
-/

namespace OMA.S_mo_180406

open Matrix
open scoped Matrix.Norms.Frobenius

theorem main : ∀ (n k : ℕ) (S : Matrix (Fin n) (Fin k) ℝ),
    0 < n → n < k → S.rank = n → (∀ i j, 0 ≤ S i j) →
    let R := S.transpose * (S * S.transpose)⁻¹
    0 < ‖R‖⁻¹ ∧ ∀ (m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      n < m → A.rank = n → ‖R‖⁻¹ * ‖A‖ ≤ ‖A * S‖ ∧ ‖A * S‖ ≤ ‖S‖ * ‖A‖ := by sorry

end OMA.S_mo_180406
