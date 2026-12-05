import Mathlib

/-! Source: https://mathoverflow.net/questions/335769 -/

namespace OMA.S_mo_335769

open Matrix Polynomial

/-- The determinant defining the non-backtracking spectrum in the reciprocal parameter. -/
noncomputable def full {m : ℕ} (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) : ℝ[X] :=
  ((1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ[X]) - (X : ℝ[X]) • B.map (C : ℝ →+* ℝ[X])).det

/-- The smaller determinant from the Ihara–Bass formula. -/
noncomputable def reduced {n : ℕ} (A D : Matrix (Fin n) (Fin n) ℝ) : ℝ[X] :=
  ((1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A.map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) ^ 2 • (D.map (C : ℝ →+* ℝ[X]) - 1)).det

/-- Given the Ihara–Bass polynomial identity with denominators cleared, recover
the multiplicity at either exceptional point, which equals the eigenvalue
multiplicity there since reciprocal substitution fixes both points. -/
theorem main : ∀ (n m : ℕ) (A D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ),
    (1 - X ^ 2) ^ n * full B = (1 - X ^ 2) ^ m * reduced A D →
    ∀ u : ℝ, u = 1 ∨ u = -1 →
      n + rootMultiplicity u (full B) = m + rootMultiplicity u (reduced A D) := by sorry

end OMA.S_mo_335769
