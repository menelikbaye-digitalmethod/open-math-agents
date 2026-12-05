import Mathlib

/-! Source: https://mathoverflow.net/questions/157673 -/

namespace OMA.S_mo_157673

/-- Count the integer vectors in the specified box and value interval. -/
noncomputable def count {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (X B : ℝ) : ℕ :=
  { x : Fin n → ℤ | -(X) ≤ (MvPolynomial.eval x F : ℤ) ∧
      (MvPolynomial.eval x F : ℤ) ≤ X ∧
      (∃ i, B < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * B) }.ncard

/-- The proposed order of magnitude in X, with B fixed and constants
allowed to depend on the polynomial and on B. -/
theorem main : ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ),
    0 < n → 0 < F.totalDegree → 0 < B →
    ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
      ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X B ∧
        (count F X B : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) := by sorry

end OMA.S_mo_157673
