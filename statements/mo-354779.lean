import Mathlib

/-! Source: https://mathoverflow.net/questions/354779 -/

namespace OMA.S_mo_354779

/-- Off-diagonal terms shared by the sign-dependent form and its lift. -/
noncomputable def offDiagonal {n : ℕ} (c : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), c i j * x i * x j

/-- Nonnegativity of the sign-dependent quadratic form is equivalent to
copositivity of one explicit quadratic form on twice as many variables. -/
theorem main :
    ∀ (n : ℕ) (aPlus aMinus : Fin n → ℝ) (c : Fin n → Fin n → ℝ),
      (∀ i, 0 < aPlus i ∧ 0 < aMinus i) →
      ((∀ x : Fin n → ℝ, 0 ≤ offDiagonal c x +
        ∑ i, (if 0 ≤ x i then aPlus i else aMinus i) * (x i) ^ 2) ↔
      (∀ u v : Fin n → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
        0 ≤ offDiagonal c (u - v) + ∑ i, (aPlus i * (u i) ^ 2 + aMinus i * (v i) ^ 2))) := by sorry

end OMA.S_mo_354779
