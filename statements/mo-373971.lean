import Mathlib

/-!
# Uniform Frobenius bounds for the pseudoinverse

Source: https://mathoverflow.net/questions/373971
Credit: @marcusbuffett

The bound is allowed to depend on the dimensions and on the distance bound δ. Both Gram matrices are required to be invertible, as needed for the displayed full-row-rank pseudoinverse formula.
-/

namespace OMA.S_mo_373971

noncomputable def frob {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (A i j)^2)

noncomputable def pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :=
  A.transpose * (A * A.transpose)⁻¹

theorem main : ∀ (m n : ℕ), m < n → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ A B : Matrix (Fin m) (Fin n) ℝ,
      (A * A.transpose).det ≠ 0 → (B * B.transpose).det ≠ 0 →
      frob (A - B) ≤ δ → frob (pinv A - pinv B) ≤ C := by sorry

end OMA.S_mo_373971
