import Mathlib

namespace OMA.S_mo_233082

/-- Spectral scalar giving a minimizing positive definite matrix. -/
noncomputable def best (d : ℝ) : ℝ :=
  if 4 * d ≤ 1 then (1 + Real.sqrt (1 - 4 * d)) / 2 else Real.sqrt d

/-- Squared Frobenius norm of the residual in a fixed similarity basis.
For invertible T its square root is a norm of the original residual. -/
noncomputable def loss {n : ℕ} (A B C T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let E := T⁻¹ * (A * B + B⁻¹ * C - 1) * T
  ∑ i, ∑ j, (E i j) ^ 2

/-- For every pair of real symmetric positive definite inputs, construct a
minimizer and compute the exact minimum, including when the Riccati equation
has no exact solution. The chosen basis and norm depend only on the inputs. -/
theorem main : ∀ (n : ℕ) (A C : Matrix (Fin n) (Fin n) ℝ),
    A.PosDef → C.PosDef →
    ∃ (T : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      IsUnit T ∧ A = T * T.transpose ∧
      T.transpose * C * T = Matrix.diagonal d ∧ (∀ i, 0 < d i) ∧
      let B := T.transpose⁻¹ * Matrix.diagonal (best ∘ d) * T⁻¹
      B.PosDef ∧ loss A B C T = ∑ i, (max 0 (2 * Real.sqrt (d i) - 1)) ^ 2 ∧
      ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → loss A B C T ≤ loss A X C T := by
  sorry

end OMA.S_mo_233082
