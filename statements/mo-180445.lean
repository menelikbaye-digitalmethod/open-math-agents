import Mathlib

/-!
# Concentration of a weighted random chirp

Source: https://mathoverflow.net/questions/180445
Credit: @flash631

The vector in each dimension is fixed before the uniform draw of `u`. The proposed
decay estimate is read asymptotically in the dimension. Its exponents and starting
dimension may depend on the chosen deterministic family. Lebesgue measure of a
subset of `[0,1]` is its probability under the uniform distribution on this interval.
-/

namespace OMA.S_mo_180445

open MeasureTheory

/-- The weighted quadratic exponential sum at phase parameter `u`. -/
noncomputable def chirp {n : ℕ} (x : Fin n → ℂ) (u : ℝ) : ℂ :=
  ∑ k : Fin n, x k * Complex.exp (((2 * Real.pi * u * (k.val : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I)

theorem main :
    ∀ x : (n : ℕ) → Fin n → ℂ,
      (∀ n, 0 < n → ∑ k : Fin n, ‖x n k‖ ^ 2 = 1) →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ N : ℕ, ∀ n ≥ N,
        volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
          (Real.log (n : ℝ)) ^ α ≤ ‖chirp (x n) u‖} ≤
            ENNReal.ofReal (((n : ℝ) ^ β)⁻¹) := by
  sorry

end OMA.S_mo_180445
