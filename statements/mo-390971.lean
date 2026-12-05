import Mathlib

/-!
# Positivity of the largest Lyapunov exponent

Source: https://mathoverflow.net/questions/390971
Credit: @KKKkr-coder

Represent the irrational rotation by a real lift of its angle. The matrices
are periodic with period one, so the integral over the circle with normalized
Haar measure is the interval integral over `[0, 1]`. Use the Euclidean operator
norm on the real two-by-two matrices.
-/

open Filter
open scoped Matrix.Norms.L2Operator Topology

namespace OMA.S_mo_390971

noncomputable def cocycleMatrix (coupling x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let c := Real.cos (2 * Real.pi * x)
  !![1 / coupling ^ 2 - 2 * c - 1, 2 * coupling * c - 1 / coupling;
     1 / coupling, -1]

noncomputable def cocycleProduct (angle coupling x : ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => cocycleMatrix coupling (x + (n : ℝ) * angle) *
      cocycleProduct angle coupling x n

noncomputable def meanLogNorm (angle coupling : ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * (∫ x in (0 : ℝ)..1, Real.log ‖cocycleProduct angle coupling x n‖)

/-- For each irrational rotation, the limiting exponent is positive at every
sufficiently large positive coupling. -/
theorem main : ∀ angle : ℝ, Irrational angle →
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ coupling > threshold,
      ∃ exponent : ℝ, 0 < exponent ∧
        Tendsto (meanLogNorm angle coupling) atTop (𝓝 exponent) := by
  sorry

end OMA.S_mo_390971
