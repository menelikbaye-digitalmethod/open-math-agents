import Mathlib

namespace OMA.S_arxiv_2407_06929

open scoped ENNReal Real

/-- The parabolic distance `d(z₁, z₂) = |Re (z₁ - z₂)| + α |Im (z₁ - z₂)|²` of the paper,
with `α = (2 π² - 3) / (12 π)`. -/
noncomputable def pd (z₁ z₂ : ℂ) : ℝ :=
  |(z₁ - z₂).re| + (2 * Real.pi ^ 2 - 3) / (12 * Real.pi) * |(z₁ - z₂).im| ^ 2

/-- The operator norm of a complex `m × m` matrix acting on `ℂ^m` equipped with the `p`-norm. -/
noncomputable def opNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv p ℂ (Fin m → ℂ)).symm.toLinearMap ∘ₗ Matrix.toLin' M ∘ₗ
      (WithLp.linearEquiv p ℂ (Fin m → ℂ)).toLinearMap)‖

/-- Rotem and Runborg, "Convergence of the Semi-Discrete WaveHoltz Iteration" (arXiv:2407.06929),
Theorem 1.  There is a universal constant `δ ∈ (0,1)` such that the following holds for every
diagonalizable `A = R Λ R⁻¹` (`R` invertible, `Λ` diagonal) satisfying (A1) all eigenvalues
`λ_j` have non-positive real part and (A2) no eigenvalue equals `± i ω`.
Let `ŵ*` solve the discrete Helmholtz equation `i ω ŵ = A ŵ - F` and let `ŵ⁽ⁿ⁾` be the WaveHoltz
iterates: `ŵ⁽ⁿ⁺¹⁾ = (2/T) ∫₀ᵀ (cos (ω t) - 1/4) wₙ(t) dt`, `T = 2π/ω`, where `wₙ` solves the
semi-discrete wave equation `w' = A w - F e^{i ω t}` with `wₙ(0) = ŵ⁽ⁿ⁾`.  Put
`ε = min_j min {d(λ_j/ω, i), d(λ_j/ω, -i)}`.  Then `ŵ⁽ⁿ⁾ → ŵ*` with a rate `r ∈ (0,1)`,
`r ≤ max {1 - ε, 1 - δ}`, and for every `p`-norm (`1 ≤ p ≤ ∞`) and all `n`:
`‖R⁻¹(ŵ⁽ⁿ⁺¹⁾ - ŵ*)‖ ≤ r ‖R⁻¹(ŵ⁽ⁿ⁾ - ŵ*)‖` (19) and
`‖ŵ⁽ⁿ⁾ - ŵ*‖ ≤ κ(R) rⁿ ‖ŵ⁽⁰⁾ - ŵ*‖` (20), where `κ(R) = ‖R‖ ‖R⁻¹‖`. -/
theorem main : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    ∀ (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) (Λ : Fin m → ℂ) (F : Fin m → ℂ) (ω : ℝ),
      0 < ω → IsUnit R →
      (∀ j, (Λ j).re ≤ 0) →
      (∀ j, Λ j ≠ Complex.I * (ω : ℂ) ∧ Λ j ≠ -(Complex.I * (ω : ℂ))) →
      ∀ (wstar : Fin m → ℂ),
        (Complex.I * (ω : ℂ)) • wstar = (R * Matrix.diagonal Λ * R⁻¹).mulVec wstar - F →
      ∀ (W : ℕ → ℝ → Fin m → ℂ) (what : ℕ → Fin m → ℂ),
        (∀ n, W n 0 = what n) →
        (∀ n t, HasDerivAt (W n)
          ((R * Matrix.diagonal Λ * R⁻¹).mulVec (W n t) - Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) • F) t) →
        (∀ n, what (n + 1) = ((2 : ℝ) / (2 * π / ω) : ℝ) •
          ∫ t in (0 : ℝ)..(2 * π / ω), (Real.cos (ω * t) - 1 / 4 : ℝ) • W n t) →
        ∃ r : ℝ, 0 < r ∧ r < 1 ∧
          r ≤ max (1 - ⨅ j, min (pd (Λ j / ω) Complex.I) (pd (Λ j / ω) (-Complex.I)))
            (1 - δ) ∧
          Filter.Tendsto what Filter.atTop (nhds wstar) ∧
          ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
            (∀ n, ‖WithLp.toLp p (R⁻¹.mulVec (what (n + 1) - wstar))‖ ≤
              r * ‖WithLp.toLp p (R⁻¹.mulVec (what n - wstar))‖) ∧
            (∀ n, ‖WithLp.toLp p (what n - wstar)‖ ≤
              opNorm p R * opNorm p R⁻¹ * r ^ n * ‖WithLp.toLp p (what 0 - wstar)‖) := by
  sorry

end OMA.S_arxiv_2407_06929
