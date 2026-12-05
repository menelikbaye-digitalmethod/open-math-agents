import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

/-!
# Brownian time inversion for a linearly growing forbidden ball

Source: https://mathoverflow.net/questions/481049

The time-inverted process has the Brownian covariance. The original
pathwise growth constraint becomes avoidance of a fixed ball. The
unconditional Gaussian endpoint tilted by the exterior harmonic
survival function gives a Gamma tail with shape lower by one.
-/

namespace OMA.S_mo_481049

noncomputable def tiltedKernel (k a u : ℝ) : ℝ :=
  (1-(a/u)^k)*exp (-u)*u^k

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (B : ℝ → Ω → ℝ) (s t : ℝ), 0 < s → 0 < t →
      cov[B s⁻¹, B t⁻¹; μ] = min s⁻¹ t⁻¹ →
      cov[fun ω => s*B s⁻¹ ω, fun ω => t*B t⁻¹ ω; μ] = min s t) ∧
    (∀ (W : ℝ → ℝ) (T rate : ℝ), 0 < T →
      ((∀ s : ℝ, 0 < s → s ≤ T → rate*s ≤ W s) ↔
        ∀ t : ℝ, T⁻¹ ≤ t → rate ≤ t*W t⁻¹)) ∧
    (∀ k a : ℝ, 0 < k → 0 < a →
      (∫ u in Ioi a, tiltedKernel k a u) / Gamma (k+1) =
        (∫ u in Ioi a, exp (-u)*u^(k-1)) / Gamma k) := by
  sorry

end OMA.S_mo_481049
