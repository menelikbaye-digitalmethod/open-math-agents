import Mathlib

/-! # Divergence Theorem for Distributions
Source: https://mathoverflow.net/questions/231742

We test the proposed distributionally continuous sharp-boundary flux in dimension one,
with ambient open set ℝ and smooth compact domain [0,1]. Its restriction to smooth
fields must preserve convergence to zero in distributions, as expressed below.
-/
namespace OMA.S_mo_231742
open Filter MeasureTheory
open scoped Topology ContDiff

theorem main : ∀ F : ℕ → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (F k)) →
    (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun k => ∫ x, F k x * φ x) atTop (𝓝 0)) →
    Tendsto (fun k => F k 1 - F k 0) atTop (𝓝 0) := by sorry
end OMA.S_mo_231742
