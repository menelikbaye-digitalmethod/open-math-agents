import Mathlib

/-!
# A dimension-independent approximation for weighted Gaussian shares

Source: https://mathoverflow.net/questions/474696

For independent standard real Gaussian coordinates, the expected share of a
nonnegative weight in the weighted sum of their squares admits a finite
approximation using only products, square roots, and addition. For a positive
weight pᵢ, it suffices to use dyadic points up to the first power of two
that reaches 1/pᵢ. The two multiplicative constants do not depend on
the weights or the dimension. A zero weight gives a zero share.
-/

namespace OMA.S_mo_474696

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def share {n : ℕ} (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∫ x : Fin n → ℝ, p i * (x i)^2 / (∑ j, p j * (x j)^2)
    ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def kernel {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  (1 + 2 * p i * t)⁻¹ * ∏ j, (Real.sqrt (1 + 2 * p j * t))⁻¹

noncomputable def approximate {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (K : ℕ) : ℝ :=
  p i * ∑ k ∈ Finset.range (K+1), (2:ℝ)^k * kernel p i ((2:ℝ)^k)

theorem main :
    ∀ (n : ℕ) (p : Fin n → ℝ) (i : Fin n), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
      (p i = 0 → share p i = 0) ∧
      (0 < p i → ∃ K : ℕ, 1 ≤ p i * (2:ℝ)^K) ∧
      ∀ K : ℕ, 1 ≤ p i * (2:ℝ)^K →
        approximate p i K / 2 ≤ share p i ∧
        share p i ≤ (Real.exp 3 + 7) * approximate p i K := by
  sorry

end OMA.S_mo_474696
