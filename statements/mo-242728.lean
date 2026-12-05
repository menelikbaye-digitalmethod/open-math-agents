import Mathlib

/-!
# Quantitative concentration of the optimizer with finitely supported observations

Source: https://mathoverflow.net/questions/242728/characterizing-the-optimimum-over-the-space-of-probability-measures
Credit: @parton69

For an observation at `x_i` with mass `p_i`, normalize the utility
by its diagonal value and put `D i y = U(x_i,x_i) - U(x_i,y)`.
The diagonal values add the same constant to every objective. The
normalized kernel has integral `likelihood D i α μ` against the proposed
measure `μ`. At the competitor placing mass `p_i` on each observation,
this integral is at least `p_i`.

Let `s i` be disjoint neighborhoods of the observations. Strict concavity
with a unique maximum implies that, for finitely many observations,
the costs are uniformly bounded below by some `κ > 0` off the respective
neighborhoods. The theorem quantifies concentration in those
neighborhoods for every measure whose objective reaches the baseline
`∑ i, p_i * log p_i`. In particular it applies to any maximizer. The
lower bounds and disjointness force the masses to converge to the
observed weights, and hence force weak convergence to the observation
measure as the inverse temperature goes to infinity.
-/

namespace OMA.S_mo_242728

open MeasureTheory

noncomputable def likelihood {n : ℕ} (D : Fin n → ℝ → ℝ) (i : Fin n)
    (α : ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ y, Real.exp (-α * D i y) ∂μ

theorem main : ∀ (n : ℕ) (D : Fin n → ℝ → ℝ) (p : Fin n → ℝ)
    (s : Fin n → Set ℝ) (α κ : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
    0 < α → 0 < κ → (∀ i, Continuous (D i)) → (∀ i y, 0 ≤ D i y) →
    (∀ i y, y ∉ s i → κ ≤ D i y) →
    (∀ i, MeasurableSet (s i)) → Pairwise (fun i j => Disjoint (s i) (s j)) →
    (∀ i, 0 < p i) → (∑ i, p i) = 1 →
    (∑ i, p i * Real.log (p i)) ≤ (∑ i, p i * Real.log (likelihood D i α μ)) →
    ∀ i, p i - 2 * Real.sqrt ((n : ℝ) * Real.exp (-α * κ)) -
      Real.exp (-α * κ) ≤ (μ (s i)).toReal := by
  sorry

end OMA.S_mo_242728
