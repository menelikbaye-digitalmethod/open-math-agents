import Mathlib

/-!
# Largest subset of the sphere without orthogonal pairs (Witsenhausen's problem)

Source: https://mathoverflow.net/questions/78486
Credit: @petepp2

What is the largest region `R` of a sphere such that no two vectors of `R` are orthogonal? The
poser guesses that, up to rotation, it is the union of two opposite caps of angular radius `45°`.
(This is Witsenhausen's problem.)

We state the guess for spheres `Sᵏ ⊆ ℝᵏ⁺¹`, `k ≥ 2`, with the surface measure `σ` induced by
Lebesgue measure: every measurable `A ⊆ Sᵏ` containing no orthogonal pair has
`σ(A) ≤ σ(D)`, where `D = {x ∈ Sᵏ : x₀² > 1/2}` is the double cap of angular radius `45°` around
`±e₀` (which itself contains no orthogonal pair).
-/

namespace OMA.S_mo_78486

/-- Surface measure on the unit sphere of `ℝᵏ⁺¹`. -/
noncomputable def σ (k : ℕ) : MeasureTheory.Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere

/-- The double cap of angular radius `45°` around `±e₀`. -/
def doubleCap (k : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  {x | 1 / 2 < ((x : EuclideanSpace ℝ (Fin (k + 1))) 0) ^ 2}

/-- MathOverflow 78486: no measurable subset of `Sᵏ` (`k ≥ 2`) without orthogonal pairs is larger
than the double cap of angular radius `45°`. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    ∀ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1), MeasurableSet A →
      (∀ x ∈ A, ∀ y ∈ A, ∑ i, (x : EuclideanSpace ℝ (Fin (k + 1))) i *
        (y : EuclideanSpace ℝ (Fin (k + 1))) i ≠ 0) →
      σ k A ≤ σ k (doubleCap k) := by
  sorry

end OMA.S_mo_78486
