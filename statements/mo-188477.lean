import Mathlib

/-!
# error estimate of linear interpolation in high dimension

Source: https://mathoverflow.net/questions/188477
Credit: @marcusbuffett
-/

namespace OMA.S_mo_188477

open scoped BigOperators

open Set Finset MeasureTheory

abbrev Space (d : ℕ) := Fin d → ℝ

noncomputable def barycenter {d n : ℕ} (p : Fin n → Space d) :
    (Fin n → ℝ) →ₗ[ℝ] Space d :=
  ∑ i, (LinearMap.proj i).smulRight (p i)

/-- The convex hull, parametrized by the standard simplex. -/
def sampleHull {d n : ℕ} (p : Fin n → Space d) : Set (Space d) :=
  barycenter p '' stdSimplex ℝ (Fin n)

noncomputable def interpolant {d n : ℕ} (p : Fin n → Space d)
    (f : Space d → ℝ) (x : Space d) : ℝ :=
  sInf ((fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ''
    (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}))

noncomputable def sampleCount {d n : ℕ} (p : Fin n → Space d) (s : Set (Space d)) : ℕ := by
  classical
  exact (univ.filter fun i => p i ∈ s).card

/-- The interpolation error is controlled by the largest discrepancy at a
sample point. The geometric distribution condition is applied to convex
sets in the sampling cube. -/
theorem main : ∀ (d n : ℕ) (p : Fin n → Space d) (f g : Space d → ℝ) (c₁ c₂ B : ℝ),
    d+1 ≤ n → Function.Injective p →
    (∀ i, p i ∈ Set.Icc 0 1) →
    ConvexOn ℝ (Set.Icc 0 1) f → ConvexOn ℝ (Set.Icc 0 1) g →
    (∀ K : Set (Space d), Convex ℝ K → K ⊆ Set.Icc 0 1 → d+1 ≤ sampleCount p K →
      c₁ ≤ (n : ℝ) * volume.real K / sampleCount p K ∧
        (n : ℝ) * volume.real K / sampleCount p K ≤ c₂) →
    0 ≤ B → (∀ i, |f (p i) - g (p i)| ≤ B) →
    IntegrableOn (fun x => (interpolant p f x - interpolant p g x)^2) (sampleHull p) ∧
      (∫ x in sampleHull p, (interpolant p f x - interpolant p g x)^2) ≤ c₂ * B^2 := by
  sorry

end OMA.S_mo_188477
