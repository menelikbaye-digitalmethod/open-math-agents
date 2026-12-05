import Mathlib

/-!
# Choosing a variance-minimizing proposal for repeated integrands

Source: https://mathoverflow.net/questions/356564
Credit: @pq321

Fix the outer parameter x, so each proposal is a density on the integration
space. Linear combinations of a known finite family admit reusable matrices.
For arbitrary indicator queries given through membership tests, even two
positive proposal densities on a finite probability space require linearly
many tests for exact selection in the worst case.
-/

open MeasureTheory

namespace OMA.S_mo_356564

noncomputable def centered {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p g : E → ℝ) (x : E) : ℝ :=
  g x - (p x / ∫ z, p z ∂μ) * ∫ z, g z ∂μ

noncomputable def score {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (p g r : E → ℝ) : ℝ := ∫ x, (centered μ p g x)^2 / r x ∂μ

/-- The two halves of the finite uniform integration space have m atoms each. -/
noncomputable def density (i side : Bool) : ℝ := if i = side then 3/2 else 1/2

noncomputable def average {m : ℕ} (f : Bool × Fin m → ℝ) : ℝ :=
  ((∑ j, f (false,j)) + ∑ j, f (true,j)) / (2*m)

noncomputable def singletonScore {m : ℕ} (u : Bool × Fin m) (i : Bool) : ℝ :=
  let g := fun v : Bool × Fin m ↦ if u = v then (1:ℝ) else 0
  average (fun v ↦ (g v - average g)^2 / density i v.1)

theorem main :
    (∀ {E : Type*} [MeasurableSpace E] (μ : Measure E) {d : ℕ}
      (p r : E → ℝ) (φ : Fin d → E → ℝ) (θ : Fin d → ℝ)
      (_hp : Integrable p μ) (_hc : 0 < ∫ z, p z ∂μ) (_hr : ∀ᵐ z ∂μ, 0 < r z)
      (_hφ : ∀ j, Integrable (φ j) μ)
      (_hQ : ∀ j k, Integrable (fun z ↦ centered μ p (φ j) z * centered μ p (φ k) z / r z) μ),
      score μ p (fun z ↦ ∑ j, θ j * φ j z) r =
        ∑ j, ∑ k, (θ j * θ k) *
          ∫ z, centered μ p (φ j) z * centered μ p (φ k) z / r z ∂μ) ∧
    (∀ (m : ℕ) (_hm : 2 ≤ m),
      (∀ i, @average m (fun v ↦ density i v.1) = 1) ∧
      ∀ Q : Finset (Bool × Fin m), Q.card < m →
        ∃ u v : Bool × Fin m, u ∉ Q ∧ v ∉ Q ∧
          singletonScore u false < singletonScore u true ∧
          singletonScore v true < singletonScore v false) := by
  sorry

end OMA.S_mo_356564
