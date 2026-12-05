import Mathlib

/-!
# Almost-everywhere initial convergence of heat kernels

Source: https://mathoverflow.net/questions/206067
Credit: @romechenko

The standard heat-kernel criterion uses a Gaussian upper bound and
convergence of the kernel mass to one at interior points. The latter
allows the loss of mass at a Dirichlet boundary. Under these hypotheses
the kernels form an approximate identity at Lebesgue points, which
gives the requested almost-everywhere convergence for square-integrable
initial data. The criterion applies to the Dirichlet and Neumann
kernels with the stated bounds.
-/

namespace OMA.S_mo_206067

open Filter MeasureTheory
open scoped Topology

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main :
    ∀ (d : ℕ) (Ω : Set (Point d)), 0 < d → IsOpen Ω → Bornology.IsBounded Ω →
      let μ := volume.restrict Ω
      ∀ (K : ℝ → Point d → Point d → ℝ) (C c : ℝ), 0 < C → 0 < c →
        (∀ t x, 0 < t → x ∈ Ω → Measurable (K t x)) →
        (∀ t x y, 0 < t → t ≤ 1 → x ∈ Ω → y ∈ Ω →
          0 ≤ K t x y ∧
          K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (c * t))) →
        (∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 1)) →
        ∀ f : Point d → ℝ, MemLp f 2 μ →
          ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y * f y ∂μ)
            (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  sorry

end OMA.S_mo_206067
