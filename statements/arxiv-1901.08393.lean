import Mathlib

/-!
# Galerkin capacity error equals squared energy error

Timo Betcke, Alexander Haberl, and Dirk Praetorius, *Adaptive boundary element
methods for the computation of the electrostatic capacity on complex polyhedra*,
Proposition 4, equation (17).
https://arxiv.org/abs/1901.08393

The norm on E represents the trace-space norm on H⁻¹ᐟ²(Γ). The bilinear form
represents the single-layer pairing and is symmetric and elliptic as in equation (8).
The exact and dual-mesh Galerkin solutions satisfy equations (9) and (10) for unit
boundary data, whose load is nonzero on the discrete space by the positive cell areas.
-/

namespace OMA.S_arxiv_1901_08393

noncomputable def capacity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (load : E →ₗ[ℝ] ℝ) (density : E) : ℝ :=
  load density / (4 * Real.pi)

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (energy : LinearMap.BilinForm ℝ E) (load : E →ₗ[ℝ] ℝ)
      (trial : Submodule ℝ E) (exactDensity discreteDensity : E)
      (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
      (hsym : ∀ u v, energy u v = energy v u)
      (henergy : ∀ u, c * ‖u‖ ^ 2 ≤ energy u u ∧ energy u u ≤ C * ‖u‖ ^ 2)
      (hload : ∃ w ∈ trial, load w ≠ 0)
      (hdiscrete : discreteDensity ∈ trial)
      (hex : ∀ w, energy exactDensity w = load w)
      (hgal : ∀ w ∈ trial, energy discreteDensity w = load w),
      0 < capacity load discreteDensity ∧
      capacity load discreteDensity ≤ capacity load exactDensity ∧
      4 * Real.pi * (capacity load exactDensity - capacity load discreteDensity) =
        energy (exactDensity - discreteDensity) (exactDensity - discreteDensity) ∧
      c * ‖exactDensity - discreteDensity‖ ^ 2 ≤
        energy (exactDensity - discreteDensity) (exactDensity - discreteDensity) ∧
      energy (exactDensity - discreteDensity) (exactDensity - discreteDensity) ≤
        C * ‖exactDensity - discreteDensity‖ ^ 2 := by
  sorry

end OMA.S_arxiv_1901_08393
