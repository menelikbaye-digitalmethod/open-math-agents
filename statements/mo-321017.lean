import Mathlib

/-!
# Prescribed cofactor of a convex Hessian on the boundary

Source: https://mathoverflow.net/questions/321017
Credit: @dzako

The Hessian in the source requires a scalar potential. We use the classical
interpretation in which its second derivatives extend continuously to the
boundary. On a convex domain, convexity of a C² function is equivalent to
positive semidefiniteness of its Hessian. By continuity this criterion
also holds on the closure. Boundary integrals use Euclidean surface measure.
-/

namespace OMA.S_mo_321017

open Set Filter Topology MeasureTheory Matrix
open scoped RealInnerProductSpace

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def SmoothNormal {d : ℕ} (D : Set (Space d)) (ν : Space d → Space d) : Prop :=
  ∀ x ∈ frontier D, ‖ν x‖ = 1 ∧ ∃ ρ : Space d → ℝ,
    ContDiffAt ℝ ⊤ ρ x ∧ ρ x = 0 ∧ (∀ᶠ y in 𝓝 x, y ∈ D ↔ ρ y < 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ h, fderiv ℝ ρ x h = c * ⟪ν x, h⟫

noncomputable def hessian {d : ℕ} (D : Set (Space d)) (φ : Space d → ℝ)
    (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => iteratedFDerivWithin ℝ 2 φ (closure D) x
    ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ j]

/-- Smooth balanced loads with nonnegative outward normal component. -/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (D : Set (Space d)),
      IsOpen D → D.Nonempty → Convex ℝ D → ∀ ν : Space d → Space d, SmoothNormal D ν →
      ∀ V : Space d → Space d, ContDiffOn ℝ ⊤ V (frontier D) →
      let σ := (Measure.euclideanHausdorffMeasure (d - 1) : Measure (Space d)).restrict (frontier D)
      (∀ i, Integrable (fun x => V x i) σ ∧ ∫ x, V x i ∂σ = 0) →
      (∀ i j, let m := fun x : Space d => V x i * x j - V x j * x i
        Integrable m σ ∧ ∫ x, m x ∂σ = 0) →
      (∀ x ∈ frontier D, 0 ≤ ⟪V x, ν x⟫) →
      ∃ φ : Space d → ℝ, ContDiffOn ℝ 2 φ (closure D) ∧
        (∀ x ∈ closure D, (hessian D φ x).PosSemidef) ∧
        ∀ x ∈ frontier D, (hessian D φ x).adjugate.transpose *ᵥ (ν x : Fin d → ℝ) = V x := by
  sorry

end OMA.S_mo_321017
