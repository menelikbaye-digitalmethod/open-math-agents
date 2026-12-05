import Mathlib

/-!
# Uniqueness of the harmonic map heat flow under a uniform limit at infinity

Falcon asks whether convergence of the map to the north pole, uniformly in
time, suffices for uniqueness of the classical flow from the plane into the
unit sphere. The source specifies twice continuously differentiable initial
data of finite Dirichlet energy. We take the classical initial trace to be
jointly continuous on the initial slice and the forward cylinder. Spatial
and time derivatives in the equation are required only at positive times.

Source: https://mathoverflow.net/questions/508449
Credit: @manolosake
-/

namespace OMA.S_mo_508449

open Set MeasureTheory
open scoped BigOperators

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Ambient := EuclideanSpace ℝ (Fin 3)

noncomputable def north : Ambient := EuclideanSpace.single (2 : Fin 3) 1

noncomputable def partialSpace (i : Fin 2) (f : Plane → Ambient) (x : Plane) : Ambient :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Squared Hilbert-Schmidt norm of the two spatial derivatives. -/
noncomputable def energyDensity (f : Plane → Ambient) (x : Plane) : ℝ :=
  ∑ i : Fin 2, ‖partialSpace i f x‖ ^ 2

noncomputable def laplace (f : Plane → Ambient) (x : Plane) : Ambient :=
  ∑ i : Fin 2, partialSpace i (partialSpace i f) x

def atNorthUniformly (T : ℝ) (u : ℝ → Plane → Ambient) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Ico 0 T, ∀ x : Plane,
    R ≤ ‖x‖ → ‖u t x - north‖ < ε

/-- A sphere-valued classical solution on the forward cylinder, with its
given initial trace and continuous spatial derivatives on the open cylinder. -/
def classicalFlow (T : ℝ) (u₀ : Plane → Ambient) (u : ℝ → Plane → Ambient) : Prop :=
  ContinuousOn (fun p : ℝ × Plane => u p.1 p.2) (Ico 0 T ×ˢ univ) ∧
  u 0 = u₀ ∧
  (∀ t ∈ Ico 0 T, ∀ x : Plane, ‖u t x‖ = 1) ∧
  (∀ t ∈ Ioo 0 T, ContDiff ℝ 2 (u t)) ∧
  (∀ i : Fin 2, ContinuousOn (fun p : ℝ × Plane => partialSpace i (u p.1) p.2)
    (Ioo 0 T ×ˢ univ)) ∧
  (∀ i j : Fin 2, ContinuousOn
    (fun p : ℝ × Plane => partialSpace i (partialSpace j (u p.1)) p.2) (Ioo 0 T ×ˢ univ)) ∧
  ∀ t ∈ Ioo 0 T, ∀ x : Plane, HasDerivAt (fun s => u s x)
    (laplace (u t) x + energyDensity (u t) x • u t x) t

/-- Does the uniform spatial limit at infinity of the map itself imply
uniqueness for the given harmonic map heat flow? -/
theorem main :
    ∀ T : ℝ, 0 < T → ∀ u₀ : Plane → Ambient, ContDiff ℝ 2 u₀ →
      (∀ x, ‖u₀ x‖ = 1) → Integrable (energyDensity u₀) →
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ x : Plane,
        R ≤ ‖x‖ → ‖u₀ x - north‖ < ε) →
      ∀ u v : ℝ → Plane → Ambient, classicalFlow T u₀ u → classicalFlow T u₀ v →
        atNorthUniformly T u → atNorthUniformly T v → ∀ t ∈ Ico 0 T, u t = v t := by
  sorry

end OMA.S_mo_508449
