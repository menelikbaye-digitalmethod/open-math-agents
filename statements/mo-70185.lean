import Mathlib
/-! # Regularity of solutions of fractional Laplacian
https://mathoverflow.net/questions/70185

We test the necessary C¹ conclusion at s=1/2 for the zero-exterior operator on (-1,1). Use the harmonic extension definition in conformal strip coordinates: z=cos(a-it), 0<a<π, t>0, maps the half-strip onto the upper half-plane. On t=0, x=cos a and the inward normal scale is sin a. The vertical sides parametrize the exterior rays. Harmonicity is invariant under this conformal change. -/
namespace OMA.S_mo_70185
open Real Set

def Extension (U : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ (Function.uncurry U) ∧ (∃ C : ℝ, ∀ a ∈ Icc 0 π, ∀ t ≥ 0, |U a t| ≤ C) ∧
  (∀ t ≥ 0, U 0 t = 0 ∧ U π t = 0) ∧
  (∀ a ∈ Ioo 0 π, ∀ t > 0, deriv (deriv (fun b => U b t)) a + deriv (deriv (U a)) t = 0) ∧
  (∀ a ∈ Ioo 0 π, -deriv (U a) 0 = sin a * f (cos a))

theorem main : ∀ (U : ℝ → ℝ → ℝ) (f u : ℝ → ℝ), Extension U f → ContDiff ℝ ⊤ f → f (-1) = 0 → f 1 = 0 → (∀ x ∉ Ioo (-1) 1, u x = 0) → (∀ a ∈ Icc 0 π, u (cos a) = U a 0) → DifferentiableWithinAt ℝ u (Icc (-1) 1) 1 := by sorry
end OMA.S_mo_70185
