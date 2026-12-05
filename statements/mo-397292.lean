import Mathlib
/-! # Convergence of Schrödinger ground states in Lp for p ≠ 2
https://mathoverflow.net/questions/397292

A sufficient criterion in variational form, for p = 4. Use the normalized,
phase-aligned form domain as the trial class, and the common kinetic form as K.
Assume quadratic growth of the limiting energy away from its minimizer, uniform
convergence of the potentials and a common amplitude bound on the ground states.
-/
namespace OMA.S_mo_397292
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable def energy (K : (ℝ → ℂ) → ℝ) (V : ℝ → ℝ) (f : ℝ → ℂ) :=
  K f + ∫ x, V x * ‖f x‖ ^ 2

theorem main : ∀ (D : Set (ℝ → ℂ)) (K : (ℝ → ℂ) → ℝ) (V : ℝ → ℝ)
    (W : ℕ → ℝ → ℝ) (u : ℝ → ℂ) (v : ℕ → ℝ → ℂ) (δ : ℕ → ℝ) (c M : ℝ),
    0 < c → 0 ≤ M → u ∈ D → (∀ n, v n ∈ D) →
    (∀ f ∈ D, AEStronglyMeasurable f volume ∧ Integrable (fun x => ‖f x‖ ^ 2) ∧
      (∫ x, ‖f x‖ ^ 2) = 1 ∧ Integrable (fun x => V x * ‖f x‖ ^ 2) ∧
      ∀ n, Integrable (fun x => W n x * ‖f x‖ ^ 2)) →
    (∀ f ∈ D, c * (∫ x, ‖f x - u x‖ ^ 2) ≤ energy K V f - energy K V u) →
    (∀ n, ∀ f ∈ D, energy K (W n) (v n) ≤ energy K (W n) f) →
    Tendsto δ atTop (𝓝 0) → (∀ n, ∀ᵐ x ∂volume, |W n x - V x| ≤ δ n) →
    (∀ᵐ x ∂volume, ‖u x‖ ≤ M) → (∀ n, ∀ᵐ x ∂volume, ‖v n x‖ ≤ M) →
    Tendsto (fun n => eLpNorm (fun x => v n x - u x) 4 volume) atTop (𝓝 0) := by sorry
end OMA.S_mo_397292
