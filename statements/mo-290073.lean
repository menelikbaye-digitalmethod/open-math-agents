import Mathlib

/-!
# Exponential convergence under a Lyapunov inequality

Source: https://mathoverflow.net/questions/290073 (Miel Sharf, CC BY-SA 4.0)

The derivative of the squared Euclidean energy is written pointwise in
terms of the vector field. The proposed exponential rate depends only
on the dissipation constant, while its prefactor may depend on the solution.
Coordinatewise exponential bounds are equivalent to an exponential bound
for the Euclidean norm in finite dimensions.
-/

open scoped ContDiff

namespace OMA.S_mo_290073

abbrev State (d n : ℕ) := (Fin d → ℝ) × (Fin n → ℝ)

def Dissipates {d n : ℕ} (δ : ℝ) (F : State d n → State d n) : Prop :=
  ∀ z,
    2 * (∑ i, z.1 i * (F z).1 i) + 2 * (∑ i, z.2 i * (F z).2 i) ≤
      -δ * (∑ i, (z.1 i) ^ 2)

theorem main : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧
    ∀ (d n : ℕ) (F : State d n → State d n), ContDiff ℝ ∞ F → Dissipates δ F →
    ∀ x : ℝ → State d n, (∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t) →
      ∃ C : ℝ, 0 < C ∧ ∀ t, 0 ≤ t → ∀ i, |(x t).1 i| ≤ C * Real.exp (-r * t) := by
  sorry

end OMA.S_mo_290073
