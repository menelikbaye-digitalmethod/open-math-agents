import Mathlib
/-! # Periodic orbits of Hamiltonian systems
https://mathoverflow.net/questions/86031

A precise sufficient answer: for a radially symmetric potential, every nonconstant
periodic orbit can be rotated so that every coordinate is nonconstant. -/
namespace OMA.S_mo_86031
abbrev Space (N : ℕ) := EuclideanSpace ℝ (Fin N)
def Orbit {N : ℕ} (V : Space N → ℝ) (T : ℝ) (x : ℝ → Space N) : Prop :=
  Function.Periodic x T ∧ ∃ v a : ℝ → Space N, ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧ HasGradientAt V (-a t) (x t)
theorem main : ∀ (N : ℕ), 2 ≤ N → ∀ (V : Space N → ℝ),
    (∀ y z, ‖y‖ = ‖z‖ → V y = V z) → ∀ T : ℝ, 0 < T →
    (∃ x, Orbit V T x ∧ ∃ s t, x s ≠ x t) →
    ∃ x, Orbit V T x ∧ ∀ i : Fin N, ∃ s t, x s i ≠ x t i := by sorry
end OMA.S_mo_86031
