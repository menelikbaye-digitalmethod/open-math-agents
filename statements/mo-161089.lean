import Mathlib

/-!
# Nonexistence or nonuniqueness for the three-variable nonlinear balance equation

Source: https://mathoverflow.net/questions/161089.
For each positive weight `a`, take the matrix with only `A₁₂ = a` nonzero.
The complete solution set in the nonnegative orthant is the union of the
second and third coordinate rays. In particular there is no strictly positive
solution, and allowing boundary points does not give uniqueness.
-/
namespace OMA.S_mo_161089

open Matrix

noncomputable def A (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,a,0;0,0,0;0,0,0]

noncomputable def B : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,1;1,0,1;1,1,0]

def Balance (a : ℝ) (p : Fin 3 → ℝ) : Prop :=
  ∀ i, p i * (p ᵥ* B) i = (p ᵥ* A a) i

theorem main : ∀ (a : ℝ), 0 < a → ∀ (p : Fin 3 → ℝ), (∀ i, 0 ≤ p i) →
    (Balance a p ↔ p 0 = 0 ∧ (p 1 = 0 ∨ p 2 = 0)) := by
  sorry

end OMA.S_mo_161089
