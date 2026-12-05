import Mathlib

/-!
# Updating a nullspace basis when a constraint is inserted or removed

Source: https://mathoverflow.net/questions/210206
Credit: @strickvl

Work inside the kernel of the constraints that persist throughout the update.
A new row restricts to a linear functional there. Every such functional
extends to a row of the ambient real coordinate space by extending a basis.

In dimension at least two a preselected basis need not retain even one vector.
Conversely, when removing a nonredundant constraint, a single new direction
extends every basis of the old kernel. Its scalar coefficient is the deleted
row evaluated on the vector being decomposed.
-/

namespace OMA.S_mo_210206

theorem main :
    (∀ (d : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V]
      (b : Module.Basis (Fin (d+2)) ℝ V),
      ∃ r : V →ₗ[ℝ] ℝ, ∀ i, r (b i) = 1) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (r : V →ₗ[ℝ] ℝ),
      r ≠ 0 → ∃ w : V, r w = 1 ∧
        ∀ x : V, ∃! z : LinearMap.ker r, x = (z : V) + r x • w) := by
  sorry

end OMA.S_mo_210206
