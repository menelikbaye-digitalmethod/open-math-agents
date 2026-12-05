import Mathlib

/-! # Boundary value spaces
Source: https://mathoverflow.net/questions/281613

Boundary values depend on the chosen interior regularity space X and trace B,
not just on the boundary set. The abstract trace space is X / ker B, identified
with the attainable traces range B. Its quotient norm is the least cost of an
interior extension (the infimum need not be attained). It is not in general
all of the ambient space Z, e.g. an arbitrarily chosen boundary L² space.

The first part identifies this space and characterizes its norm by lower
bounds and arbitrarily near-minimal extensions. The second part describes its
advantage for a boundary value problem: whenever a bounded linear lifting is
available in the chosen boundary norm, solutions correspond bijectively to
solutions on the zero-trace subspace, and an a priori estimate transfers.
No claim that every trace has a bounded linear lifting is made. Here the
lifting hypothesis uses the subspace norm from Z explicitly.
-/
namespace OMA.S_mo_281613

theorem main : ∀ {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Y) (B : X →L[ℝ] Z),
    (∃ T : (X ⧸ B.ker) ≃ₗ[ℝ] B.toLinearMap.range,
      (∀ u : X, (T (Submodule.Quotient.mk u)).val = B u) ∧
      (∀ u v : X, B u = B v ↔
        (Submodule.Quotient.mk u : X ⧸ B.ker) = Submodule.Quotient.mk v) ∧
      (∀ u : X, ‖(Submodule.Quotient.mk u : X ⧸ B.ker)‖ ≤ ‖u‖) ∧
      (∀ q : X ⧸ B.ker, ∀ ε : ℝ, 0 < ε →
        ∃ u : X, B u = (T q).val ∧ ‖u‖ < ‖q‖ + ε)) ∧
    (∀ (E : B.toLinearMap.range →L[ℝ] X)
      (lift : ∀ g, B (E g) = g.val) (f : Y) (g : B.toLinearMap.range),
      (∃ e : {u : X // A u = f ∧ B u = g.val} ≃
          {v : B.ker // A v.val = f - A (E g)},
        ∀ u, (e u).val.val = u.val - E g) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ v : B.ker, ‖v.val‖ ≤ C * ‖A v.val‖) →
        ∀ u : X, A u = f → B u = g.val →
          ‖u‖ ≤ C * ‖f - A (E g)‖ + ‖E‖ * ‖g‖)) := by sorry

end OMA.S_mo_281613
