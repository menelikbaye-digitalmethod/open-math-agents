import Mathlib

/-! # Fredholm property of linearization of Floer map
https://mathoverflow.net/questions/467036

Operator form of the exercise: `X` is the Sobolev variation space, `P` the
infinite-dimensional Hamiltonian perturbation space, and `Z` the target
Lp space. Of the Fredholm properties of the fixed-Hamiltonian linearization
`D` only finite-dimensional cokernel is needed. `G` is the perturbation
gradient along the cylinder.
-/
namespace OMA.S_mo_467036

theorem main : ∀ {X P Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X →L[ℝ] Z) (G : P →L[ℝ] Z),
    FiniteDimensional ℝ (Z ⧸ D.toLinearMap.range) → ¬ FiniteDimensional ℝ P →
    ¬ FiniteDimensional ℝ (LinearMap.ker (D.toLinearMap.coprod G.toLinearMap)) := by sorry

end OMA.S_mo_467036
