import Mathlib

/-!
# Extending lattice covolume from rational subspaces

Source: https://mathoverflow.net/questions/314180

Lattice covolume of rational lines does not admit a finite continuous extension to the
real Grassmannian. We use the slope chart on the plane, where the lattice covolume at
slope b/a for a primitive integer vector (a,b) is its Euclidean length.
-/

namespace OMA.S_mo_314180

theorem main :
    ¬ ∃ f : ℝ → ℝ, Continuous f ∧
      ∀ a b : ℤ, a ≠ 0 → IsCoprime a b →
        f ((b : ℝ) / (a : ℝ)) = Real.sqrt ((a : ℝ)^2 + (b : ℝ)^2) := by
  sorry

end OMA.S_mo_314180
