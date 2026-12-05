import Mathlib

/-! # Eigenvalues of the D'Alembertian operator
https://mathoverflow.net/questions/231627

For the standard flat Lorentzian four-torus, consider the putative finite
multiplicity of each eigenvalue in its Fourier basis. The symbol below is
normalized by suppressing the common nonzero factor `-4π²`.
-/
namespace OMA.S_mo_231627

abbrev Mode := Fin 4 → ℤ

def lorentzEigenvalue (m : Mode) : ℤ :=
  -(m 0)^2 + (m 1)^2 + (m 2)^2 + (m 3)^2

theorem main : ∀ k : ℤ, Set.Finite {m : Mode | lorentzEigenvalue m = k} := by
  sorry

end OMA.S_mo_231627
