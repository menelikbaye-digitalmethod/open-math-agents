import Mathlib

/-!
The question asks for a root-theoretic formulation of the characteristic polynomial. The classical
formulation over ℂ is stated here: the determinant of a complex matrix is the product, and its trace
the sum, of the roots of its characteristic polynomial counted with multiplicity.

Source: https://mathoverflow.net/questions/208392
-/

namespace OMA.S_mo_208392

/-- det and trace are the product and sum of the roots of the charpoly. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.det = A.charpoly.roots.prod ∧ A.trace = A.charpoly.roots.sum := by
  sorry

end OMA.S_mo_208392
