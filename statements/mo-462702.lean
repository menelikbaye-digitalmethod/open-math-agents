import Mathlib

/-! Source: https://mathoverflow.net/questions/462702 -/

namespace OMA.S_mo_462702

abbrev Four := Fin 2 ⊕ Fin 2

open Matrix MvPolynomial

/-- An example with n = 4, d = 2 and m = 2. The source is the subalgebra
of two-by-two block upper triangular matrices. -/
theorem main : ∃ T : Matrix (Fin 2) (Fin 2) (MvPolynomial (Four × Four) ℚ),
    (∀ i j, IsHomogeneous (T i j) 2) ∧
    ∀ A B D : Matrix (Fin 2) (Fin 2) ℚ,
      let M := fromBlocks A B 0 D
      det (T.map (eval fun p => M p.1 p.2)) = det M := by sorry

end OMA.S_mo_462702
