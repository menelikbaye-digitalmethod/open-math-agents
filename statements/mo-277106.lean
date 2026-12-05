import Mathlib

/-! The quadratic determinant construction in [MathOverflow 277106](https://mathoverflow.net/questions/277106). -/

namespace OMA.S_mo_277106

abbrev R := MvPolynomial (Fin 8) ℤ

noncomputable def x (i : Fin 8) : R := MvPolynomial.X i

/-- Each entry is a signed sum of two of the original variables. -/
def Allowed (f : R) : Prop := ∃ i j : Fin 8, f = x i + x j ∨ f = -(x i + x j)

/-- A two by two representation of the given sum of two quadratic determinants. -/
theorem main : ∃ M : Matrix (Fin 2) (Fin 2) R,
    (∀ i j, Allowed (M i j)) ∧
      M.det = (x 0 + x 1) * (x 2 + x 3) + (x 4 + x 5) * (x 6 + x 7) := by
  sorry

end OMA.S_mo_277106
