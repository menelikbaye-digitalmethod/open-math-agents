import Mathlib

/-! Source: https://mathoverflow.net/questions/507083 -/

namespace OMA.S_mo_507083

open MvPolynomial

/-- The four strip normals of an octagon give a degree-four example.
On each supporting hyperplane the restriction factors as prescribed by
the all-positive symmetric sign matrix. The ambient quartic does not
factor into four real homogeneous linear forms. -/
theorem main :
    let x : MvPolynomial (Fin 3) ℝ := X 0
    let y : MvPolynomial (Fin 3) ℝ := X 1
    let t : MvPolynomial (Fin 3) ℝ := X 2
    let L : Fin 4 → MvPolynomial (Fin 3) ℝ :=
      ![3 * x, 3 * y, 2 * (x + y), 2 * (x - y)]
    ∃ F : MvPolynomial (Fin 3) ℝ,
      (∀ a b : ℝ, eval ![a, b, 0] F = 2 * ∏ j, eval ![a, b, 0] (L j)) ∧
      (∀ z : Fin 3 → ℝ, ∀ i,
        (eval z (L i + t) = 0 → eval z F = ∏ j, eval z (L j - t)) ∧
        (eval z (L i - t) = 0 → eval z F = ∏ j, eval z (L j + t))) ∧
      ¬ ∃ (c : ℝ) (a b d : Fin 4 → ℝ),
        F = C c * ∏ i, (C (a i) * x + C (b i) * y + C (d i) * t) := by sorry

end OMA.S_mo_507083
