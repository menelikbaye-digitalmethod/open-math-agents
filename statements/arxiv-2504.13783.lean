import Mathlib

/-!
# Linear forms from the subregular Slodowy slice in type D₄

Dražen Adamović and Ivana Vukorepa, *A new quasi-lisse affine vertex algebra
of type D₄*, the restriction calculation and linear independence in the
proof of Proposition 4.3.
https://arxiv.org/abs/2504.13783

On the slice, the Cartan coordinates and the two root coordinates specified
in the proof vanish. The surviving terms of the three polynomials, divided
by ν, give the displayed restrictions after substituting the six remaining
root coordinates. The three scaled coefficient rows are linearly independent.
-/

namespace OMA.S_arxiv_2504_13783

open scoped Matrix

noncomputable def restrictedPolynomials (x y z : ℂ) : Fin 3 → ℂ :=
  let f12 := -2 * x + y - z
  let f13 := (-x + y) / 2
  let f24 := (-x - y) / 2
  let f34 := y
  let fplus24 := x
  let fplus34 := z
  ![-f12 + 3 * f13 - 3 * f24 + 6 * fplus24 + 3 * fplus34,
    3 * f12 - 3 * f13 + 3 * f24 + 6 * fplus24 + 2 * f34 - 3 * fplus34,
    5 * f12 + 3 * f13 + 3 * f24 + 3 * fplus24 - 4 * f34 + fplus34]

def coefficientRows : Matrix (Fin 3) (Fin 3) ℂ :=
  let ν : ℂ := 373248
  !![8 * ν, 2 * ν, 4 * ν; 0, 2 * ν, -6 * ν; -10 * ν, ν, -4 * ν]

theorem main :
    (∀ x y z : ℂ, (373248 : ℂ) • restrictedPolynomials x y z =
      coefficientRows *ᵥ ![x, y, z]) ∧
    LinearIndependent ℂ coefficientRows.row := by
  sorry

end OMA.S_arxiv_2504_13783
