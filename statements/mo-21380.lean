import Mathlib

/-!
# A reduced algebra whose representation scheme is not reduced

Source: https://mathoverflow.net/questions/21380
Credit: @t1c1

The question asks for a commutative algebra `A` with `Spec(A)` reduced but `Rep_n(A)` not
reduced. `main` gives one for `n = 2`: `A = ℂ[x, y, z]/(x^2 - y^2, x^2 - z^2)`, the union of
four concurrent lines in 3-space, is reduced, while the coordinate ring of `Rep_2(A)` is not.
Encoding: the variables `0, 1, 2` of `ℂ[x, y, z]` are `x, y, z`. For this presentation,
`Rep_2(A)` parametrizes triples `(X, Y, Z)` of `2 x 2` matrices that pairwise commute and
satisfy `X^2 - Y^2 = 0` and `X^2 - Z^2 = 0`; its coordinate ring is the polynomial ring in
the twelve matrix entries modulo the entries of these matrix equations.
-/

namespace OMA.S_mo_21380

open MvPolynomial

/-- The ideal `(x^2 - y^2, x^2 - z^2)` of `ℂ[x, y, z]`. -/
noncomputable def J : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {X 0 ^ 2 - X 1 ^ 2, X 0 ^ 2 - X 2 ^ 2}

/-- Coordinates on triples of `2 x 2` matrices: `(k, i, j)` is entry `(i, j)` of matrix `k`. -/
abbrev V : Type := Fin 3 × Fin 2 × Fin 2

/-- The generic matrices: `M 0`, `M 1`, `M 2` stand for `X`, `Y`, `Z`. -/
noncomputable def M (k : Fin 3) : Matrix (Fin 2) (Fin 2) (MvPolynomial V ℂ) :=
  Matrix.of fun i j => X (k, i, j)

/-- The ideal of `Rep_2(A)`: the entries of every commutator `M k * M l - M l * M k` and of
`X^2 - Y^2` and `X^2 - Z^2`. -/
noncomputable def repIdeal : Ideal (MvPolynomial V ℂ) :=
  Ideal.span ({p | ∃ k l : Fin 3, ∃ i j : Fin 2, p = (M k * M l - M l * M k) i j} ∪
    {p | ∃ i j : Fin 2, p = (M 0 * M 0 - M 1 * M 1) i j ∨ p = (M 0 * M 0 - M 2 * M 2) i j})

theorem main : IsReduced (MvPolynomial (Fin 3) ℂ ⧸ J) ∧
    ¬ IsReduced (MvPolynomial V ℂ ⧸ repIdeal) := by
  sorry

end OMA.S_mo_21380
