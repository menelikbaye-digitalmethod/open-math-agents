import Mathlib

/-!
# MathOverflow 474936: Rank properties of matrix valued in linear forms

Source: https://mathoverflow.net/questions/474936
Credit: @YevhenDiachenko0

Let `R(X, Y)` be a `d × (d+1)` matrix whose entries are linear forms `a X + b Y` over `ℂ`, and let
`R_j` be the `d × d` matrix obtained by discarding the `j`-th column. The question: if `R` has
pointwise rank `d`, is every `det R_j` a nonzero polynomial?

Conventions. A matrix of linear forms is written `X • A + Y • B` with `A B` complex `d × (d+1)`
matrices (this is the definition `R A B` below, over `MvPolynomial (Fin 2) ℂ`); its value at
`(a, b)` is `a • A + b • B`. The source says the rank is `d` at every `λ ∈ ℂ²`; at `λ = (0, 0)` the
matrix is zero, so (as in the projective setting of the source) the hypothesis is imposed at
every `(a, b) ≠ (0, 0)`. Discarding column `j` is `submatrix id j.succAbove`. The conclusion is
that the determinant is not the zero element of `ℂ[X, Y]`.
-/

namespace OMA.S_mo_474936

/-- The `d × (d+1)` matrix of linear forms `R(X, Y) = X • A + Y • B` over `ℂ[X, Y]`, where `X` is
the variable `MvPolynomial.X 0` and `Y` is the variable `MvPolynomial.X 1`. Every `d × (d+1)`
matrix whose entries are linear forms `a X + b Y` is of this shape for unique `A`, `B`. -/
noncomputable def R {d : ℕ} (A B : Matrix (Fin d) (Fin (d + 1)) ℂ) :
    Matrix (Fin d) (Fin (d + 1)) (MvPolynomial (Fin 2) ℂ) :=
  fun i j => MvPolynomial.C (A i j) * MvPolynomial.X 0 + MvPolynomial.C (B i j) * MvPolynomial.X 1

theorem main : ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin (d + 1)) ℂ),
    (∀ a b : ℂ, (a, b) ≠ (0, 0) → (a • A + b • B).rank = d) →
    ∀ j : Fin (d + 1), ((R A B).submatrix id j.succAbove).det ≠ 0 := by
  sorry

end OMA.S_mo_474936
