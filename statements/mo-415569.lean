import Mathlib

/-!
# Serre's Gårding-like inequality for cofactors of `3 × 3` positive definite matrices

Source: https://mathoverflow.net/questions/415569

The question asks whether, for real symmetric positive definite `3 × 3` matrices `A` and `B`,
the geometric mean of the cofactor matrices is below the polarized cofactor matrix in the
order between quadratic forms (the Loewner order):
`cof A # cof B ≤ (1/2) (cof (A + B) - cof A - cof B)`, where
`X # Y = Y^(1/2) (Y^(-1/2) X Y^(-1/2))^(1/2) Y^(1/2)`. The answer is yes, and that is what is
stated here; the order is the non-strict one, since both sides equal `cof A` when `B = A`.
-/

namespace OMA.S_mo_415569

open scoped MatrixOrder

/-- The cofactor matrix of a `3 × 3` real matrix (the transpose of the adjugate). -/
def cof (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := A.adjugate.transpose

/-- The symmetric bilinear polarization of the quadratic map `cof`. -/
noncomputable def cofPolar (A B : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (cof (A + B) - cof A - cof B)

/-- The geometric mean `Y^{1/2} (Y^{-1/2} X Y^{-1/2})^{1/2} Y^{1/2}`. -/
noncomputable def geomMean (X Y : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  CFC.sqrt Y * CFC.sqrt ((CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹) * CFC.sqrt Y

theorem main : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, A.PosDef → B.PosDef →
    geomMean (cof A) (cof B) ≤ cofPolar A B := by
  sorry

end OMA.S_mo_415569
