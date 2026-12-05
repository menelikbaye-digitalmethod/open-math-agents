import Mathlib

/-!
# Rank-deficient matrix polynomial and linear dependence of the coefficients

Source: https://mathoverflow.net/questions/262518

Let `A, B, C` be real `2 × 2` matrices and consider the `3 × 3` matrix
`M(x) = [[A x, B x, C x], [1, 1, 1]]` (columns `(A x, 1)`, `(B x, 1)`, `(C x, 1)`). The question
claims that if `rank M(x) ≤ 2` for all `x` in a neighbourhood of zero, then `{A, B, C}` is
linearly dependent. (For a `3 × 3` matrix, `rank ≤ 2` means `det M(x) = 0`.)

The answer: this is false for general (non-symmetric) matrices, as the asker's later edit
notes. For example `A = 1`, `B = 1 + E₁₁`, `C = 1 + E₁₂` give `det M(x) = 0` for every `x`,
while `A, B, C` are linearly independent.
-/

namespace OMA.S_mo_262518

/-- The `3 × 3` matrix with columns `(A x, 1)`, `(B x, 1)`, `(C x, 1)`. -/
def M (A B C : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(A.mulVec x) 0, (B.mulVec x) 0, (C.mulVec x) 0;
     (A.mulVec x) 1, (B.mulVec x) 1, (C.mulVec x) 1;
     1, 1, 1]

/-- The claim "rank `M(x) ≤ 2` near zero implies `{A, B, C}` linearly dependent" is false. -/
theorem main :
    ¬ ∀ A B C : Matrix (Fin 2) (Fin 2) ℝ,
      (∃ ε > 0, ∀ x : Fin 2 → ℝ, ‖x‖ < ε → (M A B C x).det = 0) →
        ¬ LinearIndependent ℝ ![A, B, C] := by
  sorry

end OMA.S_mo_262518
