import Mathlib

/-!
# Unitary factorization of the matrix geometric mean

Shaima’a Freewan and Mostafa Hayajneh, *On norm inequalities related to the
geometric mean*, Lemma 2.3.
https://arxiv.org/abs/2210.14023

For positive definite complex matrices A and B, the geometric mean
A ♯ B factors as A¹ᐟ² U B¹ᐟ² for some unitary U. The square roots are
the positive square roots from the continuous functional calculus.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace OMA.S_arxiv_2210_14023

noncomputable def geometricMean {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let P := CFC.sqrt A
  P * CFC.sqrt (P⁻¹ * B * P⁻¹) * P

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ), A.PosDef → B.PosDef →
    ∃ U ∈ unitary (Matrix ι ι ℂ),
      geometricMean A B = CFC.sqrt A * U * CFC.sqrt B := by
  sorry

end OMA.S_arxiv_2210_14023
