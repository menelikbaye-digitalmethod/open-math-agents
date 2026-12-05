import Mathlib

/-!
# Diagonal-middle factorizations of arbitrary symmetric matrices

Source: https://mathoverflow.net/questions/81560

The factorization in the question, with at least as many factor columns
as matrix rows, gives no general structural promise for diagonalization.
An arbitrary symmetric matrix is converted to such an input by two
entrywise shifts of its diagonal and a fixed diagonal middle factor.
The conversion takes quadratic work in the matrix dimension, so a
faster general eigensolver on these factored inputs would also apply to
arbitrary symmetric matrices with that conversion overhead.
-/

namespace OMA.S_mo_81560

open scoped Matrix

/-- The factor consists of two copies of the input with opposite diagonal shifts. -/
def packed {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) : Matrix ι (ι ⊕ ι) ℝ :=
  Matrix.fromCols (K + 1) (K - 1)

/-- The fixed diagonal middle factor for the two-column-block encoding. -/
noncomputable def weights {ι : Type*} : ι ⊕ ι → ℝ := Sum.elim (fun _ => 1 / 4) (fun _ => -(1 / 4))

theorem main : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ),
    Kᵀ = K →
    @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
      (@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
        (packed K) (Matrix.diagonal weights)) (packed K)ᵀ = K := by
  sorry

end OMA.S_mo_81560
