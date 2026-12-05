import Mathlib

/-! Source: https://mathoverflow.net/questions/371902 -/

namespace OMA.S_mo_371902

open Matrix

/-- Keep entries whose two indices belong to the same block. -/
def blockApprox {n : ℕ} (block : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => if block i = block j then A i j else 0

/-- The squared Euclidean error between optimally matched eigenvalues of a symmetric matrix and its block-diagonal approximation is bounded by the sum of squares of the discarded entries. -/
theorem main : ∀ (n : ℕ) (block : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
  let B := blockApprox block A
  ∃ (hB : B.IsHermitian) (σ : Equiv.Perm (Fin n)),
    ∑ i, (hA.eigenvalues i - hB.eigenvalues (σ i)) ^ 2 ≤
      ∑ i, ∑ j, if block i = block j then 0 else A i j ^ 2 := by sorry

end OMA.S_mo_371902
