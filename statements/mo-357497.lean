import Mathlib

/-!
# Signature of a non-compact manifold

Source: https://mathoverflow.net/questions/357497
Credit: @bry789123-star

The post starts from integer vectors `v_0, ..., v_n` in `ℤ^2` with
`det (v_{k-1} v_k) = (-1)^k` (for `k = 1, ..., n`) and states that, making use of this
determinant condition, `(v_{k-1} v_k)^{-1} (v_k v_{k+1}) = [[0, 1], [1, m_k]]` for some
integer `m_k` (for `k = 1, ..., n-1`); here `(x y)` is the 2x2 integer matrix with columns
`x` and `y`. This lemma is what is stated. The post's actual question (computing the
signature of the associated 4-manifold) is not what is stated.
-/

namespace OMA.S_mo_357497

/-- The 2x2 integer matrix whose columns are `x` and `y`. -/
def colMat (x y : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![x 0, y 0; x 1, y 1]

theorem main : ∀ (n : ℕ) (v : ℕ → Fin 2 → ℤ),
    (∀ k : ℕ, 1 ≤ k → k ≤ n → (colMat (v (k - 1)) (v k)).det = (-1) ^ k) →
    ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n →
      ∃ m : ℤ, (colMat (v (k - 1)) (v k))⁻¹ * colMat (v k) (v (k + 1)) = !![0, 1; 1, m] := by
  sorry

end OMA.S_mo_357497
