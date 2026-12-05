import Mathlib

/-!
# Inequality involving minors of an orthogonal matrix

Source: https://mathoverflow.net/questions/469781
Credit: @JeremyDevs

Question (MathOverflow 469781, 2024). Fix `n ≥ 3` and take any orthonormal vectors
`x, y, z ∈ ℝ^n`. Let `A ∈ M_n(ℝ)` be a symmetric matrix with positive entries. Is the following
inequality true?
`∑_{i<j} A_ij |x_i x_j; y_i y_j|^2 ≤
 ∑_{i<j<k} max(A_ij, A_ik, A_jk) |x_i x_j x_k; y_i y_j y_k; z_i z_j z_k|^2`
(the bars are `2 × 2` and `3 × 3` determinants). It is easy for `n = 3`, and numerical
experiments suggest that it holds for `n > 3`.

`main` states the inequality.

Conventions:
* Vectors are `Fin n → ℝ`, orthonormality is expressed with the dot product.
* The sums over `i < j` and `i < j < k` are full sums with the other terms set to `0`; the
  `2 × 2` determinant is written out as `x i * y j - x j * y i`.
-/

namespace OMA.S_mo_469781

open Matrix in
/-- For orthonormal `x, y, z ∈ ℝ^n` and a symmetric matrix `A` with positive entries, the
`A`-weighted sum of squared `2 × 2` minors of `(x; y)` is at most the max-weighted sum of squared
`3 × 3` minors of `(x; y; z)`. -/
theorem main : ∀ (n : ℕ) (hn : 3 ≤ n) (x y z : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
    x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → z ⬝ᵥ z = 1 → x ⬝ᵥ y = 0 → x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 →
    A.IsSymm → (∀ i j, 0 < A i j) →
    ∑ i, ∑ j, (if i < j then A i j * (x i * y j - x j * y i) ^ 2 else 0) ≤
      ∑ i, ∑ j, ∑ k, (if i < j ∧ j < k then
        max (A i j) (max (A i k) (A j k)) *
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) := by
  sorry

end OMA.S_mo_469781
