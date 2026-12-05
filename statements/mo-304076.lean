import Mathlib

/-!
# An inequality related to Riesz-Thorin theorem, determinants and L_p norm

Source: https://mathoverflow.net/questions/304076
Credit: @JeremyDevs

Question (MathOverflow 304076, 2018). Let `a, b, c ∈ ℝ^n`, `p ∈ [1, +∞)`; prove that
`(∑_{1≤i<j<k≤n} |det [a_i b_i c_i; a_j b_j c_j; a_k b_k c_k]|^p)^{1/p}
≤ c_p (∑_{i=1}^n |a_i|^p)^{1/p} (∑_{1≤j<k≤n} |det [b_j c_j; b_k c_k]|^p)^{1/p}`,
where `c_p = max(1, 3^{1-2/p})`. (For `p = 1` the proof is straightforward.)

`main` states the inequality.

Conventions:
* Vectors are functions `Fin n → ℝ`; the `3 × 3` and `2 × 2` determinants are written out
  explicitly (`det3`, `det2`); real powers are `Real.rpow`.
-/

namespace OMA.S_mo_304076

/-- The `2 × 2` determinant `b_j c_k - b_k c_j`. -/
def det2 {n : ℕ} (b c : Fin n → ℝ) (j k : Fin n) : ℝ := b j * c k - b k * c j

/-- The `3 × 3` determinant with rows `(a_i, b_i, c_i)`, `(a_j, b_j, c_j)`, `(a_k, b_k, c_k)`. -/
def det3 {n : ℕ} (a b c : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  a i * det2 b c j k - a j * det2 b c i k + a k * det2 b c i j

/-- The determinant inequality with constant `c_p = max(1, 3^{1-2/p})`. -/
theorem main : ∀ (n : ℕ) (a b c : Fin n → ℝ) (p : ℝ), 1 ≤ p →
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then |det3 a b c i j k| ^ p else 0) ^ (1 / p) ≤
      max 1 ((3 : ℝ) ^ (1 - 2 / p)) * (∑ i : Fin n, |a i| ^ p) ^ (1 / p) *
        (∑ j : Fin n, ∑ k : Fin n, if j < k then |det2 b c j k| ^ p else 0) ^ (1 / p) := by
  sorry

end OMA.S_mo_304076
