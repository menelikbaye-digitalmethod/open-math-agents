import Mathlib

/-!
# Hankel determinants of path generating functions

Source: https://mathoverflow.net/questions/456683
Credit: @petepp2

Let `a_{n,k}(x,c)` be the weighted count of Motzkin-type paths from `(0,0)` to `(n,k)` never going
below the axis, with up- and down-steps of weight `1` and horizontal steps of weight `c` at height
`l > 0` and `c + x` at height `0`; equivalently `a_{n,k} = a_{n-1,k-1} + s_k a_{n-1,k} + a_{n-1,k+1}`
with `a_{0,k} = [k = 0]`, `a_{n,k} = 0` for `k < 0`, `s_0 = c + x`, `s_l = c`. Let
`D_{k,n}(x,c) = det(a_{i+j,k})_{0 ≤ i,j ≤ n-1}`. The source conjectures, from computations, that for
`k > 0` one has `D_{k,n}(x,c) = d_{k,n}(x) := det H_{k,n}(x)`, where `H_{k,n}(x) = (h_{i,j})` has
`h_{k-m+l, m+l} = 1` for `0 ≤ m ≤ k`, `l ≥ 0`, `h_{l, k+i+l} = xⁱ` for `i ≥ 1`, `l ≥ 0`, and
`h_{i,j} = 0` otherwise.

We state this conjecture. Explicitly, `h_{i,j} = x^{j-i-k}` if `j - i > k`, `h_{i,j} = 1` if
`i + j ≥ k`, `i + j ≡ k (mod 2)` and `i - j ≤ k` (with `j - i ≤ k`), and `0` otherwise. Both sides
are polynomials in `x, c` with integer coefficients, so we state the identity for all rational
`x, c`.
-/

namespace OMA.S_mo_456683

/-- The path generating function `a_{n,k}(x,c)`. -/
def pathGF (x c : ℚ) : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (if k = 0 then 0 else pathGF x c n (k - 1)) +
      (if k = 0 then c + x else c) * pathGF x c n k + pathGF x c n (k + 1)

/-- The Hankel determinant `D_{k,n}(x,c) = det(a_{i+j,k})_{0 ≤ i,j ≤ n-1}`. -/
def hankelD (k n : ℕ) (x c : ℚ) : ℚ :=
  (Matrix.of fun i j : Fin n => pathGF x c ((i : ℕ) + j) k).det

/-- The entries of the conjectured matrix `H_{k,n}(x)`. -/
def hEntry (k : ℕ) (x : ℚ) (i j : ℕ) : ℚ :=
  if k < (j : ℤ) - i then x ^ (j - i - k)
  else if k ≤ i + j ∧ (i + j - k) % 2 = 0 ∧ (i : ℤ) - j ≤ k then 1 else 0

/-- `d_{k,n}(x) = det H_{k,n}(x)`. -/
def hankelH (k n : ℕ) (x : ℚ) : ℚ :=
  (Matrix.of fun i j : Fin n => hEntry k x i j).det

/-- MathOverflow 456683: for every `k ≥ 1` and `n`, `D_{k,n}(x,c) = det H_{k,n}(x)`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, ∀ x c : ℚ, hankelD k n x c = hankelH k n x := by
  sorry

end OMA.S_mo_456683
