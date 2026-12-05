import Mathlib

/-!
# A265649: triangle of coefficients of `p(n,x)` with `T(n,k) = T(n-1,k-1) + (2*n-1+k)*T(n-1,k)`

Source: https://oeis.org/A265649 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

Triangle read by rows, `0 ≤ k ≤ n`, data `1, 1, 1, 3, 5, 1, 15, 33, 12, 1, 105, 279, 141, 22, 1, ...`.
Definition: `T(0,0) = 1`, `T(n,k) = 0` for `k < 0` or `k > n`, and
`T(n,k) = T(n-1,k-1) + (2*n-1+k)*T(n-1,k)` for `n > 0` and `0 ≤ k ≤ n`.
Below, `T (n+1) 0 = (2*(n+1)-1) * T n 0` is the case `k = 0` (where `T(n,-1) = 0`), and
`T 0 k = 0` for `k > 0`; the values `T n k` with `k > n` are then `0`, as in the definition.

Conjecture (OEIS A265649):
`T(n,k) = 2^(n-k)*(n-k)!*binomial(n,k)*(Sum_{j=0..n-k} (-1/4)^j*binomial(2*j+k,j)*binomial(n,j+k))`.
-/

namespace OMA.S_oeis_a265649

/-- The triangle A265649 (with `T n k = 0` for `k > n`). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => (2 * (n + 1) - 1) * T n 0
  | n + 1, k + 1 => T n k + (2 * (n + 1) - 1 + (k + 1)) * T n (k + 1)

/-- The conjectured closed form, for `0 ≤ k ≤ n`. -/
theorem main : ∀ n k : ℕ, k ≤ n →
    (T n k : ℚ) = 2 ^ (n - k) * ((n - k).factorial : ℚ) * (n.choose k : ℚ) *
      ∑ j ∈ Finset.range (n - k + 1),
        (-1 / 4 : ℚ) ^ j * ((2 * j + k).choose j : ℚ) * (n.choose (j + k) : ℚ) := by
  sorry

end OMA.S_oeis_a265649
