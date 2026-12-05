import Mathlib

/-!
# A360657: Number triangle T associated with 2-Stirling numbers and Lehmer-Comtet numbers.

Source: https://oeis.org/A360657

Let `A(n, k)` be the 2-Stirling numbers of the second kind (A143494 with column `0`
prepended: `A(n, n) = 1`, `A(n, 0) = 0` for `n > 0`, and
`A(n, k) = A(n - 1, k - 1) + (k + 1) * A(n - 1, k)` for `0 < k < n`), and let
`B = A⁻¹` be its lower-triangular matrix inverse (A049444 with column `0` prepended).
For `1 ≤ k ≤ m`, define
`T(m, k) = ∑ i ∈ Finset.range (m - k + 1), B(m - k, i) * A(m - 1 + i, m - 1)`.
We formalize the closed form (Formula 5 on OEIS A360657, proved by Sela Fried, 2026):
`(k - 1)! * T(m, k) = ∑ i ∈ Finset.range k, (-1)^i * C(k - 1, i) * (m - i)^(m - 1)`.
-/

namespace OMA.S_oeis_a360657

/-- 2-Stirling numbers of the second kind `A(n, k)` with column `0` (`A(0,0) = 1`,
`A(n, 0) = 0` for `n > 0`). -/
def A : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => A n k + ((k : ℤ) + 2) * A n (k + 1)

/-- Lower-triangular matrix inverse `B = A⁻¹`. -/
def B : ℕ → ℕ → ℤ
  | 0, c => if c = 0 then 1 else 0
  | r + 1, c =>
    if r + 1 < c then 0
    else if r + 1 = c then 1
    else - ∑ j : Fin (r + 1), if c ≤ j.1 then A (r + 1) j.1 * B j.1 c else 0
termination_by r _ => r
decreasing_by exact j.isLt

/-- Number triangle `T(m, k)` for `1 ≤ k ≤ m`. -/
def T (m k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m - k + 1), B (m - k) i * A (m - 1 + i) (m - 1)

/-- Closed form for `T(m, k)` (`1 ≤ k ≤ m`):
`(k - 1)! * T(m, k) = ∑ i = 0..k-1, (-1)^i * binom(k - 1, i) * (m - i)^(m - 1)`. -/
theorem main :
    ∀ m k : ℕ, 1 ≤ k → k ≤ m →
      ((k - 1).factorial : ℤ) * T m k =
        ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (Nat.choose (k - 1) i : ℤ) * ((m : ℤ) - i) ^ (m - 1) := by
  sorry

end OMA.S_oeis_a360657
