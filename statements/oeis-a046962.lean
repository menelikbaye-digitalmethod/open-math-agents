import Mathlib

/-!
# A046962: Bessel function |J_0(n)| is a monotonically decreasing positive sequence

Source: https://oeis.org/A046962
Credit: @Andyi955

OEIS A046962 is the 0-indexed sequence of positive integers `a(0) = 1, a(1) = 2, a(2) = 5, ...`
recording the successive record minima of `|J_0(m)|` (staying positive), where `J_0` is the
Bessel function of the first kind of order zero:
`J_0(x) = ∑_{k=0}^∞ (-1)^k (x/2)^(2k) / (k!)^2`.

Conjecture (Chai Wah Wu, Mar 05 2021):
`a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 16`.

## Encoding

* `besselJ0 x` is the power series `∑' k : ℕ, (-1)^k * (x / 2)^(2 * k) / (k!)^2`.
* `a046962` is defined recursively with offset `0` (`a046962 0 = 1`), where `a046962 (n + 1)`
  is the least natural number `m > a046962 n` with `0 < |J_0(m)| < |J_0(a046962 n)|`.
* The linear recurrence `a(n) = 2 * a(n - 1) - a(n - 2)` for `n > 16` is written in `ℕ`
  without truncated subtraction as `a046962 n + a046962 (n - 2) = 2 * a046962 (n - 1)`.
-/

namespace OMA.S_oeis_a046962

/-- The Bessel function of the first kind of order zero,
`J_0(x) = ∑_{k=0}^∞ (-1)^k (x / 2)^(2k) / (k!)^2`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- OEIS A046962 (0-indexed): `a(0) = 1`, and for each `n`, `a(n + 1)` is the smallest
natural number `m > a(n)` such that `0 < |J_0(m)| < |J_0(a(n))|`. -/
noncomputable def a046962 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      sInf {m : ℕ | a046962 n < m ∧
        0 < |besselJ0 (m : ℝ)| ∧ |besselJ0 (m : ℝ)| < |besselJ0 (a046962 n : ℝ)|}

/-- **OEIS A046962** (Chai Wah Wu, Mar 05 2021):
`a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 16`. -/
theorem main :
    ∀ n : ℕ, 16 < n → a046962 n + a046962 (n - 2) = 2 * a046962 (n - 1) := by
  sorry

end OMA.S_oeis_a046962
