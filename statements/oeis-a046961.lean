import Mathlib

/-!
# A046961: Bessel function Y_0(n) is a monotonically decreasing positive sequence

Source: https://oeis.org/A046961
Credit: @Andyi955

OEIS A046961 (offset 0) is the greedy sequence of positive integers `a(0) = 1, a(1) = 10,
a(2) = 26, a(3) = 29, a(4) = 70, a(5) = 73, a(6) = 117, a(7) = 161, a(8) = 183, a(9) = 893, ...`
along which the Bessel function of the second kind of order zero, `Y_0(x)`, forms a strictly
decreasing sequence of positive numbers: `a(0) = 1`, and for each `n`, `a(n + 1)` is the smallest
integer `m > a(n)` such that `0 < Y_0(m) < Y_0(a(n))`.

Chai Wah Wu (Mar 05 2021) conjectured that `a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 9`
(equivalently, given the initial terms `a(0)..a(9) = 1, 10, 26, 29, 70, 73, 117, 161, 183, 893`,
that the generating function is
`(688*x^9 - 22*x^8 + 41*x^6 - 38*x^5 + 38*x^4 - 13*x^3 + 7*x^2 + 8*x + 1) / (x - 1)^2`).

## Encoding

* `besselJ0 x` is the Bessel function of the first kind of order zero,
  `J_0(x) = ∑' k : ℕ, (-1)^k * (x / 2)^(2 * k) / (k!)^2`.
* `besselY0 x` is the Bessel function of the second kind of order zero (Weber/Neumann function),
  defined for `x > 0` by the standard series representation (DLMF 10.8.2):
  `Y_0(x) = (2 / π) * ((log (x / 2) + γ) * J_0(x) - ∑' k : ℕ, (-1)^k * H_k * (x / 2)^(2 * k) / (k!)^2)`,
  where `γ = Real.eulerMascheroniConstant` and `H_k = harmonic k`.
* `a046961` is defined recursively with `a046961 0 = 1` and `a046961 (n + 1)` as the `sInf` in `ℕ`
  of `{m : ℕ | a046961 n < m ∧ 0 < besselY0 m ∧ besselY0 m < besselY0 (a046961 n)}`.
* The recurrence `a(n) = 2 * a(n - 1) - a(n - 2)` for `n > 9` is written without `ℕ`-subtraction
  truncation as `a046961 n + a046961 (n - 2) = 2 * a046961 (n - 1)`.
-/

namespace OMA.S_oeis_a046961

/-- The Bessel function of the first kind of order zero,
`J_0(x) = ∑_{k=0}^∞ (-1)^k (x / 2)^(2k) / (k!)^2`. -/
noncomputable def besselJ0 (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- The Bessel function of the second kind of order zero (Weber/Neumann function),
`Y_0(x) = (2 / π) ((log (x / 2) + γ) J_0(x) - ∑_{k=0}^∞ (-1)^k H_k (x / 2)^(2k) / (k!)^2)`. -/
noncomputable def besselY0 (x : ℝ) : ℝ :=
  (2 / Real.pi) *
    ((Real.log (x / 2) + Real.eulerMascheroniConstant) * besselJ0 x -
      ∑' k : ℕ, (-1 : ℝ) ^ k * (harmonic k : ℝ) * (x / 2) ^ (2 * k) /
        ((Nat.factorial k : ℝ) ^ 2))

/-- OEIS A046961 (offset 0): `a(0) = 1`, and `a(n + 1)` is the smallest integer `m > a(n)` such
that `0 < Y_0(m) < Y_0(a(n))`. -/
noncomputable def a046961 : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      sInf {m : ℕ | a046961 n < m ∧ 0 < besselY0 m ∧ besselY0 m < besselY0 (a046961 n)}

/-- Conjecture of Chai Wah Wu (Mar 05 2021) for OEIS A046961:
`a(n) = 2 * a(n - 1) - a(n - 2)` for all `n > 9`. -/
theorem main : ∀ n > 9, a046961 n + a046961 (n - 2) = 2 * a046961 (n - 1) := by
  sorry

end OMA.S_oeis_a046961
