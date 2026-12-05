import Mathlib

/-!
# Recursion for A014307

Source: https://mathoverflow.net/questions/496666
Credit: @marcusbuffett

Question (MathOverflow 496666, 2025). Let `b(n,m)` be the integer sequences whose exponential
generating function is `B_m(x) = (exp(x) / (m - (m-1) exp(x)))^(1/m)`; for `m = 2` this is
A014307, with e.g.f. `sqrt(exp(x) / (2 - exp(x)))`. Let `R(n,k,m)` be the integers with
`R(n,k,m) = m R(n,0,m) - sum_{j=0}^{k-1} R(n-1,j,m)`, `R(n,0,m) = sum_{j=0}^{n-1} R(n-1,j,m)` and
`R(0,0,m) = 1`. The asker conjectures that `A014307(n) = R(n,0,2)`, and more generally that
`b(n,m) = R(n,0,m)` for every `m`, and asks for a proof.

`main` states the general conjecture for every positive integer `m` (the case `m = 2` is the
conjecture about A014307).

Conventions:
* `R m n k` is `R(n,k,m)`. Row `n` of the triangle is `R(n,0), ..., R(n,n)`; the recurrence is
  applied for `n ≥ 1`, and `R(n,0)` only uses the entries `R(n-1,j)` with `j ≤ n-1`. The values
  `R 0 k` for `k ≥ 1` (outside row `0`) are set to `0` and are never used by `R(n,0)`.
* `B_m` is a formal power series over `ℚ`. Since `m - (m-1) exp(x)` has constant term `1`, the
  equation `B_m = (exp(x) / (m - (m-1) exp(x)))^(1/m)` with `B_m(0) = 1` is stated as
  `B_m ^ m * (m - (m-1) exp(x)) = exp(x)` with constant coefficient `1`. `main` asserts that such
  a series exists and that every such series has `n! [x^n] B_m = R(n,0,m)`.
-/

namespace OMA.S_mo_496666

open PowerSeries

/-- The triangle `R(n,k,m)`: `R(0,0) = 1`, `R(n,0) = sum_{j<n} R(n-1,j)` and
`R(n,k) = m R(n,0) - sum_{j<k} R(n-1,j)` for `k ≥ 1`. -/
def R (m : ℤ) : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ∑ j ∈ Finset.range (n + 1), R m n j
  | n + 1, k + 1 =>
      m * (∑ j ∈ Finset.range (n + 1), R m n j) - ∑ j ∈ Finset.range (k + 1), R m n j

/-- `B` is an e.g.f. `(exp(x) / (m - (m-1) exp(x)))^(1/m)`: constant term `1` and
`B ^ m * (m - (m-1) exp(x)) = exp(x)`. -/
def IsEGF (m : ℕ) (B : PowerSeries ℚ) : Prop :=
  constantCoeff B = 1 ∧ B ^ m * (C (m : ℚ) - C ((m : ℚ) - 1) * exp ℚ) = exp ℚ

/-- For every positive integer `m`, the sequence `b(n,m)` with e.g.f.
`(exp(x) / (m - (m-1) exp(x)))^(1/m)` equals `R(n,0,m)`. -/
theorem main : ∀ m : ℕ, 1 ≤ m →
    (∃ B : PowerSeries ℚ, IsEGF m B) ∧
      ∀ B : PowerSeries ℚ, IsEGF m B →
        ∀ n : ℕ, (n.factorial : ℚ) * coeff n B = (R m n 0 : ℚ) := by
  sorry

end OMA.S_mo_496666
