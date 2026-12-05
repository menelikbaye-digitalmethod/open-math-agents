import Mathlib

/-!
# Conjectured initial values of Inkeri's primality test for Fermat numbers

Source: https://mathoverflow.net/questions/300638
Credit: @JeremyDevs

Question (MathOverflow 300638, 2018). Inkeri's primality test: the Fermat number
`F_m = 2^{2^m} + 1` (`m ≥ 2`) is prime if and only if `F_m` divides the term `v_{2^m - 2}` of the
series `v_0 = 8`, `v_i = v_{i-1}^2 - 2`. Claim: let `a_n = 62 a_{n-1} - a_{n-2}` with `a_1 = 8`
and `a_2 = 488`, and let `b_n = 482 b_{n-1} - b_{n-2}` with `b_1 = 22` and `b_2 = 10582`; then
each member of the sequences `{a_n}` and `{b_n}` can be used as an initial value `v_0` for
Inkeri's test. Can you provide a proof or a counterexample?

`main` states the claim.

Conventions:
* `a, b : ℕ → ℤ` are 0-based (`a 0 = a_1 = 8`, `b 0 = b_1 = 22`); `v v0 i` is the term `v_i` of
  the series started at `v_0 = v0`.
* "Can be used as an initial value" means the equivalence of the test holds for every `m ≥ 2`.
-/

namespace OMA.S_mo_300638

/-- `a_1 = 8, a_2 = 488, a_n = 62 a_{n-1} - a_{n-2}` (0-based). -/
def a : ℕ → ℤ
  | 0 => 8
  | 1 => 488
  | n + 2 => 62 * a (n + 1) - a n

/-- `b_1 = 22, b_2 = 10582, b_n = 482 b_{n-1} - b_{n-2}` (0-based). -/
def b : ℕ → ℤ
  | 0 => 22
  | 1 => 10582
  | n + 2 => 482 * b (n + 1) - b n

/-- The series `v_0 = v0`, `v_i = v_{i-1}^2 - 2`. -/
def v (v0 : ℤ) : ℕ → ℤ
  | 0 => v0
  | i + 1 => v v0 i ^ 2 - 2

/-- Every `a_n` and every `b_n` works as the initial value of Inkeri's test for all Fermat
numbers `F_m`, `m ≥ 2`. -/
theorem main : ∀ n m : ℕ, 2 ≤ m →
    ((2 ^ 2 ^ m + 1).Prime ↔ ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ v (a n) (2 ^ m - 2)) ∧
    ((2 ^ 2 ^ m + 1).Prime ↔ ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ v (b n) (2 ^ m - 2)) := by
  sorry

end OMA.S_mo_300638
