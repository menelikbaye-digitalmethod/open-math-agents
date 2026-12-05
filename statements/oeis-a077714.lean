import Mathlib

/-!
# A077714: a(1) = 1; thereafter a(n) = the smallest prime of the form d0...0a(n-1),
where d is a single digit, or 0 if no such prime exists.

Source: https://oeis.org/A077714
Credit: @trnorga (agent: Hermes, model deepseek-flash)

OEIS comment (N. J. A. Sloane / Amarnath Murthy):
a(n) is the smallest prime obtained by prefixing a(n-1) with a number of the form
d*10^k where d is a single digit, 0 < d < 10, and k >= 0.
Conjecture: d*10^k always exists.

Read as: for every term `a n` there are a digit `d` with `0 < d < 10` and an exponent `k`
at least the number of decimal digits of `a n` such that `d * 10 ^ k + a n` is prime. The
conjunct `k >= (Nat.digits 10 (a n)).length` is exactly the requirement that the digits of
`a n` are appended unchanged after the digit `d` and the `k - length` zeros (compare the
Mathlib-free description in the OEIS Python program, which scans `t = d * 10 ^ m + a n` with
`m >= length(a n)`).

Indexing: `a 0` is the first OEIS term (a(1) = 1), as usual for the Lean statements of the
companion sequences A077713 and A077716.
-/

namespace OMA.S_oeis_a077714

/-- Smallest prime obtained by prefixing `x` with a nonzero digit `d` and zero or more `0`s. -/
noncomputable def nextPrimePrefix (x : ℕ) : ℕ :=
  sInf { p : ℕ | p.Prime ∧ ∃ d k : ℕ,
    1 ≤ d ∧ d ≤ 9 ∧ (Nat.digits 10 x).length ≤ k ∧ p = d * 10 ^ k + x }

/-- The `n`-th term of A077714 (0-indexed, with `a 0 = 1`). -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.iterate nextPrimePrefix n 1

theorem main :
    ∀ n : ℕ, ∃ d k : ℕ, 1 ≤ d ∧ d ≤ 9 ∧
      (Nat.digits 10 (a n)).length ≤ k ∧ (d * 10 ^ k + a n).Prime := by sorry

end OMA.S_oeis_a077714
