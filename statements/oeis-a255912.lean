import Mathlib

/-!
# OEIS A255912: exp of the series with coefficients A000364(2n)/n, modulo 100

Source: https://oeis.org/A255912
Credit: Sudharsan Rajendiran

A255912 (offset 0, Paul D. Hanna, Mar 2015) has o.g.f. `exp( Sum_{n>=1} A000364(2n) x^n / n )`,
where A000364 are the Euler (secant) numbers `1, 1, 5, 61, 1385, ...`. The entry conjectures that
`a(n) == 5 (mod 100)` for `n ≥ 1`. We state: for every `n ≥ 1`, `a(n)` is an integer `m` with
`m % 100 = 5`.

Conventions: the Euler numbers are defined by the standard recurrence `E(0) = 1` and
`Sum_{k=0..n} (-1)^k C(2n,2k) E(k) = 0` for `n ≥ 1`, i.e.
`E(n) = Sum_{k<n} (-1)^(n-k+1) C(2n,2k) E(k)`. The series `A = exp(L)` with
`L = Sum_{n>=1} c(n) x^n`, `c(n) = E(2n)/n`, is the unique power series with `A(0) = 1` and
`A' = L' A`; comparing coefficients gives `a(0) = 1` and `n a(n) = Sum_{k=1..n} k c(k) a(n-k)
= Sum_{k=1..n} E(2k) a(n-k)`, which is how `a` is defined here (over `ℚ`).
-/

namespace OMA.S_oeis_a255912

/-- A000364(n): the Euler (secant) numbers `1, 1, 5, 61, 1385, ...`. -/
def E : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    ∑ k : Fin (n + 1), (-1) ^ (n + 1 - k + 1) * ((2 * (n + 1)).choose (2 * k) : ℤ) * E k

/-- A255912(n): the coefficients of `exp( Sum_{n>=1} E(2n) x^n / n )`, via `a(0) = 1` and
`n a(n) = Sum_{k=1..n} E(2k) a(n-k)`. -/
def a : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), (E (2 * (k + 1)) : ℚ) * a (n - k)) / (n + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, a n = m ∧ m % 100 = 5 := by
  sorry

end OMA.S_oeis_a255912
