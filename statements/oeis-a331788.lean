import Mathlib

/-!
# A331788: a(n) is the smallest m such that for any N, at least one of S(N), S(N+1), ..., S(N+m-1) is divisible by n, where S(N) is the sum of digits of N.

Source: https://oeis.org/A331788
Credit: @ivillar

Status: known result (the entry marks Barker's conjecture as correct; it follows from the formula
for a(n) recorded in the entry, whose proof is referred to A331787).

A331788 (offset 1, Jianing Song, Jan 25 2020): data 1, 3, 3, 7, 9, 9, 13, 15, 9, 19, 39, 39, 79,
99, 99, 139, 159, 99, 199, ...

Formula section of the entry:
If n = 9*s + t, 1 <= t <= 9, then a(n) = 10^s*(2*t-gcd(t,9)+1) - 1. See A331787 for a proof of
the formula in base b.
Conjectures from Colin Barker, Jan 26 2020:
(1) G.f.: x*(1 + 2*x + 4*x^3 + 2*x^4 + 4*x^6 + 2*x^7 - 6*x^8) / ((1 - x)*(1 - 10*x^9)).
(2) a(n) = a(n-1) + 10*a(n-9) - 10*a(n-10) for n>10.
[This conjecture is correct.]

Formalization: a(n) is defined by the recorded formula (proved in A331787), with
s = (n - 1) / 9 and t = (n - 1) mod 9 + 1, so that n = 9 s + t and 1 ≤ t ≤ 9 for n ≥ 1; values
in ℤ. It reproduces all 49 terms of the data (n = 1..49). (1) is the g.f. Sum_{n>=1} a(n) x^n,
stated with the denominator cleared as an identity of formal power series over ℤ (the
coefficient of x^0 is 0; the formula is not used at n = 0). (2) is stated for n ≥ 11. `main` is
the conjunction.
-/

namespace OMA.S_oeis_a331788

open PowerSeries

/-- The formula of the entry: a(n) = 10^s*(2*t - gcd(t,9) + 1) - 1 for n = 9*s + t, 1 ≤ t ≤ 9. -/
def a (n : ℕ) : ℤ :=
  10 ^ ((n - 1) / 9) *
      (2 * (((n - 1) % 9 + 1 : ℕ) : ℤ) - (Nat.gcd ((n - 1) % 9 + 1) 9 : ℤ) + 1) - 1

/-- Barker's g.f. and recurrence for A331788. -/
theorem main :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 - X) * (1 - 10 * X ^ 9)) =
      X * (1 + 2 * X + 4 * X ^ 3 + 2 * X ^ 4 + 4 * X ^ 6 + 2 * X ^ 7 - 6 * X ^ 8)) ∧
    (∀ n : ℕ, 11 ≤ n → a n = a (n - 1) + 10 * a (n - 9) - 10 * a (n - 10)) := by
  sorry

end OMA.S_oeis_a331788
