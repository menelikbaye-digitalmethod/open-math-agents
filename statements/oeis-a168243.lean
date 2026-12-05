import Mathlib

/-!
# A168243: Expansion of e.g.f. Product_{i>=1} (1 + x^i)^(1/i).

Source: https://oeis.org/A168243
Credit: @jsnider3

Formalizes the conjecture of Vaclav Kotesovec (Sep 10 2018) recorded in A168243:
log(a(n)/n!) ~ (log(2) - 1) * log(n).

Conventions:
* `c n` is a(n)/n!, the coefficient of x^n in the ordinary power series Product_{i>=1} (1 + x^i)^(1/i).
  Taking logarithms, log Product_{i>=1} (1 + x^i)^(1/i) = Sum_{i>=1} (1/i) Sum_{m>=1} (-1)^(m+1) x^(i*m)/m
  = Sum_{n>=1} b(n) x^n/n, where b(n) = Sum_{m | n} (-1)^(m+1) is the number of odd divisors of n
  minus the number of even divisors (A048272), as in the entry's formula
  E.g.f.: exp(Sum_{n>=1} A048272(n)*x^n/n). Differentiating A = exp(Sum b(n) x^n/n) gives
  x A' = (Sum b(n) x^n) A, i.e. c(0) = 1 and n c(n) = Sum_{k=1..n} b(k) c(n-k), which is the
  recursion used for `c` (written for n + 1 with the summation index shifted by one).
* With this recursion, n! * c(n) for n = 0, ..., 12 gives the listed terms
  1, 1, 1, 5, 11, 59, 439, 2659, 13705, 160649, 2009681, 16966421, 183312931.
* `Real.log` is the natural logarithm (the listed terms, hence the c(n), are positive). `~` is read
  as: the ratio of the two sides tends to 1.
-/

namespace OMA.S_oeis_a168243

/-- A048272: the number of odd divisors of k minus the number of even divisors of k. -/
def b (k : ℕ) : ℤ :=
  ((k.divisors.filter Odd).card : ℤ) - ((k.divisors.filter Even).card : ℤ)

/-- c(n) = a(n)/n!, from c(0) = 1 and n c(n) = Sum_{k=1..n} b(k) c(n-k). -/
def c : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1), (b (k + 1) : ℚ) * c (n - k)) / (n + 1)

/-- Kotesovec's conjecture recorded in A168243: log(a(n)/n!) ~ (log(2) - 1) * log(n). -/
theorem main :
    Filter.Tendsto (fun n : ℕ => Real.log (c n : ℝ) / ((Real.log 2 - 1) * Real.log n))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a168243
