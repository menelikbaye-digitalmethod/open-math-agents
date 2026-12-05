import Mathlib

/-!
# A276513: smallest k > 1 such that Sum_{p | k} 0.p = n

Source: https://oeis.org/A276513
Author of the entry: Jaroslav Krizek, Sep 14 2016.

Conjecture (from the entry): "Conjecture: a(4) = 730610790; Sum_{p|730610790} 0.p =
0.2 + 0.3 + 0.5 + 0.7 + 0.13 + 0.31 + 0.89 + 0.97 = 4."

Formalization notes.
* Offset 1. Following the entry, 0.p is the decimal fraction obtained by writing p after the
  decimal point, i.e. p / 10^(number of decimal digits of p); for example 0.11 = 11/100.
  The number of decimal digits of p is `(Nat.digits 10 p).length`.
* `s k` is Sum_{p | k} 0.p over the distinct prime divisors p of k (`Nat.primeFactors`),
  computed in the rationals (this is A276651(k)/A276652(k)).
* `a n` is the smallest k > 1 with `s k = n`, written as `sInf` of that set.
* The conjecture is the single claim a(4) = 730610790.
-/

namespace OMA.S_oeis_a276513

/-- 0.p : the decimal fraction obtained by writing p after the decimal point. -/
def frac (p : ℕ) : ℚ := (p : ℚ) / 10 ^ (Nat.digits 10 p).length

/-- Sum_{p | k} 0.p over the distinct prime divisors of k. -/
def s (k : ℕ) : ℚ := ∑ p ∈ k.primeFactors, frac p

/-- A276513(n): the smallest k > 1 with Sum_{p | k} 0.p = n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | 1 < k ∧ s k = n}

theorem main : a 4 = 730610790 := by
  sorry

end OMA.S_oeis_a276513
