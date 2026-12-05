import Mathlib

/-!
# A243364: Primes whose reverse concatenation of divisors (A176558) contains all the digits 1-9 exactly once; the number of digits 0 is arbitrary (in base 10).

Source: https://oeis.org/A243364
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A243364 (Jaroslav Krizek, Jun 04 2014): Conjecture:
sequence is infinite.

Conventions:
* The sequence has offset 1 (data 23456789, 23458679, 23459687, 23465789, 23465987, 23469587,
  23475869, 23478569, 23489657, 23495867, 23496587, 23498567, ...).
* The divisors of a prime p are 1 and p, and their reverse concatenation (A176558, divisors in
  decreasing order) is the decimal number formed by the digits of p followed by 1. It contains all
  the digits 1-9 exactly once (the number of digits 0 being arbitrary) when p has no digit 1 and
  each of the digits 2, ..., 9 exactly once (`List.count` on `Nat.digits 10 p`).
-/

namespace OMA.S_oeis_a243364

/-- The conjecture recorded in A243364. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ (Nat.digits 10 p).count 1 = 0 ∧
    ∀ d : ℕ, 2 ≤ d → d ≤ 9 → (Nat.digits 10 p).count d = 1} := by
  sorry

end OMA.S_oeis_a243364
