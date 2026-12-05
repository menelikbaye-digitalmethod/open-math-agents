import Mathlib

/-!
# OEIS A293190: a prime 2z^2 - 1 between consecutive perfect powers

Source: https://oeis.org/A293190 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = |{A001597(n) <= k <= A001597(n+1): 2*k^2-1 is prime}|, where
A001597 lists the perfect powers 1, 4, 8, 9, 16, 25, 27, ...

Conjecture (Zhi-Wei Sun, Oct 01 2017), part (i): a(n) > 0 for all n > 0. In
other words, for any perfect powers x^m and y^n with 0 < x^m < y^n, there is an
integer z with x^m <= z <= y^n such that 2*z^2 - 1 is prime.

Formalization notes:
* We state the "in other words" form of part (i). (Parts (ii) and (iii) of the
  entry's comment are separate conjectures and are not included.)
* A perfect power (A001597) is x^m with m ≥ 2; this includes 1 = 1^2.
* z ≥ 1 here, so `2 * z ^ 2 - 1` is the integer 2z^2 - 1.
-/

namespace OMA.S_oeis_a293190

/-- n is a perfect power x^m with m ≥ 2 (A001597). -/
def IsPerfectPower (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ x ^ m = n

/-- Between any two perfect powers 0 < a < b there is z with 2z^2 - 1 prime. -/
theorem main :
    ∀ a b : ℕ, IsPerfectPower a → IsPerfectPower b → 0 < a → a < b →
      ∃ z : ℕ, a ≤ z ∧ z ≤ b ∧ (2 * z ^ 2 - 1).Prime := by
  sorry

end OMA.S_oeis_a293190
