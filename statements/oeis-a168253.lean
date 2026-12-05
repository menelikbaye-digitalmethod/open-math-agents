import Mathlib

/-!
# OEIS A168253: smallest prime q whose gap ratio has denominator n

Source: https://oeis.org/A168253
Credit: @max-otc

a(n) is the smallest prime q, with previous prime p and next prime r, such that the fraction (q-p)/(r-q), in lowest terms, has denominator n. It is 0 if no such prime exists.
Conventions: offset 1; q must have a previous prime, so q ≥ 3; the sInf of the empty set in ℕ is 0, which gives the '0 if none' case.
The conjecture stated is that a(n) > 0 for all n ≥ 1.
-/

namespace OMA.S_oeis_a168253

/-- q is prime with q ≥ 3 and the reduced fraction (q-p)/(r-q) has denominator n,
where p is the previous prime and r is the next prime. -/
def good (n q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧
  (((q - Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1) : ℕ) : ℚ) /
    ((Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1) - q : ℕ) : ℚ)).den = n

/-- A168253: the smallest such prime, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ := sInf {q | good n q}

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a168253
