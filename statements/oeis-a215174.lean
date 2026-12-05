import Mathlib

/-!
# OEIS A215174: least term of A214723 with n distinct prime divisors

Source: https://oeis.org/A215174
Credit: @max-otc

Claim: (1) a(n) > 0 for every n ≥ 1; (2) a(n) ≡ 0 (mod 10) for every n ≥ 3.
Conventions: offset 1. A214723 is the set of numbers p^2+q^2 with p ≤ q primes, in exactly one way.
a(n) is the least such number with n distinct prime divisors, and 0 if none exists (sInf ∅ = 0 in ℕ).
-/

namespace OMA.S_oeis_a215174

/-- `n` is a term of A214723: exactly one pair of primes `p ≤ q` with `p^2 + q^2 = n`. -/
def IsA214723 (n : ℕ) : Prop :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
      pq.1 ^ 2 + pq.2 ^ 2 = n)).card = 1

/-- A215174: least term of A214723 with `n` distinct prime divisors, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | IsA214723 m ∧ m.primeFactors.card = n}

theorem main : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧ (∀ n : ℕ, 3 ≤ n → a n % 10 = 0) := by
  sorry

end OMA.S_oeis_a215174
