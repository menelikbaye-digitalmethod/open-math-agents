import Mathlib

/-!
# OEIS A260951: index of least primorial P with 2*P - prime(n) prime

Source: https://oeis.org/A260951
Credit: @max-otc

Claim: if Goldbach's conjecture is true, then a(n) > 0 for all n > 2.
Conventions: offset 1; primorial indexed from 0 as in A002110 (primorial 0 = 1); the n-th prime is `Nat.nth Nat.Prime (n-1)`.
a(1) = 1, and for n ≥ 2, a(n) is the least k with 2*primorial k - prime(n) prime, or -1 if none exists.
The statement is the implication: Goldbach (every even m > 2 is a sum of two primes) implies a(n) > 0 for n > 2.
-/

namespace OMA.S_oeis_a260951

/-- The k-th primorial (A002110): product of the first k primes, with primorial 0 = 1. -/
noncomputable def primorial (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- The property that 2*primorial k - prime(n) is a prime (with the difference positive). -/
noncomputable def Good (n k : ℕ) : Prop :=
  Nat.nth Nat.Prime (n - 1) < 2 * primorial k ∧
    Nat.Prime (2 * primorial k - Nat.nth Nat.Prime (n - 1))

open Classical in
/-- A260951: a(1)=1; otherwise the least index k of a primorial with 2*primorial k - prime(n) prime, or -1. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 1 then 1
  else if h : ∃ k, Good n k then (Nat.find h : ℤ) else -1

theorem main :
    (∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) →
    ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a260951
