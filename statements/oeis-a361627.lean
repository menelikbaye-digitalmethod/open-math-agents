import Mathlib

/-!
# A361627: asymptotic conjecture a(n) ~ C*n with 5.25 < C < 5.35

Source: https://oeis.org/A361627
Credit: @max-otc

Claim: the n-th positive integer k with gcd(A007504(k), k) ≠ 1 satisfies a(n) ~ C*n for some real C with 5.25 < C < 5.35.
Conventions: offset 1, so a n = Nat.nth P (n-1), and a 0 is a junk value that does not affect the asymptotics.
A007504(k) is the sum of the first k primes, so A007504(0) = 0 and A007504(1) = 2.
-/

namespace OMA.S_oeis_a361627

/-- A007504: sum of the first k primes. -/
noncomputable def primeSum (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Positive k with gcd(A007504(k), k) ≠ 1. -/
def P (k : ℕ) : Prop := 0 < k ∧ Nat.gcd (primeSum k) k ≠ 1

/-- A361627 with offset 1: the n-th term is the (n-1)-th element, counting from 0, of the set where P holds. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : ∃ C : ℝ, 5.25 < C ∧ C < 5.35 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a361627
