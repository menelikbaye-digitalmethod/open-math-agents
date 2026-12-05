import Mathlib

/-!
# OEIS A381850: primes p preceded and followed by primes whose difference is less than 2*log(p)

Source: https://oeis.org/A381850
Credit: @max-otc

Claim: the limit of n / PrimePi(a(n)) as n tends to infinity is 1 - 3/e^2.
Conventions: offset 1. a(n) is the n-th prime p = prime(k), k ≥ 2, with prime(k+1) - prime(k-1) < 2*log p. It is implemented as Nat.nth of the predicate at index n-1. The prime p = 2 has no preceding prime and is excluded.
-/

namespace OMA.S_oeis_a381850

/-- p is prime, has a preceding prime, and (next prime) - (previous prime) < 2 * log p. -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ 1 ≤ Nat.count Nat.Prime p ∧
  ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) : ℝ)
    - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ)) < 2 * Real.log (p : ℝ)

/-- The OEIS sequence with offset 1: a n is the n-th term. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
      Filter.atTop (nhds (1 - 3 / Real.exp 1 ^ 2)) := by
  sorry

end OMA.S_oeis_a381850
