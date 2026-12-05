import Mathlib

/-!
# OEIS A093343: a(n) ~ A224888(n) (Ordowski conjecture)

Source: https://oeis.org/A093343

Credit: @max-otc

Claim: the n-th prime of the form (prime(k)^2 + prime(k+1)^2)/2 (A093343) is asymptotically
equivalent to the n-th prime of the form p^2 + (q-p)^2 with p, q consecutive primes (A224888).
Conventions: both sequences have offset 1 and are the increasing enumerations of their sets
(Nat.nth is 0-indexed, so term n is nth at n-1). Equivalence is a(n)/b(n) -> 1.
-/

namespace OMA.S_oeis_a093343

/-- k is prime and equals (p^2+q^2)/2 for consecutive primes p, q (exact division). -/
def P1 (k : ℕ) : Prop :=
  k.Prime ∧ ∃ m : ℕ, 2 * k = (Nat.nth Nat.Prime m) ^ 2 + (Nat.nth Nat.Prime (m + 1)) ^ 2

/-- k is prime and equals p^2 + (q-p)^2 for consecutive primes p, q. -/
def P2 (k : ℕ) : Prop :=
  k.Prime ∧ ∃ m : ℕ, k = (Nat.nth Nat.Prime m) ^ 2 +
    (Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m) ^ 2

/-- A093343 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P1 (n - 1)

/-- A224888 with offset 1. -/
noncomputable def b (n : ℕ) : ℕ := Nat.nth P2 (n - 1)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a093343
