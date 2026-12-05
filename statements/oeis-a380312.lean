import Mathlib

/-!
# OEIS A380312: primes not reaching 3 under p -> gpf(2p-1)

Source: https://oeis.org/A380312
Credit: @max-otc

Claim: there is a constant k with a(n) ~ k * n * log n, where a is the increasing list of primes
that never reach 3 under iteration of p -> gpf(2*p-1) (offset 1).
Conventions: a n = Nat.nth S (n-1) for n ≥ 1; gpf is the largest prime factor.
Not stated here: the vague guess 'perhaps k ≈ 4.51'.
-/

namespace OMA.S_oeis_a380312

/-- Greatest prime factor of `2*p-1`. -/
def f (p : ℕ) : ℕ := (Nat.primeFactors (2 * p - 1)).sup id

/-- Primes whose orbit under `f` never hits 3. -/
def S : Set ℕ := {p | p.Prime ∧ ∀ k : ℕ, f^[k] p ≠ 3}

/-- The sequence, with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth S (n - 1)

theorem main : ∃ k : ℝ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => k * n * Real.log n) := by
  sorry

end OMA.S_oeis_a380312
