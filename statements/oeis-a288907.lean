import Mathlib

/-!
# OEIS A288907: primes whose gaps to both neighbouring primes are less than log p

Source: https://oeis.org/A288907
Credit: @max-otc

Claim: with a(n) the n-th prime p (offset 1) whose distance to the previous prime and to the next prime is
less than log p, we have n / pi(a(n)) tending to (1 - 1/e)^2 as n tends to infinity.
Conventions: a(n) = Nat.nth P (n-1). A prime p is in the sequence iff some prime q < p has p - q < log p
and some prime r > p has r - p < log p (the nearest neighbours are then at least as close).
The prime 2 has no previous prime and is excluded.
-/

namespace OMA.S_oeis_a288907

/-- Membership predicate: p is prime, with a smaller prime and a larger prime each at distance less than log p. -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ (∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℝ) - q) < Real.log p) ∧
    (∃ r : ℕ, r.Prime ∧ p < r ∧ ((r : ℝ) - p) < Real.log p)

/-- The sequence A288907 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
    Filter.atTop (nhds ((1 - Real.exp (-1)) ^ 2)) := by
  sorry

end OMA.S_oeis_a288907
