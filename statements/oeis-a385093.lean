import Mathlib

/-!
# OEIS A385093: primes between gaps with quotient in (2, 3)

Source: https://oeis.org/A385093
Credit: @max-otc

Claim: with a(n) the n-th prime p (offset 1) whose previous gap g1 = p - prevprime(p) and next gap g2 = nextprime(p) - p satisfy 2 < max(g1,g2)/min(g1,g2) < 3, we have n / PrimePi(a(n)) tending to 1/6 as n tends to infinity.
Conventions: the ratio condition is written as 2*min < max and max < 3*min. The sequence is a(n) = Nat.nth P (n-1) for n ≥ 1, and the limit is over n ≥ 1 (real division).
-/

namespace OMA.S_oeis_a385093

/-- p is prime with neighbouring primes q < p < r (nothing prime strictly between), and the gap quotient is strictly between 2 and 3. -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q ∈ Finset.range p, ∃ r ∈ Finset.range (2 * p),
    q.Prime ∧ r.Prime ∧ q < p ∧ p < r ∧
    (∀ m ∈ Finset.Ioo q p, ¬ m.Prime) ∧ (∀ m ∈ Finset.Ioo p r, ¬ m.Prime) ∧
    2 * min (p - q) (r - p) < max (p - q) (r - p) ∧
    max (p - q) (r - p) < 3 * min (p - q) (r - p)

instance : DecidablePred P := by
  unfold P
  infer_instance

/-- The sequence A385093 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
    Filter.atTop (nhds (1 / 6)) := by
  sorry

end OMA.S_oeis_a385093
