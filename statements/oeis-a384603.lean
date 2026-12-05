import Mathlib

/-!
# OEIS A384603: primes whose neighbouring prime gaps have quotient less than 2

Source: https://oeis.org/A384603
Credit: @max-otc

Claim: with a(n) the n-th prime p ≥ 3 whose two neighbouring gaps satisfy max / min < 2, the ratio n / PrimePi(a(n)) tends to 1/3 as n tends to infinity.
Conventions: offset 1, so a(1) = 5. The prime 2 is excluded because it has no previous prime. The quotient condition max/min < 2 is stated as max < 2 * min in ℕ, which is equivalent because both gaps are positive.
-/

namespace OMA.S_oeis_a384603

/-- `p` is prime, `p ≥ 3`, and the gaps to the previous and next prime have max < 2 * min. -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧
    max (p - Nat.nth Nat.Prime (Nat.primeCounting p - 2))
        (Nat.nth Nat.Prime (Nat.primeCounting p) - p) <
      2 * min (p - Nat.nth Nat.Prime (Nat.primeCounting p - 2))
        (Nat.nth Nat.Prime (Nat.primeCounting p) - p)

/-- The sequence a(n), n ≥ 1: the n-th number satisfying `P`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
    Filter.atTop (nhds (1 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a384603
