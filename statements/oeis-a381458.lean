import Mathlib

/-!
# OEIS A381458: primes p with p/prevprime(p) < 1 + 1/PrimePi(p)

Source: https://oeis.org/A381458
Credit: @max-otc

Claim: with a(n) the n-th term (offset 1), the limit of n / PrimePi(a(n)) as n → ∞ equals 3/5.
Conventions: p = 2 has no previous prime, so it is excluded (prevPrime 2 = 0 makes the inequality fail).
a(n) = Nat.nth P (n-1) for n ≥ 1. The inequality p/q < 1 + 1/k is written
in the equivalent cross-multiplied form p*k < q*(k+1) (q, k positive).
-/

namespace OMA.S_oeis_a381458

/-- The previous prime of p, computed as the largest prime at most p-1 (0 if none). -/
def prevPrime (p : ℕ) : ℕ := Nat.findGreatest Nat.Prime (p - 1)

/-- Primes p with p / prevprime(p) < 1 + 1 / PrimePi(p), as p * PrimePi(p) < prevprime(p) * (PrimePi(p) + 1). -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ p * Nat.primeCounting p < prevPrime p * (Nat.primeCounting p + 1)

instance : DecidablePred P := fun p => by unfold P; infer_instance

/-- The sequence A381458 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
      Filter.atTop (nhds (3 / 5 : ℝ)) := by
  sorry

end OMA.S_oeis_a381458
