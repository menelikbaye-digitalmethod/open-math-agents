import Mathlib

/-!
# OEIS A384618: primes preceded and followed by gaps whose quotient exceeds 2

Source: https://oeis.org/A384618
Credit: @max-otc

Claim: with a(n) the n-th prime p (offset 1) such that max(gap before, gap after) / min(gap before, gap after) > 2, the limit of n / PrimePi(a(n)) as n tends to infinity is 2/3.
Conventions: the prime 2 is excluded, since it has no preceding prime. The ratio condition is written as max g1 g2 > 2 * min g1 g2, and a n = Nat.nth P (n-1) for n ≥ 1.
-/

namespace OMA.S_oeis_a384618

/-- Gap from a prime p down to the previous prime. -/
def gapBefore (p : ℕ) : ℕ := p - Nat.findGreatest Nat.Prime (p - 1)

/-- Gap from a prime p up to the next prime. -/
noncomputable def gapAfter (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ q.Prime} - p

/-- Primes p ≥ 3 whose surrounding gaps have quotient (larger over smaller) greater than 2. -/
def P (p : ℕ) : Prop :=
  p.Prime ∧ 3 ≤ p ∧
    2 * min (gapBefore p) (gapAfter p) < max (gapBefore p) (gapAfter p)

/-- The sequence, offset 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
      Filter.atTop (nhds (2 / 3 : ℝ)) := by
  sorry

end OMA.S_oeis_a384618
