import Mathlib

/-!
# Transcendence of the sum of reciprocals of the strict partition function (OEIS A237515)

Source: https://oeis.org/A237515
Credit: @max-otc

Claim (conjecture of Zhi-Wei Sun): the number Sum_{n>=1} 1/q(n) is transcendental over ℚ,
where q(n) is the number of partitions of n into distinct parts (A000009).
Conventions: q(n) is counted via Nat.Partition n with Nodup parts; the sum runs over n ≥ 1
(written as n+1 for n ≥ 0), as a tsum in ℝ.
-/

namespace OMA.S_oeis_a237515

/-- Number of partitions of `n` into distinct parts. -/
def q (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup)).card

theorem main : Transcendental ℚ (∑' n : ℕ, (1 : ℝ) / (q (n + 1) : ℝ)) := by
  sorry

end OMA.S_oeis_a237515
