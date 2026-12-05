import Mathlib

/-!
# OEIS A292306: a(n) = [x^n] Product_{k>=1} (1 + n^n x^k)

Source: https://oeis.org/A292306

Credit: @max-otc

Claim: log(a(n)) ~ (sqrt(2)*n^(3/2) - n/2)*log(n) as n tends to infinity (Kotesovec's conjecture).
Conventions: offset 0. a(n) is the sum, over partitions of n into distinct parts, of (n^n)^(number of parts). For n = 0 this gives a(0) = 1.
The asymptotic claim is stated as Asymptotics.IsEquivalent at atTop, with real-valued log.
-/

namespace OMA.S_oeis_a292306

/-- `a n` is the coefficient of `x^n` in `∏_{k≥1} (1 + n^n x^k)`, i.e. the sum over partitions of `n`
into distinct parts of `(n^n)^(number of parts)`. -/
def a (n : ℕ) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup),
    (n ^ n) ^ p.parts.card

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (a n : ℝ))
    (fun n : ℕ => (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) - (n : ℝ) / 2) * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a292306
