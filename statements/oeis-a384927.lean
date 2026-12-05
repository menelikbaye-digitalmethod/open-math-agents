import Mathlib

/-!
# OEIS A384927: maximum size of a subset of {1..n} with t + u ∤ t*u for distinct t, u

Source: https://oeis.org/A384927
Credit: @max-otc

a(n) is the maximum size of a subset S of {1, ..., n} such that for any distinct t, u in S, t + u does not divide t*u.
Offset 1, so a(n) is defined for n ≥ 1 (the definition also gives a(0) = 0).
Claim (conjecture): the limit of a(n)/n as n tends to infinity is 1/2.
-/

namespace OMA.S_oeis_a384927

/-- a n is the maximum cardinality of a subset S of {1..n} such that for all distinct t, u in S, t + u does not divide t * u. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter
    (fun S : Finset ℕ => ∀ t ∈ S, ∀ u ∈ S, t ≠ u → ¬ (t + u ∣ t * u))).sup Finset.card

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a384927
