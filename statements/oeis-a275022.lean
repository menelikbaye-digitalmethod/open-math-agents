import Mathlib

/-!
# OEIS A275022: Prime pairs at distance six after greedy deletions

Source: https://oeis.org/A275022

Remove 2 and 3. The entry's program scans the remaining primes in
increasing order, first removing pairs at distance 2, then pairs at
distance 4, then retaining the endpoints of pairs at distance 6.
Within a pass, an endpoint is consumed as soon as its pair is selected.
The conjecture says that there are infinitely many retained primes and
their reciprocals have a convergent sum.
-/

namespace OMA.S_oeis_a275022

/-- Whether p is selected as the lower endpoint in the pass for this gap. -/
def Selected (s : Set ℕ) (gap p : ℕ) : Prop :=
  if _h : 0 < gap ∧ gap ≤ p then
    p ∈ s ∧ p + gap ∈ s ∧ ¬ Selected s gap (p - gap)
  else p ∈ s ∧ p + gap ∈ s
termination_by p
decreasing_by exact Nat.sub_lt (lt_of_lt_of_le _h.1 _h.2) _h.1

def endpoints (s : Set ℕ) (gap : ℕ) : Set ℕ :=
  {p | Selected s gap p ∨ ∃ q : ℕ, Selected s gap q ∧ p = q + gap}

def terms : Set ℕ :=
  let primes : Set ℕ := {p | 5 ≤ p ∧ p.Prime}
  let afterTwins := primes \ endpoints primes 2
  let afterFours := afterTwins \ endpoints afterTwins 4
  endpoints afterFours 6

theorem main : Set.Infinite terms ∧
    Summable (terms.indicator fun p : ℕ => (1 : ℝ) / p) := by
  sorry

end OMA.S_oeis_a275022
