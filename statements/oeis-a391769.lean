import Mathlib

/-!
# OEIS A391769: growth rate of gaps in Collatz level sets

[Source](https://oeis.org/A391769)
[Companion growth-rate conjecture](https://oeis.org/A005186)

For each step bound, form the set of positive starting values that reach one
within that many ordinary Collatz steps. Count the gaps between consecutive
runs in the ordered set. The conjecture gives the limiting ratio of successive
gap counts.
-/

namespace OMA.S_oeis_a391769

/-- The ordinary Collatz map, with an odd step counted separately from halving. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

def reachesOne (n x : ℕ) : Prop :=
  0 < x ∧ ∃ j ≤ n, (step^[j]) x = 1

/-- A gap starts at a valid value with a missing successor and a later valid value. -/
noncomputable def gapCount (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ | reachesOne n x ∧ ¬ reachesOne n (x + 1) ∧
    ∃ y : ℕ, x < y ∧ reachesOne n y}

/-- The ratios tend to the same proposed constant as in A005186. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (gapCount (n + 1) : ℝ) / gapCount n)
      Filter.atTop (nhds ((3 + Real.sqrt 21) / 6)) := by
  sorry

end OMA.S_oeis_a391769
