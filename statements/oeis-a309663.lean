import Mathlib

/-!
# OEIS A309663: average run length is e

Source: https://oeis.org/A309663
Credit: @max-otc

Claim: primes are split greedily into runs whose first differences are nondecreasing (a run starts at 2 and ends just before the first prime whose gap is smaller than the previous gap, which starts the next run). The average length of the first n runs tends to e as n → ∞.
Conventions: primes are indexed from 0 (`Nat.nth Nat.Prime`), `runStart k` is the index of the prime starting run k+1 (so `runStart 0 = 0`), and the average length of the first n runs is `runStart n / n`.
Not stated here: the 'converging from above' part (the limit is stated, not the direction of approach), and the heuristic justification.
-/

namespace OMA.S_oeis_a309663

/-- The `j`-th prime, indexed from 0. -/
noncomputable def pr (j : ℕ) : ℕ := Nat.nth Nat.Prime j

/-- Index of the prime beginning run `k+1`. The next run starts at the first index `j ≥ start + 2`
whose gap `pr j - pr (j-1)` is smaller than the previous gap `pr (j-1) - pr (j-2)`. -/
noncomputable def runStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => sInf {j : ℕ | runStart k + 2 ≤ j ∧ pr j - pr (j - 1) < pr (j - 1) - pr (j - 2)}

theorem main : Filter.Tendsto (fun n : ℕ => (runStart n : ℝ) / n) Filter.atTop
    (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a309663
