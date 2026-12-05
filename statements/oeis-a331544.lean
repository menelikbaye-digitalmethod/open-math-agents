import Mathlib

/-!
# A331544: average run length of primes with strictly increasing first differences

Source: https://oeis.org/A331544

Credit: @max-otc

Claim: the primes are cut greedily into consecutive runs whose first differences are strictly increasing. The average run length (number of primes per run) over the first N runs tends to e as N tends to infinity.
Conventions: primes are indexed from 0 (nth Nat.Prime 0 = 2). A run starting at index i has the largest length m such that the differences d i < ... < d (i+m-2). The next run starts right after it. The average is taken over the first N runs.
Not stated here: the 'converging from below' part (the average stays below e), which is only heuristic in the source.
-/

namespace OMA.S_oeis_a331544

/-- Gap between the i-th and (i+1)-th primes (0-indexed). -/
noncomputable def d (i : ℕ) : ℕ := Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i

/-- Number of primes in the run starting at prime index i. -/
noncomputable def runLen (i : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ d (i + k) ≤ d (i + k - 1)} + 1

/-- Index of the prime starting the n-th run (0-indexed runs). -/
noncomputable def start : ℕ → ℕ
  | 0 => 0
  | n + 1 => start n + runLen (start n)

/-- The average run length over the first N runs tends to e. -/
theorem main : Filter.Tendsto (fun N : ℕ => (start N : ℝ) / N) Filter.atTop
    (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a331544
