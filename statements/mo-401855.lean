import Mathlib

/-!
# Measuring philoprimality/misoprimality

Roland Bacher compares averages of a function measuring how close integers lie to primes.
His addendum gives the normalization `N * log N` and the value `π² / 3` for the sum over
all positive integers. For the average over primes he asks whether a finite limit exists
and leaves its value open.

Source: https://mathoverflow.net/questions/401855
Credit: @i-kacba
-/

namespace OMA.S_mo_401855

open Filter
open scoped Topology

/-- Every prime other than `x` contributes, including primes larger than `x`. -/
noncomputable def alpha (x : ℕ) : ℝ :=
  (Real.log (x : ℝ)) ^ 2 *
    ∑' q : ℕ, if q.Prime ∧ q ≠ x then 1 / ((x : ℝ) - (q : ℝ)) ^ 2 else 0

theorem main :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, alpha n) / ((N : ℝ) * Real.log N))
      atTop (𝓝 (Real.pi ^ 2 / 3)) ∧
    ∃ A : ℝ, Tendsto (fun N : ℕ =>
      (∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, alpha p) / (Nat.primeCounting N : ℝ))
      atTop (𝓝 A) := by
  sorry

end OMA.S_mo_401855
