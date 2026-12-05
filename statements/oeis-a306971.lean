import Mathlib

/-!
# A306971: density of divergent trajectories of te Riele's map

Source: https://oeis.org/A306971
Credit: @harryxo

Te Riele conjectured that almost all trajectories of the map in A306938 tend to
infinity. The map divides by three at a multiple of three and otherwise
takes the floor of the starting value times the square root of three.

Formalization notes. The natural square root of `3 * n ^ 2` computes
the floor of n times the square root of three exactly. The trajectory starts at the given
positive integer, and divergence means that it eventually exceeds every
natural bound. Almost all means natural density one. Equivalently, the
count of nondivergent starts in the interval from 1 to N, divided by N,
tends to zero as N tends to infinity.
-/

namespace OMA.S_oeis_a306971

/-- The upward branch of A306938. -/
def grow (n : ℕ) : ℕ := Nat.sqrt (3 * n ^ 2)

/-- The map whose iterates are studied in A306971. -/
def step (n : ℕ) : ℕ := if 3 ∣ n then n / 3 else grow n

/-- The positive starts at most N whose trajectories do not tend to infinity. -/
noncomputable def nondivergent (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    ¬ Filter.Tendsto (fun t : ℕ => (step^[t]) n) Filter.atTop Filter.atTop

theorem main :
    Filter.Tendsto (fun N : ℕ => ((nondivergent N).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a306971
