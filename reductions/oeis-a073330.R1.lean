import OMAStatements.S_oeis_a073330
import Mathlib

-- Reduction oeis-a073330.R1 of A073330.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The OEIS conjecture is the conjunction of two logically independent claims, and the two pieces
-- need completely different arguments:
--   H1: the orbit of every `n >= 1` under `step` reaches `0` (a Collatz-type dynamical statement;
--       the map multiplies odd values by `pi` and divides even values by `pi`, and the parity of
--       `floor (pi * m)` is not controlled by any finite congruence because `pi` is irrational).
--   H2: the partial sums `sum_{k=1}^N a k` satisfy `sum / (N log N) -> C` for a constant
--       `C` with `2.8 <= C < 2.9` (an asymptotic/tauberian statement about the average stopping
--       time, independent of the individual orbit dynamics).
-- `main` turns the two into the target: the first conjunct is `H1`, and the `IsEquivalent` form of
-- the second is exactly Mathlib's `Asymptotics.isEquivalent_of_tendsto_one` applied to `H2`.
--
-- Numerical context (not used in the proof): exact simulations up to `n = 2*10^7` reach `0`,
-- so no orbit-level counterexample is known; the ratio `sum a(k) / (N log N)` oscillates between
-- about 2.89 and 3.07 up to `N = 2*10^6`, so the numerical value of `C` is itself unsettled.

namespace OMA.R_oeis_a073330_R1

open Filter Asymptotics
open scoped Topology BigOperators

/-- Termination of every orbit: some iterate of `n` under `step` is `0`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, OMA.S_oeis_a073330.step^[k] n = 0

/-- The limiting average stopping time has a constant `C` in `[2.8, 2.9)`. -/
def H2 : Prop :=
  ∃ C : ℝ, 2.8 ≤ C ∧ C < 2.9 ∧
    Tendsto (fun N : ℕ =>
        ((∑ k ∈ Finset.Icc 1 N, OMA.S_oeis_a073330.a k : ℕ) : ℝ) /
          (C * (N : ℝ) * Real.log (N : ℝ))) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073330.main := by
  rintro h1 ⟨C, hC1, hC2, hC3⟩
  exact ⟨h1, C, hC1, hC2, isEquivalent_of_tendsto_one hC3⟩

end OMA.R_oeis_a073330_R1
