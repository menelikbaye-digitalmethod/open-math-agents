import Mathlib

/-!
# Density of consecutive integers with equal Collatz stopping times

Source: https://oeis.org/A400487
Conjecture: Jia-Bang Wu

Stopping time is the first iterate that reaches 1. A number is counted
when it shares this finite time with either immediate neighbor, even
if that neighbor itself lies outside the counting interval.
-/

namespace OMA.S_oeis_a400487

open Filter Finset
open scoped Topology

def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

def StopsAt (n t : ℕ) : Prop :=
  IsLeast {i : ℕ | step^[i] n = 1} t

noncomputable def sameHeightCount (n : ℕ) : ℕ := by
  classical
  exact ((Ico 1 (2 ^ n)).filter fun k => ∃ t : ℕ,
    StopsAt k t ∧ (StopsAt (k - 1) t ∨ StopsAt (k + 1) t)).card

theorem main :
    Tendsto (fun n : ℕ => (sameHeightCount n : ℝ) / ((2 : ℝ) ^ n - 1))
      atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a400487
