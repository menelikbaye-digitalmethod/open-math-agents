import Mathlib

/-!
# OEIS A340745: An exact rounded formula for the add-the-square hitting time

Source: https://oeis.org/A340745

Starting at 1/n, repeatedly apply x ↦ x + x² until the first value
at least 1. The conjectured hitting time is ceil(n + log(n) + c₀ + 1/(2n)).
The constant c₀ is the limit defined in https://oeis.org/A340875 using
successive positive inverse iterates from 1.
-/

namespace OMA.S_oeis_a340745

noncomputable def step (x : ℝ) : ℝ := x + x ^ 2

noncomputable def inverseOrbit : ℕ → ℝ
  | 0 => 1
  | k + 1 => (Real.sqrt (4 * inverseOrbit k + 1) - 1) / 2

theorem main : ∃ c : ℝ,
    Filter.Tendsto (fun k : ℕ => (k : ℝ) - 1 / inverseOrbit k + Real.log (inverseOrbit k))
      Filter.atTop (nhds c) ∧
    ∀ n : ℕ, 1 < n → ∃ k : ℕ,
      IsLeast {j : ℕ | 1 ≤ (step^[j]) (1 / (n : ℝ))} k ∧
      (k : ℤ) = ⌈(n : ℝ) + Real.log (n : ℝ) + c + 1 / (2 * (n : ℝ))⌉ := by
  sorry

end OMA.S_oeis_a340745
