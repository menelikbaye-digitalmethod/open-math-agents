import Mathlib

/-!
# Uniform distribution of log(log((n!)!)) mod 1

Source: https://mathoverflow.net/questions/396490
Credit: Sudharsan Rajendiran

The asker (Christopher D. Long, 2021) asks whether the sequence `log(log((n!)!))` is uniformly
distributed modulo 1, and states the belief that it is. We state that it is.

Conventions: `log` is the natural logarithm `Real.log`. Uniform distribution mod 1 of
`x : ℕ → ℝ` is the classical definition: for all `0 ≤ a ≤ b ≤ 1`, the proportion of
`n < N` with fractional part `Int.fract (x n)` in `[a, b)` tends to `b - a` as `N → ∞`.
The terms with `n = 0, 1` (where `(n!)! = 1` and Lean's junk value `Real.log 0 = 0` gives `0`)
do not affect uniform distribution.
-/

namespace OMA.S_mo_396490

/-- The sequence `log(log((n!)!))`. -/
noncomputable def x (n : ℕ) : ℝ :=
  Real.log (Real.log ((Nat.factorial (Nat.factorial n) : ℕ) : ℝ))

open Classical in
/-- The number of `n < N` with `Int.fract (u n) ∈ [a, b)`. -/
noncomputable def countIn (u : ℕ → ℝ) (a b : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun n => a ≤ Int.fract (u n) ∧ Int.fract (u n) < b)).card

/-- Uniform distribution modulo 1. -/
def UniformlyDistributedModOne (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Filter.Tendsto (fun N : ℕ => (countIn u a b N : ℝ) / (N : ℝ)) Filter.atTop (nhds (b - a))

theorem main : UniformlyDistributedModOne x := by
  sorry

end OMA.S_mo_396490
