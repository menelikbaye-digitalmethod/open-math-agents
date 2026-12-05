import Mathlib

/-!
# Does `π(x) ≥ Li(x)` imply `ϑ(x) ≥ x`?

Source: https://mathoverflow.net/questions/262396
Credit: @petepp2

With `π(x) = #{p ≤ x}`, `ϑ(x) = ∑_{p ≤ x} log p` and `Li(x) = ∫_2^x dt / log t`, does
`π(x) ≥ Li(x)` imply `ϑ(x) ≥ x`? (Both inequalities first fail/hold around Skewes-type numbers.)

Taken literally the implication fails for small `x` (`Li(2) = 0 ≤ π(2) = 1` while
`ϑ(2) = log 2 < 2`), so we state the intended version for all sufficiently large `x`.
-/

namespace OMA.S_mo_262396

/-- The offset logarithmic integral `Li(x) = ∫_2^x dt / log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Chebyshev's function `ϑ(x) = ∑_{p ≤ x} log p`. -/
noncomputable def theta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, Real.log p

/-- MathOverflow 262396: for all sufficiently large `x`, `π(x) ≥ Li(x)` implies `ϑ(x) ≥ x`. -/
theorem main : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    Li x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) → x ≤ theta x := by
  sorry

end OMA.S_mo_262396
