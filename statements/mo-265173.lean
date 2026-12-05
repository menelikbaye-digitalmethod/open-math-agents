import Mathlib

/-!
# Convergence of a tetration series

M. H. Hooshmand asks about the critical base (1/e)^e and every real shift
x > -2, using the piecewise interpolation specified in the question.
Convergence means convergence of the partial sums in their given order.

Source: https://mathoverflow.net/questions/265173
Credit: @masmt555
-/

namespace OMA.S_mo_265173

open Filter Topology

/-- The ultra exponential on the part of its domain h > -2 used here.
On nonnegative heights, iterate y ↦ a^y from the fractional part of h. -/
noncomputable def ultra (a h : ℝ) : ℝ :=
  if h < -1 then Real.logb a (h + 2)
  else if h < 0 then 1 + h
  else (fun y : ℝ => a ^ y)^[⌊h⌋₊ + 1] (h - (⌊h⌋₊ : ℝ))

/-- At a = (1/e)^e, does the series converge for every shift x > -2? -/
theorem main :
    let a : ℝ := (1 / Real.exp 1) ^ Real.exp 1
    ∀ x : ℝ, -2 < x → ∃ L : ℝ, Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        (ultra a ((k : ℝ) + 1) - ultra a ((k : ℝ) + 1 + x))) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_265173
