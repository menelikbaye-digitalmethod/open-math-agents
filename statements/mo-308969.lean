import Mathlib

/-!
# A sum of logarithms of nested binomial coefficients

Wiliam asks for the leading asymptotic as `N` grows. In the Math.SE
cross-post the author clarifies that `k` is a constant. Thus each positive
integer `k` is fixed before the limit in `N`. The natural logarithm is used.
The cross-post gives numerical and Gaussian approximations for `k = 1,2,3,4`.

Source: https://mathoverflow.net/questions/308969
Parameter clarification: https://math.stackexchange.com/questions/2898537#comment5988480_2898537
Earlier approximation: https://math.stackexchange.com/a/2905663
-/

namespace OMA.S_mo_308969

open Filter Topology

/-- The coefficient with lower index `i - shift`, extended by zero for `i < shift`. -/
def shiftedChoose (n i shift : ℕ) : ℕ :=
  if shift ≤ i then n.choose (i - shift) else 0

/-- For `k ≤ N` the subtracted term counts the `i`-subsets containing a prescribed
`k`-subset, so the subtraction agrees with integer subtraction. -/
def innerIndex (N k i : ℕ) : ℕ :=
  N.choose i - shiftedChoose (N - k) i k + shiftedChoose (N - k) i 1

noncomputable def logSum (N k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), Real.log (((N + 1).choose i).choose (innerIndex N k i) : ℝ)

theorem main : ∀ k : ℕ, 0 < k →
    Tendsto (fun N : ℕ ↦ logSum N k / ((2 : ℝ) ^ (N + 1) * Real.log 2))
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_308969
