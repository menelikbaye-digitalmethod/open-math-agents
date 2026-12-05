import Mathlib

open Filter
open scoped Asymptotics BigOperators

namespace OMA.S_mo_45390

/-- The delayed Taylor sum in the question. The strict cutoff agrees
with the indicator even when the argument is an integer. -/
noncomputable def delayed (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range ⌈x⌉₊, iteratedDeriv k f 0 * ((x - k) ^ k / k.factorial)

/-- Adding an exponential of a smaller positive rate gives a family of
further examples with the same a and b as the exponential in the question. -/
theorem main : ∀ (a b : ℝ), 0 < a → 0 < b →
    delayed Real.exp ~[atTop] (fun x => a * Real.exp (b * x)) →
    ∀ c : ℝ, 0 < c → c < min b 1 →
      let f (x : ℝ) := Real.exp x + Real.exp (c * x)
      delayed f ~[atTop] (fun x => a * f (b * x)) := by
  sorry

end OMA.S_mo_45390
