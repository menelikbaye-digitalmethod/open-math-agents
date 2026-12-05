import Mathlib

open MeasureTheory

namespace OMA.S_mo_500686

/-- Independent fair signs are read from product coin flips. Only the odd
prime coordinates are used in the series. -/
noncomputable def signMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure

/-- In the source's product over p ∥ n, each contributing prime has
exponent exactly one in n. -/
def coefficient (ω : ℕ → Bool) (n : ℕ) : ℝ :=
  ∏ p ∈ n.factorization.support.filter (fun p => n.factorization p = 1),
    if ω p then (-1 : ℝ) else 1

noncomputable def sineSeries (ω : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑' k : ℕ, let n := 2 * k + 1
    coefficient ω n / (n : ℝ) ^ 2 * Real.sin (2 * Real.pi * (n : ℝ) * x)

/-- MathOverflow 500686. Is the odd-index sine series nonnegative
throughout (0, 1/2) with probability one? -/
theorem main :
    ∀ᵐ ω ∂signMeasure, ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 ≤ sineSeries ω x := by
  sorry

end OMA.S_mo_500686
