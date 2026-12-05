import Mathlib

/-!
# Binomial averages with an exact tail bound
Source: https://mathoverflow.net/questions/82118

The two expectations are finite weighted sums. One can retain any
subset of binomial counts, evaluating the exponential exactly at
each retained count. For either expectation the omitted probability
mass bounds the resulting absolute error. The contribution at count
zero is defined to be zero.
-/

namespace OMA.S_mo_82118

open MeasureTheory
open scoped NNReal

noncomputable def response (second : Bool) (r γ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    let z := Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ)
    let w := (m : ℝ) / ((m : ℝ) + 1)
    if second then w * (z ^ (m - 1) - z ^ m) else w * z

noncomputable def weight (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (m : Fin (n + 1)) : ℝ :=
  (PMF.binomial p hp n m).toReal

theorem main : ∀ (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (r γ : ℝ), 0 < r → 0 < γ →
    ∀ (second : Bool) (A : Finset (Fin (n + 1))),
      let E := ∫ m, response second r γ m ∂(PMF.binomial p hp n).toMeasure
      E = ∑ m, weight n p hp m * response second r γ m ∧
      |E - ∑ m ∈ A, weight n p hp m * response second r γ m| ≤
        ∑ m ∈ Aᶜ, weight n p hp m := by
  sorry

end OMA.S_mo_82118
