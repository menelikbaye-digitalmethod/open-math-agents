import Mathlib

/-!
# Two hyperexponential laws with matching moments and distinct exponents

David A. Goldberg, Debankur Mukherjee, and Yuan Li,
*Large deviations analysis for the M/H₂/n + M queue in the Halfin–Whitt regime*,
Lemma 39.
https://arxiv.org/abs/1803.01082

The integral is the raw moment of the two-component hyperexponential density.
For the two specified sets of rates and mixing weights the first moments are
one and the second moments are four. The abandonment rate lies below all four
service rates, yet their large-deviation exponent formulas give distinct values.
-/

open MeasureTheory Set

namespace OMA.S_arxiv_1803_01082

noncomputable def momentDensity (r : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  r * (x ^ k * Real.exp (-(r * x)))

noncomputable def moment (p r s : ℝ) (k : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), p * momentDensity r k x + (1 - p) * momentDensity s k x

noncomputable def rateFormula (θ r s : ℝ) : ℝ :=
  θ * (θ + r * s) / (2 * (θ + r + s - 1))

theorem main :
    let a : ℝ := (15 - 2 * Real.sqrt 2) / 31
    let b : ℝ := 2 * Real.sqrt 2
    let p : ℝ := (121 - 32 * Real.sqrt 2) / 257
    let c : ℝ := (3 - Real.sqrt 2) / 7
    let d : ℝ := Real.sqrt 2
    let q : ℝ := (7 - 4 * Real.sqrt 2) / 17
    let θ : ℝ := 1 / 5
    0 < θ ∧ θ < a ∧ θ < b ∧ θ < c ∧ θ < d ∧
    0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧
    moment p a b 1 = 1 ∧ moment q c d 1 = 1 ∧
    moment p a b 2 = 4 ∧ moment q c d 2 = 4 ∧
    rateFormula θ a b ≠ rateFormula θ c d := by
  sorry

end OMA.S_arxiv_1803_01082
