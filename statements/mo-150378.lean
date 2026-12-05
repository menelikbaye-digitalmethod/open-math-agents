import Mathlib

namespace OMA.S_mo_150378

open MeasureTheory Set Polynomial

noncomputable def laguerre (α : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.monomial j
      ((-1 : ℝ) ^ j * (∏ t ∈ Finset.range (n - j), (α + n - t)) /
        ((n - j).factorial * (j.factorial : ℝ)))

theorem main : ∀ (α δ : ℝ) (k n : ℕ), 0 < δ → δ < α + 1 →
    let P := laguerre α k ^ 3 * laguerre α n
    (∫ x : ℝ in Ioi 0, (laguerre α k).eval x ^ 3 * (laguerre α n).eval x *
      x ^ (α - δ) * Real.exp (-x)) =
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * Real.Gamma (α - δ + j + 1) := by
  sorry

end OMA.S_mo_150378
