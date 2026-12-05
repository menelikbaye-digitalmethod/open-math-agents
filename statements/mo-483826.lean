import Mathlib

/-!
# A weighted tangential derivative on the half-plane

Source: https://mathoverflow.net/questions/483826
Credit: @dzako

The x and y partial derivatives are the Fréchet derivative evaluated in the
two coordinate directions. Twice differentiability is expressed pointwise.
The nonnegative integrals are extended Lebesgue integrals, so the estimate
also asserts finiteness of its left side whenever its right side is finite.
-/

namespace OMA.S_mo_483826

open MeasureTheory Set
open scoped ENNReal NNReal

abbrev Plane := ℝ × ℝ

def ex : Plane := (1, 0)
def ey : Plane := (0, 1)

noncomputable def second (f : Plane → ℝ) (p a b : Plane) : ℝ :=
  fderiv ℝ (fderiv ℝ f) p a b

noncomputable def size (f : Plane → ℝ) (p : Plane) : ℝ :=
  |second f p ex ex| + |second f p ex ey| + |second f p ey ey|

theorem main :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : Plane → ℝ,
      Differentiable ℝ f → Differentiable ℝ (fderiv ℝ f) →
      (∀ p, p.1 ≤ 0 → f p = 0) →
      (∫⁻ p in {q : Plane | 0 < q.1}, ENNReal.ofReal (|fderiv ℝ f p ey| / p.1)) ≤
        (C : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (size f p) := by
  sorry

end OMA.S_mo_483826
