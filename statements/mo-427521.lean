import Mathlib

/-! Source: https://mathoverflow.net/questions/427521 -/

namespace OMA.S_mo_427521

open MeasureTheory Set

/-- The leading square blocks of the shifted-moment matrix have an
explicit determinant. The dependence on the integrable function is
entirely through its zeroth moment on the interval of integration. -/
theorem main : ∀ (f : ℝ → ℝ), IntegrableOn f (Icc (0 : ℝ) 1) → ∀ N : ℕ,
    let A : Matrix (Fin N) (Fin N) ℝ :=
      fun k n => ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val
    A.det = (∫ x in Icc (0 : ℝ) 1, f x) ^ N *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ)) := by sorry

end OMA.S_mo_427521
