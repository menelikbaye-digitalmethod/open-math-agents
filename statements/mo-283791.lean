import Mathlib

/-! Source: https://mathoverflow.net/questions/283791, the case of three pieces
and one triangle. -/

namespace OMA.S_mo_283791

open MeasureTheory Set

/-- Two independent uniform cuts of the unit stick produce these three lengths. -/
def triangleCuts : Set (ℝ × ℝ) :=
  {p | let a := min p.1 p.2
       let b := max p.1 p.2 - a
       let c := 1 - max p.1 p.2
       p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 1 ∧ a < b + c ∧ b < a + c ∧ c < a + b}

theorem main : volume triangleCuts = 1 / 4 := by sorry

end OMA.S_mo_283791
