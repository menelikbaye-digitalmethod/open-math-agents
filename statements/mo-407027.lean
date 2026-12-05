import Mathlib

/-! # Generalized Siegel Weil formula
Source: https://mathoverflow.net/questions/407027 -/
namespace OMA.S_mo_407027
/-- Bottom rows of determinant-one integral matrices, indexing left cosets by
integral translations. Matrices with the same bottom row differ by adding
an integral multiple of that row to the top row. -/
def Cosets := {p : ℤ × ℤ // ∃ a b : ℤ, a * p.2 - b * p.1 = 1}
/-- The displayed series diverges at every point `x + iy` of the upper half
plane, for every real `k`. Here `t = Im (γτ) = y / |cτ+d|²`, and
`(qγ * conj(qγ))^k = exp (-4πkt)`. Thus the series as written cannot
be a finite weighted average. -/
theorem main : ∀ (k x y : ℝ), 0 < y →
    ¬ Summable (fun p : Cosets =>
      let t := y / (((p.val.1 : ℝ) * x + (p.val.2 : ℝ)) ^ 2 + ((p.val.1 : ℝ) * y) ^ 2)
      Real.sqrt t * Real.exp (-4 * Real.pi * k * t)) := by sorry
end OMA.S_mo_407027
