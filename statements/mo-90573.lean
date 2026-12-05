import Mathlib
/-! # Half-area stationary disk for volume preserving curvature flow on the square torus
https://mathoverflow.net/questions/90573
-/
namespace OMA.S_mo_90573
abbrev P := ℝ × ℝ
/-- Periodic lifts of the evolving round boundary, in angle coordinates. -/
noncomputable def curve (r : ℝ → ℝ) (t s : ℝ) : P := (r t * Real.cos s, r t * Real.sin s)
/-- The periodic lift of the closed region enclosed by the circle in the flat unit torus. -/
def region (r : ℝ → ℝ) (t : ℝ) : Set P := {p | ∃ i j : ℤ, (p.1-i)^2 + (p.2-j)^2 ≤ (r t)^2}
/-- A point on a limiting stripe boundary must be approximable by points of the evolving closed regions. -/
def approached (r : ℝ → ℝ) (p : P) : Prop := ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ ∃ q ∈ region r t, |q.1-p.1| < ε ∧ |q.2-p.2| < ε
theorem main : ∃ r : ℝ → ℝ, (∀ t, 0 < r t ∧ r t < 1/2 ∧ Real.pi * (r t)^2 = 1/2) ∧
    (∀ t s : ℝ, HasDerivAt (fun u => curve r u s)
      (((((∫ a in (0:ℝ)..(2*Real.pi), (1/r t)*r t) / (2*Real.pi*r t)) - 1/r t)) • (Real.cos s, Real.sin s)) t) ∧
    ¬ ∃ a b v w : ℝ, (v ≠ 0 ∨ w ≠ 0) ∧ ∀ s : ℝ, approached r (a+s*v,b+s*w) := by sorry
end OMA.S_mo_90573
