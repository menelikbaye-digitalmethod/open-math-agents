import Mathlib

/-!
Two bounded simple predictable Itô integrands on [0,2] have identical quadratic clocks path by path and different joint laws. U and V are the independent standard normal Brownian increments on the two unit intervals.
Source: https://mathoverflow.net/questions/93283
-/
namespace OMA.S_mo_93283
noncomputable section
open MeasureTheory ProbabilityTheory
def G : Measure ℝ := gaussianReal 0 1
def switch (u : ℝ) : ℝ := if 0 < u then 1 else 0
def clock (u : ℝ) := 1 + switch u ^ 2
def value (s : ℝ) (uv : ℝ × ℝ) := s*uv.1 + switch uv.1 * uv.2
def hit (s : ℝ) : Set (ℝ × ℝ) := {uv | clock uv.1 = 1 ∧ value s uv < 0}

theorem main : (G.prod G) (hit (-1)) = 0 ∧ 0 < (G.prod G) (hit 1) := by
  sorry

end
end OMA.S_mo_93283
