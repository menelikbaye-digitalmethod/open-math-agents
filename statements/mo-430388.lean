import Mathlib
/-! # One-time characteristic functions versus expected signatures
Source: https://mathoverflow.net/questions/430388

Use scalar polygonal paths with vertices a,b,c at times 0,1/2,1. For such
paths the degree-two signature is the iterated integral of dx dx: on each
segment the ordered time simplex contributes half the squared increment,
and the cross-segment rectangle contributes the product of increments.
-/
namespace OMA.S_mo_430388
structure Path where
  a : ℝ
  b : ℝ
  c : ℝ

noncomputable def pos (p : Path) (t : ℝ) := if t ≤ 1/2 then p.a + 2*t*(p.b-p.a) else p.b + (2*t-1)*(p.c-p.b)

noncomputable def levelTwo (p : Path) := (p.b-p.a)^2/2 + (p.b-p.a)*(p.c-p.b) + (p.c-p.b)^2/2

/-- Two uniform random polygonal paths agree against every scalar marginal
test (in particular the real and imaginary parts of every Fourier character),
yet have different expected second signature coefficients. -/
theorem main : ∃ X Y : Bool → Path,
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ f : ℝ → ℝ,
      f (pos (X false) t) + f (pos (X true) t) = f (pos (Y false) t) + f (pos (Y true) t)) ∧
    (levelTwo (X false) + levelTwo (X true))/2 ≠ (levelTwo (Y false) + levelTwo (Y true))/2 := by sorry
end OMA.S_mo_430388
