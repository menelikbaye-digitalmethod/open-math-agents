import Mathlib
/-! Does this operator have a continuous, localized eigenfunction with negative eigenvalue?
https://mathoverflow.net/questions/396527

Use half-line characteristic coordinates (both half-lines parametrized by distance from zero).
The point-supported residual is specified by its coefficients on delta and its derivatives;
t is the derivative trace used in the point interaction. Real modes suffice by taking real
and imaginary parts. -/
namespace OMA.S_mo_396527
open Filter Topology
structure Modes where
  g : ℝ
  d : ℝ
  c : ℝ
  s : ℝ
noncomputable def wave (k w : ℝ) (p : Modes) (x : ℝ) := p.g * Real.exp (k*x) + p.d * Real.exp (-(k*x)) + p.c * Real.cos (w*x) + p.s * Real.sin (w*x)
def j1 (k w : ℝ) (p : Modes) := k*(p.g-p.d)+w*p.s
def j2 (k w : ℝ) (p : Modes) := k^2*(p.g+p.d)-w^2*p.c
def j3 (k w : ℝ) (p : Modes) := k^3*(p.g-p.d)-w^3*p.s
theorem main : ∀ a b e : ℝ, a < 0 → b < 0 → e < 0 → ∃ k w : ℝ, 0 < k ∧ 0 < w ∧
  (∀ z : ℝ, a*z^4-b*z^2-e = a*(z^2-k^2)*(z^2+w^2)) ∧
  ∀ (L R : Modes) (t : ℝ), Tendsto (wave k w L) atTop (𝓝 0) → Tendsto (wave k w R) atTop (𝓝 0) →
  wave k w L 0 = wave k w R 0 → a*(j1 k w R+j1 k w L)=0 →
  a*(j2 k w R-j2 k w L)+t=0 → a*(j3 k w R+j3 k w L)-b*(j1 k w R+j1 k w L)=0 →
  ∀ x : ℝ, wave k w L x = 0 ∧ wave k w R x = 0 := by sorry
end OMA.S_mo_396527
