import Mathlib
/-! # Connection and then Dirac operator on the hypersurface
https://mathoverflow.net/questions/492908

Explicit example in the question: the unit circle in the oriented Euclidean plane ℂ,
with arclength angle, outward normal and positive tangent. In the parallel ambient
spin frame use the two half-spin lines in ℂ², restricting the positive line to the
boundary, with boundary Clifford convention c(n)c(T). -/
namespace OMA.S_mo_492908
open Complex
noncomputable section
def normal (t : ℝ) : ℂ := exp ((t : ℂ)*I)
def tangent (t : ℝ) : ℂ := I * normal t
def cliff (v : ℂ) (s : ℂ × ℂ) : ℂ × ℂ := (-(starRingEnd ℂ v)*s.2, v*s.1)
def cBoundary (t : ℝ) (s : ℂ) := (cliff (normal t) (cliff (tangent t) (s,0))).1
def spinConnection (ψ : ℝ → ℂ) (t : ℝ) := deriv ψ t - cBoundary t (ψ t)/2
def dirac (ψ : ℝ → ℂ) (t : ℝ) := cBoundary t (spinConnection ψ t)
def frame (t : ℝ) := exp (-(t : ℂ)*I/2)
theorem main : (∀ t : ℝ, HasDerivAt normal (tangent t) t ∧ ‖normal t‖ = 1 ∧
  ∀ (a : ℝ) (b : ℝ → ℝ), DifferentiableAt ℝ b t →
    (a:ℂ)*deriv (fun u => (b u : ℂ)*tangent u) t =
    ↑(a*deriv b t)*tangent t - ↑(a*b t)*normal t) ∧
  (∀ (ψ : ℝ → ℂ) (t : ℝ), spinConnection ψ t = deriv ψ t + I*ψ t/2 ∧
    dirac ψ t = -I*deriv ψ t + ψ t/2) ∧
  (∀ (f : ℝ → ℂ) (t : ℝ), DifferentiableAt ℝ f t →
    dirac (fun u => frame u * f u) t = frame t * (-I * deriv f t)) ∧
  (∀ t : ℝ, frame (t + 2*Real.pi) = -frame t) := by sorry
end
end OMA.S_mo_492908
