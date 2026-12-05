import Mathlib
/-! # Differential operator with codimension 2 singularity in the domain
https://mathoverflow.net/questions/180692

Fourier coordinates for L² of the flat two-torus. Take the negative Laplacian on the H² domain restricted by u(0)=0. This is a closed graph-norm condition by H² embedding into C⁰ in dimension two; the value at the puncture is the sum of the Fourier coefficients. Unlike a test-function domain this realization is closed. The assertion tested is a necessary resolvent consequence of a lower spectral bound. -/
namespace OMA.S_mo_180692
noncomputable section
abbrev K := ℤ × ℤ
abbrev H := ↥(lp (fun _ : K => ℂ) 2)
def symbol (k : K) : ℝ := (2 * Real.pi)^2 * ((k.1 : ℝ)^2 + (k.2 : ℝ)^2)
def graph (u v : H) : Prop := (∀ k, v k = (symbol k : ℂ) * u k) ∧ HasSum (fun k => u k) 0
theorem main : ∃ b : ℝ, ∀ r : ℝ, r < b → ∀ h : H, ∃ u v : H, graph u v ∧ v - (r : ℂ) • u = h := by sorry
end
end OMA.S_mo_180692
