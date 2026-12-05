import Mathlib

/-! # Hess-Schrader-Uhlenbrock inequality for non-symmetric operators
https://mathoverflow.net/questions/204151

Test scalar heat-kernel domination on the flat circle of length two, on the
trivial Euclidean plane bundle. Put g(x)=exp(cos(πx)), ∇=g⁻¹ d g,
V=J (rotation through π/2). This connection is not metric and J is not
symmetric. Conjugation by g reduces L to -∂²+J. Thus its kernel is the
periodized scalar Gaussian times g(y)/g(x) times the rotation exp(-tJ).
The rotation has operator norm one. We ask even for an unrestricted real
exponential rate (with the unit prefactor of the proposed domination).
-/
namespace OMA.S_mo_204151
noncomputable def heat (t x y : ℝ) : ℝ :=
  (∑' n : ℤ, Real.exp (-((x-y+n*2)^2)/(4*t))) / Real.sqrt (4*Real.pi*t)

theorem main : ∃ v : ℝ, ∀ t : ℝ, 0 < t → ∀ x y : ℝ,
    Real.exp (Real.cos (Real.pi*y) - Real.cos (Real.pi*x)) * heat t x y ≤ Real.exp (t*v) * heat t x y := by sorry
end OMA.S_mo_204151
