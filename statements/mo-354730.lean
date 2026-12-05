import Mathlib
/-!
# Positivity alone does not preserve a positive lower threshold
On X=ℝ, take A=−1, f=0, η=y₀=1. The positive analytic semigroup is
S(t)=e^{−t}, but its solution y(t)=e^{−t} is strictly below η for
every t>0. Thus preserving a nonzero lower threshold needs an additional
condition, even though positivity is preserved.
Source: https://mathoverflow.net/questions/354730
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_354730

theorem main :
  Real.exp (-(0:ℝ)) = 1 ∧
  (∀ s t : ℝ, Real.exp (-(s+t)) = Real.exp (-s)*Real.exp (-t)) ∧
  (∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t) ∧
  (∀ t : ℝ, 0 < t → 0 < Real.exp (-t) ∧ Real.exp (-t) < 1) := by sorry
end OMA.S_mo_354730