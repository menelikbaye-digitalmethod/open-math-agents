import Mathlib
/-! # Expressing the inverse Dixon function in terms of more familiar functions
https://mathoverflow.net/questions/348620

Reduction on regular real branches to a quartic elliptic integral of the first kind. -/
namespace OMA.S_mo_348620
open Set Filter
open scoped Topology
theorem main : ∀ (a z e : ℝ) (y : ℝ → ℝ), e^2 = 1 → y 0 = 1 →
 (∀ x ∈ uIcc 0 z, DifferentiableAt ℝ y x) →
 (∀ x ∈ uIcc 0 z, ∀ᶠ t in 𝓝 x, t^3 + (y t)^3 - 3*a*t*y t = 1) →
 (∀ x ∈ uIcc 0 z, (y x)^2-a*x ≠ 0) →
 (∀ x ∈ uIcc 0 z, 0 < e*(x+y x+a)*(x-y x)) →
 (∫ x in 0..z, 1 / ((y x)^2-a*x)) =
 ∫ s in 1..(z+y z), -e / Real.sqrt ((s+a)*(4-s^3+3*a*s^2)/3) := by sorry
end OMA.S_mo_348620
