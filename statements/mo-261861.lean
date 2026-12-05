import Mathlib
/-! # Bundle structures on spheres
https://mathoverflow.net/questions/261861 -/
namespace OMA.S_mo_261861
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
def sphereAction (n : ℕ) : SubMulAction ℤˣ (V n) where
  carrier := Metric.sphere 0 1
  smul_mem' g x hx := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hx
    · simpa [Units.smul_def, Metric.mem_sphere, dist_zero_right] using hx
abbrev S (n : ℕ) := ↥(sphereAction n)
theorem main : ∀ n : ℕ, 0 < n → IsCoveringMap (Quotient.mk (MulAction.orbitRel ℤˣ (S n))) := by sorry
end OMA.S_mo_261861
