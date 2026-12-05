import Mathlib

/-!
# Closest integer point to a Euclidean sphere

Source: https://mathoverflow.net/questions/414397
Credit: @marcusbuffett

The distance from a lattice point to the sphere is the absolute difference
between its distance to the center and the radius. The upper bound holds for
all centers in every positive dimension. The half-integral center gives a
matching lower bound whenever the second argument of the maximum is at least
one half, determining the exact worst-case distance throughout that range.
-/
namespace OMA.S_mo_414397

noncomputable def radial {n : ℕ} (c : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  Real.sqrt (∑ i, (c i - (z i : ℝ))^2)

theorem main : ∀ (d : ℕ) (R : ℝ), 0 ≤ R →
    (∀ c : Fin (d+1) → ℝ, ∃ z : Fin (d+1) → ℤ,
      |radial c z - R| ≤ max (1/2 : ℝ) (Real.sqrt (d+1)/2-R)) ∧
    (∀ z : Fin (d+1) → ℤ,
      Real.sqrt (d+1)/2-R ≤ |radial (fun _ => 1/2) z - R|) := by sorry

end OMA.S_mo_414397
