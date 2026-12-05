import Mathlib

/-!
# Lonely globe trotters

Source: https://mathoverflow.net/questions/475817
Credit: @dzako

The n distinct meridian planes have longitudes π i / n, measured modulo π.
The phase on a meridian starts at its equator and increases northward at a
constant angular speed. Spherical distance is the arccosine of the dot
product of the two unit position vectors.
-/

namespace OMA.S_mo_475817

noncomputable def separation {n : ℕ} (i k : Fin n) (a b : Real.Angle) : ℝ :=
  Real.arccos (a.cos * b.cos * Real.cos (Real.pi * ((i.val : ℝ) - k.val) / n) +
    a.sin * b.sin)

/-- At some positive time a runner has a geodesic disk to itself. The radius
depends only on the number of meridians. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ r : ℝ, 0 < r ∧
      ∀ v : Fin n → Fin n → ℝ, (∀ i j, 0 < v i j) →
      Function.Injective (Function.uncurry v) → ∃ i j : Fin n,
      ∃ t : ℝ, 0 < t ∧ ∀ k l : Fin n, (k, l) ≠ (i, j) →
        r ≤ separation i k (v i j * t) (v k l * t) := by
  sorry

end OMA.S_mo_475817
