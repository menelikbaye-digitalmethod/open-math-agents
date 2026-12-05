import Mathlib

/-!
# On moments of inertia of planar and 3D convex bodies

Source: https://mathoverflow.net/questions/435361
Credit: @yhay81

The question starts from an observation it says "can be readily proved using the
perpendicular axes theorem and intermediate value theorem": given any planar figure `C`,
through any point on it there is at least one pair of mutually perpendicular lines in the
plane such that the moments of inertia of `C` about the two lines are equal.

That observation is stated here for a planar figure `C ⊆ ℝ²` that is a bounded measurable set
with uniform density (Lebesgue measure). The line through `p` with direction `(cos θ, sin θ)`
has distance `|(x₂ - p₂) cos θ - (x₁ - p₁) sin θ|` from a point `x`, so the moment of inertia
of `C` about it is `∫_C ((x₂ - p₂) cos θ - (x₁ - p₁) sin θ)² dx`; the perpendicular line
through `p` has direction angle `θ + π/2`.

Not stated here: the actual questions, about points with more than one such pair of lines and
about 3D analogues.
-/

namespace OMA.S_mo_435361

open Real

theorem main :
    ∀ C : Set (ℝ × ℝ), MeasurableSet C → Bornology.IsBounded C → ∀ p ∈ C,
      ∃ θ : ℝ,
        ∫ x in C, ((x.2 - p.2) * cos θ - (x.1 - p.1) * sin θ) ^ 2 =
          ∫ x in C, ((x.2 - p.2) * cos (θ + π / 2) - (x.1 - p.1) * sin (θ + π / 2)) ^ 2 := by
  sorry

end OMA.S_mo_435361
