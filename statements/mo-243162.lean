import Mathlib
/-! # Negative-curvature behaviour of higher-rank symmetric spaces
https://mathoverflow.net/questions/243162

Specialize to the Riemannian product of two curvature -1 hyperbolic planes,
with the regular equal-speed slope. Its identity-component orbit consists of
all pairs of ideal directions at this slope. The product angle has cosine
(c+e)/2 for factor angle cosines c,e; the possible Tits angle cosines
are 1,0,-1. Parameters are distances travelled in each factor.
-/
namespace OMA.S_mo_243162
open Real
noncomputable def leg (c t u : ℝ) := arcosh (cosh t * cosh u - sinh t * sinh u * c)
noncomputable def crossDist (c e t u : ℝ) := sqrt ((leg c t u)^2 + (leg e t u)^2)
noncomputable def cmpCos (b c e t u : ℝ) :=
  (cosh (b*(sqrt 2*t)) * cosh (b*(sqrt 2*u)) - cosh (b*crossDist c e t u)) /
  (sinh (b*(sqrt 2*t)) * sinh (b*(sqrt 2*u)))
theorem main : ∃ b : ℝ, 0 < b ∧ ∀ c ∈ Set.Icc (-1:ℝ) 1, ∀ e ∈ Set.Icc (-1:ℝ) 1,
    cos (π/4) < (c+e)/2 → ∀ t u T U : ℝ, 0 < t → 0 < u → t ≤ T → u ≤ U →
    cmpCos b c e T U ≤ cmpCos b c e t u := by sorry
end OMA.S_mo_243162
