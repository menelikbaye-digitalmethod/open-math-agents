import Mathlib

/-! # Can we define a normal vector field on the level sets of the distance function?
Source: https://mathoverflow.net/questions/306963

Counterexample to smallness: in round real projective n-space, using unit lifts
(modulo sign), distance is acos of the absolute inner product.
The entire equatorial projective hyperplane is the diameter sphere. Every
point of it is cut: a projected great circle is minimizing up to π/2 and
not minimizing on any longer initial interval. The statement uses unit
lifts, so it does not require a choice of representatives of projective points.
-/
namespace OMA.S_mo_306963
open Real
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
noncomputable def pd {n} (x y : V n) := arccos |inner ℝ x y|
noncomputable def arc {n} (p q : V n) (t : ℝ) := cos t • p + sin t • q

theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ (p : V n), ‖p‖ = 1 →
    {q : V n | ‖q‖ = 1 ∧ pd p q = π/2} = {q | ‖q‖ = 1 ∧ inner ℝ p q = 0} ∧
    ∀ q : V n, ‖q‖ = 1 → pd p q = π/2 →
      arc p q 0 = p ∧ arc p q (π/2) = q ∧
      (∀ t, ‖arc p q t‖ = 1) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ π/2 → pd (arc p q s) (arc p q t) = t-s) ∧
      ∀ t : ℝ, π/2 < t → pd p (arc p q t) < t := by sorry
end OMA.S_mo_306963
