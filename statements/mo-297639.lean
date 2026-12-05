import Mathlib

/-!
# Projection semigroup of an isolated eigenvalue

Source: https://mathoverflow.net/questions/297639

At time zero the contour formula gives the Riesz projection. The semigroup
law makes its range invariant and gives the identity at time zero on that
range. On the ambient space the identity occurs exactly when the projection
is surjective. The resolvent is supplied as a bounded-operator-valued
function on the contour, so the argument covers unbounded closed operators.
-/

namespace OMA.S_mo_297639

open scoped Topology

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (R : ℂ → E →L[ℂ] E) (center : ℂ) (r : ℝ),
    let P := (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • circleIntegral R center r
    let S := fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      circleIntegral (fun z => Complex.exp ((t : ℂ) * z) • R z) center r
    (∀ t s : ℝ, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)) →
    S 0 = P ∧
    (∀ t : ℝ, 0 ≤ t → ∀ x : E, S t x ∈ Set.range P) ∧
    (∀ x ∈ Set.range P, S 0 x = x) ∧
    (S 0 = ContinuousLinearMap.id ℂ E ↔ Function.Surjective P) := by
  sorry

end OMA.S_mo_297639
