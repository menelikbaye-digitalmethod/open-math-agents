import Mathlib

/-!
# Metric on line bundle defined fiberwise

Source: https://mathoverflow.net/questions/448862
Credit: @marcusbuffett
-/

namespace OMA.S_mo_448862

open scoped BigOperators

/- At a point of the complex analytic space, use the local ring `A` and
evaluation `ev` with kernel the maximal ideal. The stalk of the line bundle
is `M`; a germ of a local frame gives the trivialization `e`. Compatibility
with restrictions makes the value `N` on germs well-defined. In these
coordinates the fiber is the base change along `ev`, namely `ℂ`, and its
evaluation on a germ `m` is `ev (e.symm m)`. -/

def FiberNorm (F : ℂ → ℝ) : Prop :=
  Continuous F ∧
  (∀ z, 0 ≤ F z) ∧
  (∀ z, F z = 0 ↔ z = 0) ∧
  (∀ c z, F (c * z) = ‖c‖ * F z) ∧
  (∀ z w, F (z + w) ≤ F z + F w)

theorem main : ∀ (A M : Type*) [CommRing A] [Algebra ℂ A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] (ev : A →ₐ[ℂ] ℂ),
    (∀ a, ev a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) →
    ∀ (e : A ≃ₗ[A] M) (N : M → ℝ),
      (∀ a m, N (a • m) = ‖ev a‖ * N m) → 0 < N (e 1) →
      (∃! F : ℂ → ℝ, FiberNorm F ∧ ∀ m, F (ev (e.symm m)) = N m) ∧
      (∀ m, N m = 0 ↔ ev (e.symm m) = 0) := by
  sorry

end OMA.S_mo_448862
