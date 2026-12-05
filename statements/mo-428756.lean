import Mathlib

/-!
# Action on étale fundamental group is conjugation

Source: https://mathoverflow.net/questions/428756

The finite étale Galois-category description identifies a geometric fiber with a
finite G-set for `G = π₁(X, x̄)`.  A lift `y` has stabilizer the corresponding
fundamental group.  If a central element `σ` sends `y` to another lift and `g`
is a path returning that lift to `y`, then the resulting automorphism of the
stabilizer is conjugation by the stabilizer element `g * σ`.
-/
namespace OMA.S_mo_428756

theorem main :
    ∀ {G A : Type*} [Group G] [MulAction G A]
      (σ : G), (∀ t : G, σ * t = t * σ) → ∀ y : A,
      ∀ g : G, g • (σ • y) = y →
        ∃ k : MulAction.stabilizer G y,
          ∀ h : MulAction.stabilizer G y,
            g * (h : G) * g⁻¹ =
              ((k * h * k⁻¹ : MulAction.stabilizer G y) : G) := by
  sorry

end OMA.S_mo_428756
