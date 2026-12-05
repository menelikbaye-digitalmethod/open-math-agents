import Mathlib

namespace OMA.S_mo_139422

/-- In a basis of a free line, the semilinear action has coefficients u(g).
The diagonal action on its d-fold tensor power has coefficients u(g)^d. -/
theorem main : ∀ (G R : Type*) [Group G] [Fintype G] [CommRing R]
    [MulSemiringAction G R] (u : G → Rˣ),
    (∀ g h : G, (u (g * h) : R) = (u g : R) * (g • (u h : R))) →
    ∃ e : R ≃ₗ[R] R, ∀ (g : G) (r : R),
      e (g • r) = (u g : R) ^ Fintype.card G * (g • e r) := by sorry

end OMA.S_mo_139422
