import Mathlib

namespace OMA.S_mo_267274

/-- Rational cohomological dimension is the projective dimension of the
trivial rational representation. The value can be infinite. -/
noncomputable def rationalCD (G : Type) [Group G] : WithBot ENat :=
  CategoryTheory.projectiveDimension (Rep.trivial ℚ G ℚ)

/-- MathOverflow 267274. For a group of finite rational cohomological
dimension, does taking the quotient by a normal infinite cyclic subgroup
strictly decrease that dimension? -/
theorem main :
    ∀ (G : Type) [Group G], rationalCD G < ⊤ →
      ∀ (N : Subgroup G) [N.Normal], Nonempty (N ≃* Multiplicative ℤ) →
        rationalCD (G ⧸ N) < rationalCD G := by
  sorry

end OMA.S_mo_267274
