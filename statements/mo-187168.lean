import Mathlib

/-!
# Does every commutative $*$-algebra of operators on a prehilbert space have a character?

Source: https://mathoverflow.net/questions/187168
Credit: @huddster2000

Let `A` be a complex commutative algebra with involution (a not necessarily unital
commutative `*`-algebra over `ℂ`; the involution is conjugate-linear). Suppose there is
a non-zero algebra homomorphism `π : A → L(V)` into the algebra of all (not necessarily
bounded) linear operators on a pre-Hilbert space `V` (a complex inner product space,
not assumed complete) such that `⟪π a v, w⟫ = ⟪v, π (a*) w⟫` for all `a, v, w`. The
question asks whether there must exist a non-zero `*`-homomorphism `φ : A → ℂ`.
-/

namespace OMA.S_mo_187168

open scoped InnerProductSpace

theorem main : ∀ (A : Type) [NonUnitalCommRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : A →ₙₐ[ℂ] Module.End ℂ V), π ≠ 0 →
    (∀ (a : A) (v w : V), ⟪π a v, w⟫_ℂ = ⟪v, π (star a) w⟫_ℂ) →
    ∃ φ : A →⋆ₙₐ[ℂ] ℂ, φ ≠ 0 := by
  sorry

end OMA.S_mo_187168
