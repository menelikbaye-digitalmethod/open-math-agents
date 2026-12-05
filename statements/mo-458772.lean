import Mathlib

/-!
# Finite fixed fields of the first Weyl division algebra

Source: https://mathoverflow.net/questions/458772

The post asks about finite groups of automorphisms of the first Weyl division
algebra over the complex numbers. It identifies the corresponding invariant-field
question: must the elements fixed by any such group form a division algebra
isomorphic to the first Weyl division algebra over the complex numbers?

A Weyl pair generates a copy of the first Weyl algebra because that algebra is
simple in characteristic zero. The right-fraction condition identifies its
classical Ore division ring of fractions. The range of the embedding in the
conclusion is precisely the fixed division algebra.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_458772

/-- A division algebra of right fractions of a first Weyl algebra over the complex numbers. -/
def IsFirstWeylDivisionAlgebra (D : Type) [DivisionRing D] [Algebra ℂ D] : Prop :=
  ∃ x d : D, d * x - x * d = 1 ∧
    ∀ z : D, ∃ a ∈ Algebra.adjoin ℂ ({x, d} : Set D),
      ∃ b ∈ Algebra.adjoin ℂ ({x, d} : Set D), b ≠ 0 ∧ z = a * b⁻¹

theorem main :
    ∀ (D : Type) [DivisionRing D] [Algebra ℂ D], IsFirstWeylDivisionAlgebra D →
    ∀ (G : Subgroup (D ≃ₐ[ℂ] D)) [Finite G],
      ∃ e : D →ₐ[ℂ] D, Function.Injective e ∧
        Set.range e = {z : D | ∀ g : G, (g : D ≃ₐ[ℂ] D) z = z} := by
  sorry

end OMA.S_mo_458772
