import Mathlib

/-!
# Character subquotients of the algebraic regular representation

Source: https://mathoverflow.net/questions/456021
Credit: @marcusbuffett

The regular representation here is the group algebra, with finitely supported
coefficients and left translations. A character occurs as a subquotient if a
translation-invariant subspace maps onto its one-dimensional representation.
The first clause states that for the infinite cyclic group the trivial
character is a quotient of both the whole regular representation and a proper
invariant subspace. The second clause gives a multiplicity-one statement for
quotients of the whole regular representation, for every one-dimensional target.
-/

namespace OMA.S_mo_456021

abbrev G := Multiplicative ℤ
abbrev R := MonoidAlgebra ℂ G

theorem main :
    (∃ (p q : R →ₗ[ℂ] ℂ),
      p.ker ≠ ⊤ ∧ Function.Surjective p ∧ Function.Surjective (q.domRestrict p.ker) ∧
      (∀ g x, p (Representation.leftRegular ℂ G g x) = p x) ∧
      (∀ g x, x ∈ p.ker →
        Representation.leftRegular ℂ G g x ∈ p.ker ∧
        q (Representation.leftRegular ℂ G g x) = q x)) ∧
    (∀ (H : Type) [Group H] (χ : Representation ℂ H ℂ)
      (f g : (Representation.leftRegular ℂ H).IntertwiningMap χ),
      f (MonoidAlgebra.single 1 1) ≠ 0 → ∃ c : ℂ, g = c • f) := by
  sorry

end OMA.S_mo_456021
