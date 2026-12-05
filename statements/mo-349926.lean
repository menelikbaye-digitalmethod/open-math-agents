import Mathlib

/-!
# Finite groups with no central chief factor and unbounded commutator width

Source: https://mathoverflow.net/questions/349926
Credit: @petepp2

The commutator width of a group is the least `n` such that every product of commutators is a
product of `n` commutators. Richard Lyons and Derek Holt answered the original question in the
comments: there are finite perfect centerless groups of unbounded commutator width.

The refined question (suggested by Lyons) is: are there finite groups with no central chief
factor, i.e. all of whose quotients have trivial center, and with unbounded commutator width?
(Such groups are automatically perfect.) We state the positive answer.
-/

namespace OMA.S_mo_349926

/-- MathOverflow 349926: for every `n` there is a finite group all of whose quotients are
centerless, with an element of the commutator subgroup that is not a product of `n` commutators. -/
theorem main : ∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G),
    (∀ (N : Subgroup G) [N.Normal], Subgroup.center (G ⧸ N) = ⊥) ∧
    ∃ g ∈ commutator G, ¬ ∃ (a b : Fin n → G),
      g = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod := by
  sorry

end OMA.S_mo_349926
