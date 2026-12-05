import Mathlib

/-!
# A one-dimensional character kills the commutator subgroup

In the question, 1+z lies in [G,G] and acts nontrivially on V. A
one-dimensional complex representation cannot have this property: every
homomorphism from a group to an abelian group sends its commutator subgroup
to the identity. We formalize this general group-theoretic obstruction.

Source: https://mathoverflow.net/questions/443967
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_443967

theorem main : ∀ (G A : Type*) [Group G] [CommGroup A] (χ : G →* A) (g : G),
    g ∈ commutator G → χ g = 1 := by sorry

end OMA.S_mo_443967