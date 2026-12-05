import Mathlib

/-!
# MO 50018: a question on cosets

Source: https://mathoverflow.net/questions/50018
Credit: @antonumias24-tech

The question. Let `G₁, G₂, G₃` be subgroups of finite index of a group `G`, and suppose there are
`x₁, x₂, x₃ ∈ G` such that the right cosets `G₁x₁, G₂x₂, G₃x₃` are pairwise disjoint and
* `G₁G₂x₂ ∪ G₁G₃x₃ = G₂x₂ ∪ G₃x₃`,
* `G₂G₁x₁ ∪ G₂G₃x₃ = G₁x₁ ∪ G₃x₃`,
* `G₃G₁x₁ ∪ G₃G₂x₂ = G₁x₁ ∪ G₂x₂`.
Must at least two of the indices `|G : G₁|, |G : G₂|, |G : G₃|` be equal?

Translation choices.
* `G` is any group; the subgroups have `Subgroup.FiniteIndex`, and `|G : Gᵢ|` is `Subgroup.index`.
* The coset `Gᵢxᵢ` is the pointwise product of sets `(Gᵢ : Set G) * {xᵢ}`, and `GᵢGⱼxⱼ` is
  `(Gᵢ : Set G) * ((Gⱼ : Set G) * {xⱼ})` (pointwise products of sets are associative); `x₁, x₂, x₃`
  are arbitrary elements of `G` (as confirmed by the asker).
* `main` states the positive answer to the question.
-/

namespace OMA.S_mo_50018

open Pointwise

/-- Under the hypotheses of the question, at least two of the three indices are equal. -/
theorem main : ∀ (G : Type) [Group G] (G₁ G₂ G₃ : Subgroup G) [G₁.FiniteIndex] [G₂.FiniteIndex]
    [G₃.FiniteIndex] (x₁ x₂ x₃ : G),
    Disjoint ((G₁ : Set G) * {x₁}) ((G₂ : Set G) * {x₂}) →
    Disjoint ((G₂ : Set G) * {x₂}) ((G₃ : Set G) * {x₃}) →
    Disjoint ((G₁ : Set G) * {x₁}) ((G₃ : Set G) * {x₃}) →
    (G₁ : Set G) * ((G₂ : Set G) * {x₂}) ∪ (G₁ : Set G) * ((G₃ : Set G) * {x₃}) =
      (G₂ : Set G) * {x₂} ∪ (G₃ : Set G) * {x₃} →
    (G₂ : Set G) * ((G₁ : Set G) * {x₁}) ∪ (G₂ : Set G) * ((G₃ : Set G) * {x₃}) =
      (G₁ : Set G) * {x₁} ∪ (G₃ : Set G) * {x₃} →
    (G₃ : Set G) * ((G₁ : Set G) * {x₁}) ∪ (G₃ : Set G) * ((G₂ : Set G) * {x₂}) =
      (G₁ : Set G) * {x₁} ∪ (G₂ : Set G) * {x₂} →
    G₁.index = G₂.index ∨ G₂.index = G₃.index ∨ G₁.index = G₃.index := by
  sorry

end OMA.S_mo_50018
