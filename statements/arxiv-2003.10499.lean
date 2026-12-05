import Mathlib

/-!
# A direct sum of morphisms is split iff each summand is split

Source: https://arxiv.org/abs/2003.10499 (Dave Benson, Pavel Etingof, Victor Ostrik,
New incompressible symmetric tensor categories in positive characteristic, Section 2.2,
Lemma 2.1, label dirsum)

> Recall that a morphism f : X → Y in T is called split if it is a direct sum of a zero
> morphism and an isomorphism. In other words, f is split if it is a composition ι ∘ π where
> π is a split epimorphism (projection to a direct summand) and ι is a split monomorphism
> (inclusion of a direct summand).
>
> Lemma 2.1. The direct sum of two morphisms is split if and only if each summand is split.

What is stated: Lemma 2.1, with split taken in the second (in other words) form of the paper's
definition: f = ι ∘ π for some split epimorphism π and some split monomorphism ι. In the paper
the ambient category T is a k-linear rigid monoidal Karoubian category with finite dimensional
Hom spaces; the lemma only concerns the additive structure, so it is stated here for every
preadditive category C with binary biproducts in which every idempotent splits (Karoubian).
The paper's categories T are of this kind, so this statement contains the paper's lemma.

Conventions: composition in Mathlib is diagrammatic, so `π ≫ ι` is ι ∘ π. `IsSplitEpi π` /
`IsSplitMono ι` are Mathlib's split epimorphisms / monomorphisms. The direct sum f₁ ⊕ f₂ of
f₁ : X₁ ⟶ Y₁ and f₂ : X₂ ⟶ Y₂ is `biprod.map f₁ f₂ : X₁ ⊞ X₂ ⟶ Y₁ ⊞ Y₂`. Karoubian is
`IsIdempotentComplete C` together with the additive structure (`Preadditive C` and
`HasBinaryBiproducts C`).
-/

namespace OMA.S_arxiv_2003_10499

open CategoryTheory CategoryTheory.Limits

universe v u

/-- A morphism `f : X ⟶ Y` is split if `f = ι ∘ π` (written `π ≫ ι`) with `π` a split
epimorphism and `ι` a split monomorphism. -/
def IsSplitMor {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (π : X ⟶ Z) (ι : Z ⟶ Y), IsSplitEpi π ∧ IsSplitMono ι ∧ f = π ≫ ι

theorem main : ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
    [IsIdempotentComplete C] {X₁ X₂ Y₁ Y₂ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂),
    IsSplitMor (biprod.map f₁ f₂) ↔ IsSplitMor f₁ ∧ IsSplitMor f₂ := by
  sorry

end OMA.S_arxiv_2003_10499
