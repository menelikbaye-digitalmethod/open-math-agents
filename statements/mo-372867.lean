import Mathlib

/-!
# Grothendieck axioms and sheaf categories (failure of AB6)

Source: https://mathoverflow.net/questions/372867

For a Grothendieck site `(C, J)`, the category `Sheaf J AddCommGrpCat` of abelian sheaves is a
Grothendieck abelian category (in particular, it satisfies AB5: filtered colimits are exact).
The question asks whether `Sheaf J AddCommGrpCat` also satisfies Grothendieck's axiom AB6 —
that for every family of filtered diagrams `F j : I j ⥤ 𝒜` (`j : J`), the canonical comparison
morphism
`colimit (α ↦ ∏_j (F j).obj (α j)) ⟶ ∏_j colimit (F j)`
is an isomorphism.

Answer stated here: no, AB6 does not hold for `Sheaf J AddCommGrpCat` on every site `(C, J)`.
In fact, AB6 already fails for abelian sheaves on the topological space `ℚ` (`TopCat.of ℚ`),
even for a family of `ℕ`-indexed directed chains of monomorphisms (subsheaves), where the
canonical AB6 comparison morphism fails to be an epimorphism (and hence is not an isomorphism).

Reading choices:
* `ab6ProdDiagram J I F` is the functor `(∀ j, I j) ⥤ 𝒜` sending `α ↦ ∏ᶜ fun j => (F j).obj (α j)`.
* `ab6Comparison J I F : colimit (ab6ProdDiagram J I F) ⟶ ∏ᶜ fun j => colimit (F j)` is the
  canonical comparison morphism induced by `Pi.map (fun j => colimit.ι (F j) (α j))`.
* `SatisfiesAB6 𝒜` asserts that `ab6Comparison J I F` is an isomorphism for every small family
  of small filtered diagrams `F j : I j ⥤ 𝒜`.
-/

namespace OMA.S_mo_372867

open CategoryTheory CategoryTheory.Limits

universe v u

/-- The product functor `(∀ j, I j) ⥤ 𝒜` sending `α ↦ ∏ᶜ fun j => (F j).obj (α j)`. -/
noncomputable def ab6ProdDiagram {𝒜 : Type u} [Category.{v} 𝒜] [HasProducts.{v} 𝒜]
    (J : Type v) (I : J → Type v) [∀ j, SmallCategory (I j)]
    (F : ∀ j, I j ⥤ 𝒜) : (∀ j, I j) ⥤ 𝒜 where
  obj α := ∏ᶜ fun j => (F j).obj (α j)
  map f := Limits.Pi.map fun j => (F j).map (f j)
  map_id α := by
    apply Limits.Pi.hom_ext
    intro j
    simp
  map_comp f g := by
    apply Limits.Pi.hom_ext
    intro j
    simp

/-- The canonical AB6 comparison morphism
`colimit (α ↦ ∏_j F_j(α_j)) ⟶ ∏_j colimit F_j`. -/
noncomputable def ab6Comparison {𝒜 : Type u} [Category.{v} 𝒜]
    [HasProducts.{v} 𝒜] [HasFilteredColimitsOfSize.{v, v} 𝒜]
    (J : Type v) (I : J → Type v) [∀ j, SmallCategory (I j)] [∀ j, IsFiltered (I j)]
    (F : ∀ j, I j ⥤ 𝒜) :
    colimit (ab6ProdDiagram J I F) ⟶ ∏ᶜ fun j => colimit (F j) :=
  colimit.desc (ab6ProdDiagram J I F)
    { pt := ∏ᶜ fun j => colimit (F j)
      ι :=
        { app := fun α => Limits.Pi.map fun j => colimit.ι (F j) (α j)
          naturality := fun α β f => by
            apply Limits.Pi.hom_ext
            intro j
            simp [ab6ProdDiagram] } }

/-- Grothendieck's axiom AB6 for a category `𝒜` with small products and small filtered colimits:
filtered colimits commute with arbitrary products, i.e., `ab6Comparison` is always an
isomorphism. -/
def SatisfiesAB6 (𝒜 : Type u) [Category.{v} 𝒜]
    [HasProducts.{v} 𝒜] [HasFilteredColimitsOfSize.{v, v} 𝒜] : Prop :=
  ∀ (J : Type v) (I : J → Type v) [∀ j, SmallCategory (I j)] [∀ j, IsFiltered (I j)]
    (F : ∀ j, I j ⥤ 𝒜), IsIso (ab6Comparison J I F)

theorem main :
    (¬ ∀ (C : Type) [SmallCategory C] (J : GrothendieckTopology C),
      SatisfiesAB6 (Sheaf J AddCommGrpCat.{0})) ∧
    (∃ (J : Type) (F : J → (ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℚ))),
      (∀ (j : J) (n m : ℕ) (h : n ≤ m), Mono ((F j).map (homOfLE h))) ∧
      ¬ Epi (ab6Comparison J (fun _ => ℕ) F)) := by
  sorry

end OMA.S_mo_372867
