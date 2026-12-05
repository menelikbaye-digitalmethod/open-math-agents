import Mathlib

/-!
# MathOverflow 456047

Source: https://mathoverflow.net/questions/456047

A space is `κ`-Lindelöf (also called `κ`-compact) if every open cover
admits a subcover of cardinality strictly less than `κ`. In particular,
compact spaces are exactly the `ℵ₀`-Lindelöf spaces. The opposite of
the category of compact Hausdorff spaces is locally presentable, by
Gelfand duality.

Question 1: for a cardinal `κ`, is the opposite of the category of
`κ`-Lindelöf Hausdorff spaces complete and cocomplete?

Question 2: is that opposite category locally presentable?

(As noted in the source, an analogue of Tychonoff's theorem for
`κ`-Lindelöf spaces holds if and only if `κ` is a strongly compact
cardinal, so the questions are most interesting in that case, but
they are stated for an arbitrary cardinal.)
-/

open CategoryTheory CategoryTheory.Limits Topology

namespace OMA.S_mo_456047

universe u

/-- A space is `κ`-Lindelöf if every open cover has a subcover of
cardinality strictly less than `κ`. -/
def IsCardinalLindelof (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {ι : Type u} (U : ι → Set X),
    (∀ i, IsOpen (U i)) →
      Set.univ ⊆ ⋃ i, U i →
        ∃ s : Set ι, Cardinal.mk s < κ ∧ Set.univ ⊆ ⋃ i ∈ s, U i

/-- The property of being a `κ`-Lindelöf Hausdorff space, as a predicate
on objects of `TopCat`. -/
def isLindelofHausdorff (κ : Cardinal.{u}) : ObjectProperty TopCat.{u} :=
  fun X => IsCardinalLindelof κ X ∧ T2Space X

/-- The category of `κ`-Lindelöf Hausdorff spaces and continuous maps. -/
abbrev LindelofHausdorff (κ : Cardinal.{u}) :=
  (isLindelofHausdorff κ).FullSubcategory

/-- For every cardinal `κ`, is the opposite of the category of
`κ`-Lindelöf Hausdorff spaces complete, cocomplete, and locally
presentable? -/
theorem main :
    ∀ (κ : Cardinal.{u}),
      HasLimits (LindelofHausdorff κ)ᵒᵖ ∧
        HasColimits (LindelofHausdorff κ)ᵒᵖ ∧
          IsLocallyPresentable (LindelofHausdorff κ)ᵒᵖ := by
  sorry

end OMA.S_mo_456047
