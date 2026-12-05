import Mathlib

/-! # Intermediate extension and perverse cohomologies
https://mathoverflow.net/questions/338026

We test the asserted implication on smooth zero-dimensional varieties (finite
sets of points). Sheaves here are families of stalks, and both stalk and
costalk are evaluation, so the middle perversity bounds at every point are
the ordinary degree-zero bounds. For a clopen inclusion, both shriek and star
extension are extension by zero; their intermediate image thus has the given
stalks inside and zero stalks outside. We take A = U.
-/
namespace OMA.S_mo_338026
open CategoryTheory CategoryTheory.Limits
abbrev Vec := ModuleCat.{0} ℚ
abbrev Cpx := CochainComplex Vec ℤ

theorem main : ∀ (X : Type) [Fintype X] [TopologicalSpace X] [DiscreteTopology X]
    (U V : Set X), IsLocallyClosed U → IsLocallyClosed V → U ∪ V = Set.univ →
    ¬ U ⊆ closure V → ∀ (R : X → Cpx) (S : U → Vec),
    (∀ x i, FiniteDimensional ℚ ((R x).X i)) →
    (∃ a b : ℤ, ∀ x i, i < a ∨ b < i → IsZero ((R x).X i)) →
    (∀ x : U, Nonempty (R x ≅ (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj (S x))) →
    ∃ i : ℤ, (∀ x : U, Nonempty ((R x).homology i ≅ S x)) ∧
      ∀ x ∉ U, IsZero ((R x).homology i) := by sorry
end OMA.S_mo_338026
