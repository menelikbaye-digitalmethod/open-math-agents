import Mathlib

/-!
Source: https://mathoverflow.net/questions/253275
Credit: @joaonevess

It can be shown quite readily that an equation such as 1 + 1 + 2 = 1 + 3
cannot be realized in terms of direct sums of indecomposable groups.

The question asks for a proof that no torsion-free abelian group has both
direct decompositions with the indicated ranks of indecomposable summands.
An abelian group is viewed as a ℤ-module under integer multiplication,
torsion-freeness uses Module.IsTorsionFree, and rank is Module.rank over ℤ.
A summand is indecomposable if any two complementary subgroups include
the zero subgroup. Finite direct sums are products, and the isomorphism
between the two products expresses that they are decompositions of one
group.

The answer beginning with I switch notation to make it intuitive proves
the claim using projections between the rank-one summands. The proof uses
the same projections and a Bézout combination to split off a rank-one
summand from the supposed indecomposable rank-three group.
-/

namespace OMA.S_mo_253275

def Indecomposable (A : Type) [AddCommGroup A] : Prop :=
  ∀ S T : Submodule ℤ A, IsCompl S T → S = ⊥ ∨ T = ⊥

theorem main :
    ∀ (B₁ B₂ B₃ C₁ C₂ : Type)
      [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
      [AddCommGroup C₁] [AddCommGroup C₂]
      [Module.IsTorsionFree ℤ B₁] [Module.IsTorsionFree ℤ B₂] [Module.IsTorsionFree ℤ B₃]
      [Module.IsTorsionFree ℤ C₁] [Module.IsTorsionFree ℤ C₂],
      Module.rank ℤ B₁ = 1 → Module.rank ℤ B₂ = 1 → Module.rank ℤ B₃ = 2 →
      Module.rank ℤ C₁ = 1 → Module.rank ℤ C₂ = 3 →
      Indecomposable B₁ → Indecomposable B₂ → Indecomposable B₃ →
      Indecomposable C₁ → Indecomposable C₂ →
      ¬ Nonempty (((B₁ × B₂) × B₃) ≃ₗ[ℤ] (C₁ × C₂)) := by
  sorry

end OMA.S_mo_253275
