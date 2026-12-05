import Mathlib

/-! Source: https://mathoverflow.net/questions/168333 -/

open scoped TensorProduct

namespace OMA.S_mo_168333

abbrev Characters (G : Type) [AddCommGroup G] [TopologicalSpace G] :=
  G →ₜ+ AddCircle (1 : ℝ)

/-- The dual of the discrete tensor product consists of circle-valued
bicharacters on the character groups of the two compact groups.
The isomorphism evaluates each tensor character on pure tensors. -/
theorem main : ∀ (G H : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [CompactSpace H] [T2Space H],
    ∃ e : ((Characters G ⊗[ℤ] Characters H) →ₗ[ℤ] AddCircle (1 : ℝ)) ≃+
      (Characters G →ₗ[ℤ] Characters H →ₗ[ℤ] AddCircle (1 : ℝ)),
      ∀ f g h, e f g h = f (g ⊗ₜ[ℤ] h) := by sorry

end OMA.S_mo_168333
