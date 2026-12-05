import OMAStatements.S_mo_295473
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_295473.main := by
  intro X X₀ i hi V
  let C : Set X := i '' ((V : Set X₀)ᶜ)
  have hC : IsClosed C :=
    i.isClosedEmbedding.isClosed_iff_image_isClosed.mp V.isOpen.isClosed_compl
  let U : X.Opens := ⟨Cᶜ, hC.isOpen_compl⟩
  have htrace : i ⁻¹ᵁ U = V := by
    ext x
    change (i x ∉ i '' ((V : Set X₀)ᶜ)) ↔ x ∈ (V : Set X₀)
    constructor
    · intro h
      by_contra hn
      exact h ⟨x, hn, rfl⟩
    · intro h hx
      obtain ⟨y, hy, he⟩ := hx
      have e : y = x := i.isClosedEmbedding.injective he
      subst y
      exact hy h
  refine ⟨U, htrace, rfl, ?_⟩
  intro W hW x hx
  change x ∉ C
  rintro ⟨y, hy, rfl⟩
  apply hy
  rw [← hW]
  exact hx
