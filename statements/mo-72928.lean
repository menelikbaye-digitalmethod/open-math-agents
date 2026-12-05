import Mathlib

/-! Source: https://mathoverflow.net/questions/72928 -/

namespace OMA.S_mo_72928

/-- The augmentation sends every group element to one. -/
noncomputable abbrev augmentation (G : Type) [Group G] : MonoidAlgebra ℤ G →ₐ[ℤ] ℤ :=
  MonoidAlgebra.lift ℤ ℤ G 1

/-- The augmentation ideal, viewed as an abelian group. -/
noncomputable abbrev AugIdeal (G : Type) [Group G] :=
  LinearMap.ker (augmentation G).toLinearMap

/-- The square of the augmentation ideal, as a subgroup of the augmentation ideal. -/
noncomputable def augSquare (G : Type) [Group G] : Submodule ℤ (AugIdeal G) :=
  Submodule.span ℤ {z | ∃ a b : AugIdeal G,
    (z : MonoidAlgebra ℤ G) = (a : MonoidAlgebra ℤ G) * (b : MonoidAlgebra ℤ G)}

/-- The augmentation element associated with a group element. -/
noncomputable def delta (G : Type) [Group G] (g : G) : AugIdeal G :=
  ⟨MonoidAlgebra.of ℤ G g - 1, by simp [augmentation]⟩

/-- The abelianization map on the integral group ring identifies the augmentation ideal modulo its square with the additive abelianization. -/
theorem main : ∀ (G : Type) [Group G],
    ∃ e : (AugIdeal G ⧸ augSquare G) ≃+ Additive (Abelianization G),
      ∀ g, e ((augSquare G).mkQ (delta G g)) = Additive.ofMul (Abelianization.of g) := by sorry

end OMA.S_mo_72928
