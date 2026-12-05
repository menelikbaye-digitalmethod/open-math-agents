import Mathlib
/-! # A cohomology class associated with a complex representation of a group
https://mathoverflow.net/questions/232090
-/
namespace OMA.S_mo_232090
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
noncomputable def moving (ρ : G →* V ≃ₗ[ℂ] V) (g : G) : Submodule ℂ V :=
  ⨆ a : {a : ℂ // a ≠ 1}, Module.End.eigenspace (ρ g).toLinearMap a.val

def conj (h g : G) := h*g*h⁻¹

def Cocycle (L : G → G → ℂˣ) := ∀ a b g, L (a*b) g = L b g * L a (conj b g)

def Cohomologous (L M : G → G → ℂˣ) := ∃ u : G → ℂˣ, ∀ h g, M h g = L h g * u g / u (conj h g)

/-- Characterization on the centralizers of the class represented in the conjugation bar complex. The transport equation is written after pulling back along h, on tuples of vectors. -/
theorem main : ∀ [Finite G] [FiniteDimensional ℂ V] (ρ : G →* V ≃ₗ[ℂ] V)
    (ω : (g : G) → (moving ρ g [⋀^Fin (Module.finrank ℂ (moving ρ g))]→ₗ[ℂ] ℂ))
    (_ : ∀ g, ω g ≠ 0) (L : G → G → ℂˣ), Cocycle L →
    (∀ h g, Commute h g → ∀ (T : moving ρ g ≃ₗ[ℂ] moving ρ g),
      (∀ x, (T x : V) = ρ h x) → ∀ x, ω g x = (L h g : ℂ) * ω g (T ∘ x)) →
    ∀ M : G → G → ℂˣ, Cocycle M → (Cohomologous L M ↔
      ∀ h g, Commute h g → ∀ (T : moving ρ g ≃ₗ[ℂ] moving ρ g),
        (∀ x, (T x : V) = ρ h x) → M h g = (LinearEquiv.det T)⁻¹) := by sorry
end OMA.S_mo_232090
