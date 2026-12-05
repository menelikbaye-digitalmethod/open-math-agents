import Mathlib

/-! # Bar construction and space of homotopy invariant functionals

Source: https://mathoverflow.net/questions/309773

We work with the first three spaces of the de Rham complex abstractly: `d₀`
and `d₁` are its first two differentials. In the reduced model the one-letter
space `X` complements the exact one-forms. The empty word has coefficients
in `k`, not in the space of smooth functions. In lengths at most one there
are no neighboring letters to wedge.
-/
namespace OMA.S_mo_309773

variable (k A₀ A₁ A₂ : Type*) [Field k]
  [AddCommGroup A₀] [Module k A₀] [AddCommGroup A₁] [Module k A₁]
  [AddCommGroup A₂] [Module k A₂]

/-- Exact forms viewed inside the space of closed forms. -/
def boundaries (d₀ : A₀ →ₗ[k] A₁) (d₁ : A₁ →ₗ[k] A₂) : Submodule k (LinearMap.ker d₁) :=
  d₀.range.comap (LinearMap.ker d₁).subtype

/-- The bar differential on a scalar empty word plus a one-letter word. -/
def barD (d₁ : A₁ →ₗ[k] A₂) (X : Submodule k A₁) : (k × X) →ₗ[k] A₂ :=
  d₁.comp (X.subtype.comp (LinearMap.snd k k X))

theorem main : ∀ (d₀ : A₀ →ₗ[k] A₁) (d₁ : A₁ →ₗ[k] A₂),
    d₁.comp d₀ = 0 → ∀ X : Submodule k A₁, IsCompl d₀.range X →
    ∃ F : (LinearMap.ker (barD k A₁ A₂ d₁ X)) ≃ₗ[k]
      (k × ((LinearMap.ker d₁) ⧸ boundaries k A₀ A₁ A₂ d₀ d₁)),
      ∀ b, F b = (b.val.1, Submodule.Quotient.mk (⟨(b.val.2 : A₁), b.property⟩ : LinearMap.ker d₁)) := by sorry

end OMA.S_mo_309773
