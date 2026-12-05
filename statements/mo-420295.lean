import Mathlib

/-! Source: https://mathoverflow.net/questions/420295 -/

namespace OMA.S_mo_420295

open CategoryTheory CategoryTheory.Abelian

/-- For the module-map extension question, the obstruction is the connecting
class in Ext¹ of the quotient. After choosing one extension, all extensions
are obtained uniquely by adding a map from the quotient. -/
theorem main :
    ∀ (R : Type) [Ring R] (s : ShortComplex (ModuleCat.{0} R))
      (hs : s.ShortExact) (k : ModuleCat.{0} R) (φ : s.X₁ ⟶ k),
      (hs.extClass.comp (Ext.mk₀ φ) (show 1 + 0 = 1 by decide) = 0 ↔
        ∃ ψ : s.X₂ ⟶ k, s.f ≫ ψ = φ) ∧
      (∀ ψ₀ : s.X₂ ⟶ k, s.f ≫ ψ₀ = φ →
        ∀ ψ : s.X₂ ⟶ k, s.f ≫ ψ = φ →
          ∃! θ : s.X₃ ⟶ k, ψ = ψ₀ + s.g ≫ θ) := by sorry

end OMA.S_mo_420295
