import Mathlib

/-!
# Compatible splittings of a diagram of short exact sequences

Source: https://mathoverflow.net/questions/149701

Both rows must split. For any chosen splittings, the first component of the
off-diagonal term of the middle map is a map `σ : C → D`. Compatible splittings
exist exactly when this term lies in the image of the map sending
`(u,v)` to `v ∘ α - γ ∘ u`.
-/

namespace OMA.S_mo_149701

theorem main :
    ∀ (R A B C D E F : Type) [Ring R]
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
      [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C) (k : D →ₗ[R] E) (h : E →ₗ[R] F)
      (γ : A →ₗ[R] D) (β : B →ₗ[R] E) (α : C →ₗ[R] F),
      Function.Injective f → Function.Exact f g →
      Function.Injective k → Function.Exact k h →
      β.comp f = k.comp γ → h.comp β = α.comp g →
      ((∃ (s : C →ₗ[R] B) (t : F →ₗ[R] E),
          g.comp s = LinearMap.id ∧ h.comp t = LinearMap.id ∧ β.comp s = t.comp α) ↔
        (∃ (s₀ : C →ₗ[R] B) (t₀ : F →ₗ[R] E),
          g.comp s₀ = LinearMap.id ∧ h.comp t₀ = LinearMap.id) ∧
        ∀ (s₀ : C →ₗ[R] B) (t₀ : F →ₗ[R] E),
          g.comp s₀ = LinearMap.id → h.comp t₀ = LinearMap.id →
          ∃ σ : C →ₗ[R] D, k.comp σ = β.comp s₀ - t₀.comp α ∧
            ∃ (u : C →ₗ[R] A) (v : F →ₗ[R] D), γ.comp u + σ = v.comp α) := by
  sorry

end OMA.S_mo_149701
