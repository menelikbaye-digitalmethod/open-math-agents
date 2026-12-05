import OMAStatements.S_mo_149701
import Mathlib

namespace W200a

theorem factor_through {R A B C X : Type} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup X] [Module R X]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (ψ : X →ₗ[R] B) (hψ : g.comp ψ = 0) : ∃ u : X →ₗ[R] A, f.comp u = ψ := by
  have hr : ∀ x, ψ x ∈ LinearMap.range f := by
    intro x
    have h1 : g (ψ x) = 0 := by
      have := LinearMap.congr_fun hψ x
      rwa [LinearMap.comp_apply, LinearMap.zero_apply] at this
    obtain ⟨a, ha⟩ := (hfg (ψ x)).1 h1
    exact ⟨a, ha⟩
  refine ⟨((LinearEquiv.ofInjective f hf).symm : LinearMap.range f →ₗ[R] A).comp
    (ψ.codRestrict (LinearMap.range f) hr), ?_⟩
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective f hf)
    (ψ.codRestrict (LinearMap.range f) hr x)
  have h2 := congrArg Subtype.val this
  simp

end W200a

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh h1 h2
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨⟨s, t, hs, ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    obtain ⟨u₁, hu₁⟩ := W200a.factor_through f g hf hfg (s₀ - s) (by
      rw [LinearMap.comp_sub, hs₀, hs, sub_self])
    obtain ⟨v₁, hv₁⟩ := W200a.factor_through k h hk hkh (t₀ - t) (by
      rw [LinearMap.comp_sub, ht₀, ht, sub_self])
    have hs₀' : s₀ = s + f.comp u₁ := by rw [hu₁]; abel
    have ht₀' : t₀ = t + k.comp v₁ := by rw [hv₁]; abel
    refine ⟨γ.comp u₁ - v₁.comp α, ?_, -u₁, -v₁, ?_⟩
    · rw [hs₀', ht₀', LinearMap.comp_add, LinearMap.add_comp, hst, LinearMap.comp_sub,
        ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h1,
        LinearMap.comp_assoc]
      abel
    · rw [LinearMap.comp_neg, LinearMap.neg_comp]
      abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, H⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := H s₀ t₀ hs₀ ht₀
    have hgf : g.comp f = 0 := by
      ext a
      exact (hfg (f a)).2 ⟨a, rfl⟩
    have hhk : h.comp k = 0 := by
      ext a
      exact (hkh (k a)).2 ⟨a, rfl⟩
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hgf, hs₀]; simp
    · rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hhk, ht₀]; simp
    · have hσ' : σ = v.comp α - γ.comp u := by rw [← huv]; abel
      have e1 : β.comp (s₀ + f.comp u) = β.comp s₀ + k.comp (γ.comp u) := by
        rw [LinearMap.comp_add, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc]
      have e2 : (t₀ + k.comp v).comp α = t₀.comp α + k.comp (v.comp α) := by
        rw [LinearMap.add_comp, LinearMap.comp_assoc]
      have e3 : β.comp s₀ = k.comp σ + t₀.comp α := by rw [hσ]; abel
      rw [e1, e2, e3, hσ', LinearMap.comp_sub]
      abel
