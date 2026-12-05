import OMAStatements.S_mo_344978
import Mathlib

namespace MO344978

abbrev V := ℕ →₀ ℚ
abbrev R := Module.End ℚ V

/-- `V ≅ V × V` -/
noncomputable def σ : V ≃ₗ[ℚ] V × V :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

/-- `R ≅ R × R` as left `R`-modules (`R` acts by post-composition) -/
noncomputable def Φ : R →ₗ[R] R × R where
  toFun x := (x ∘ₗ (σ.symm : V × V →ₗ[ℚ] V) ∘ₗ LinearMap.inl ℚ V V,
    x ∘ₗ (σ.symm : V × V →ₗ[ℚ] V) ∘ₗ LinearMap.inr ℚ V V)
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp [Module.End.mul_apply]

noncomputable def Ψ : R × R →ₗ[R] R where
  toFun p := (LinearMap.coprod p.1 p.2) ∘ₗ (σ : V →ₗ[ℚ] V × V)
  map_add' p q := by ext; simp; abel
  map_smul' r p := by ext; simp [Module.End.mul_apply]

lemma ΦΨ (p : R × R) : Φ (Ψ p) = p := by
  ext v <;> simp [Ψ, Φ]

/-- the embedding `x ↦ Ψ (x, 0)` -/
noncomputable def g : R →ₗ[R] R := Ψ ∘ₗ LinearMap.inl R R R

lemma g_inj : Function.Injective g := by
  intro x y h
  have := congrArg (fun z => (Φ z).1) h
  simpa [g, ΦΨ] using this

noncomputable def e : R →ₗ[R] R := g ∘ₗ LinearMap.fst R R R ∘ₗ Φ

lemma e_apply (x : R) : e x = g (Φ x).1 := rfl

theorem solution : type_of% @OMA.S_mo_344978.main := by
  refine ⟨R, inferInstance, R, inferInstance, inferInstance, inferInstance, e, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, e_apply, g, LinearMap.inl_apply, ΦΨ]
  · intro h
    have h1 := LinearMap.congr_fun h (Ψ (0, 1))
    rw [e_apply, ΦΨ, LinearMap.id_apply] at h1
    have h2 := congrArg (fun z => (Φ z).2) h1
    simp only [g, LinearMap.comp_apply, LinearMap.inl_apply, ΦΨ] at h2
    have h3 : (1 : R) ≠ 0 := one_ne_zero
    exact h3 h2.symm
  · have hr : LinearMap.range e = LinearMap.range g := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩; exact ⟨(Φ x).1, rfl⟩
      · rintro _ ⟨x, rfl⟩
        refine ⟨g x, ?_⟩
        simp only [e_apply, g, LinearMap.comp_apply, LinearMap.inl_apply, ΦΨ]
    exact ⟨(LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective g g_inj).symm⟩

end MO344978

theorem OMA.solution : type_of% @OMA.S_mo_344978.main := MO344978.solution
