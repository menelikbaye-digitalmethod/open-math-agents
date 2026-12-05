import OMAStatements.S_arxiv_1911_04281
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_04281.main := by
  intro C _ _ _ hfd S hS ⟨e⟩
  have := hS.mono_f
  let fs : (S.X₃ ⟶ S.X₁) →ₗ[ℂ] (S.X₃ ⟶ S.X₂) := Linear.rightComp ℂ S.X₃ S.f
  let gs : (S.X₃ ⟶ S.X₂) →ₗ[ℂ] (S.X₃ ⟶ S.X₃) := Linear.rightComp ℂ S.X₃ S.g
  have hfs : Function.Injective fs := fun a b h => (cancel_mono S.f).1 h
  have hker : LinearMap.ker gs = LinearMap.range fs := by
    ext ψ
    simp only [LinearMap.mem_ker, LinearMap.mem_range, gs, fs, Linear.rightComp_apply]
    constructor
    · intro h; exact ⟨hS.exact.lift ψ h, hS.exact.lift_f ψ h⟩
    · rintro ⟨φ, rfl⟩; simp
  let E : (S.X₃ ⟶ S.X₂) ≃ₗ[ℂ] (S.X₃ ⟶ S.X₁) × (S.X₃ ⟶ S.X₃) :=
    { toFun := fun h => (h ≫ e.hom ≫ biprod.fst, h ≫ e.hom ≫ biprod.snd)
      invFun := fun p => biprod.lift p.1 p.2 ≫ e.inv
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp
      left_inv := by
        intro h
        simp only
        rw [← cancel_mono e.hom]
        ext <;> simp
      right_inv := by
        intro p
        ext <;> simp }
  have h1 := LinearMap.finrank_range_add_finrank_ker gs
  have h2 := LinearMap.finrank_range_of_inj hfs
  have h3 := E.finrank_eq
  rw [Module.finrank_prod] at h3
  rw [hker, h2] at h1
  have h4 : Module.finrank ℂ (LinearMap.range gs) = Module.finrank ℂ (S.X₃ ⟶ S.X₃) := by omega
  have htop := Submodule.eq_top_of_finrank_eq h4
  obtain ⟨s, hs⟩ : (𝟙 S.X₃) ∈ LinearMap.range gs := by rw [htop]; trivial
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
