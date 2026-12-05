import OMAStatements.S_arxiv_2307_15248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_15248.main := by
  intro p _ G _ _ _ V _ _ _ ρ hP hirr hfaith
  refine ⟨hP.center_nontrivial, ?_⟩
  have : ρ.IsIrreducible := hirr
  let e : ℂ ≃ₐ[ℂ] Representation.IntertwiningMap ρ ρ :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (Representation.IntertwiningMap ρ ρ))
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  let φ : Subgroup.center G →* Representation.IntertwiningMap ρ ρ :=
    { toFun := fun z =>
        { toLinearMap := ρ z.1
          isIntertwining' := fun g => by
            ext v
            change (ρ z.1 * ρ g) v = (ρ g * ρ z.1) v
            rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 g] }
      map_one' := by ext v; simp
      map_mul' := fun z₁ z₂ => by ext v; simp }
  let ψ : Subgroup.center G →* ℂ := e.symm.toMonoidHom.comp φ
  have hψ_inj : Function.Injective ψ := by
    intro z₁ z₂ h
    have hφ : φ z₁ = φ z₂ := e.symm.injective h
    have hlin : (φ z₁).toLinearMap = (φ z₂).toLinearMap := congrArg (·.toLinearMap) hφ
    exact Subtype.ext (hfaith hlin)
  exact isCyclic_of_injective_ringHom ψ hψ_inj
