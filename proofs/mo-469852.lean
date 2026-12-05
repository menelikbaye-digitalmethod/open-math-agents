import OMAStatements.S_mo_469852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469852.main := by
  letI : LieRing (Module.End ℂ ℂ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ (Module.End ℂ ℂ) := LieAlgebra.ofAssociativeAlgebra
  intro L _ _ H c hc p hp hn
  constructor
  · rintro α ⟨v, hv, he⟩
    have h := he c
    rw [hc] at h
    exact (smul_eq_zero.mp h.symm).resolve_right hv
  · intro a
    let f : L →ₗ[ℂ] ℂ := a • p
    have hzero (x y : L) : f ⁅x,y⁆ = 0 := by simp [f, hp]
    let T := (LinearMap.lsmul ℂ ℂ).comp f
    let ρ : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ :=
      LieHom.mk T (by
        intro x y
        apply LinearMap.ext
        intro v
        change f ⁅x,y⁆ * v = f x * (f y * v) - f y * (f x * v)
        rw [hzero]
        ring)
    refine ⟨ρ, f.comp H.incl.toLinearMap, ?_, ?_, ?_, ?_⟩
    · change f c = a
      simp [f, hn]
    · rintro h ⟨x,y,he⟩
      change f (h : L) = 0
      rw [he, hzero]
    · intro h v
      rfl
    · intro W _
      exact eq_bot_or_eq_top W
