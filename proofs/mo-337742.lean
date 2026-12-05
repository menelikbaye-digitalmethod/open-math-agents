import OMAStatements.S_mo_337742

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_337742.main := by
  intro F K L V _ _ _ _ _ _ _ _ _ _ h
  let _ := h
  constructor
  intro N
  obtain ⟨C, hc⟩ := exists_isCompl (N.baseChange K)
  let P : Submodule K (K ⊗[F] V) := (N.baseChange K).toSubmodule
  let Q : Submodule K (K ⊗[F] V) := C.toSubmodule
  have hpq : IsCompl P Q := LieSubmodule.isCompl_toSubmodule.mpr hc
  let p := P.projection Q hpq
  have p_lie (x : K ⊗[F] L) (y : K ⊗[F] V) : p ⁅x,y⁆ = ⁅x,p y⁆ := by
    have hy : ⁅x,p y⁆ ∈ P :=
      (N.baseChange K).lie_mem (Submodule.projection_apply_mem hpq y)
    have hz : ⁅x,y⁆ - ⁅x,p y⁆ ∈ Q := by
      have he : ⁅x, y - p y⁆ = ⁅x,y⁆ - ⁅x,p y⁆ := lie_sub x y (p y)
      exact he ▸ C.lie_mem (x := x) (Submodule.sub_projection_mem hpq y)
    have he := (Submodule.projection_apply_eq_zero_iff hpq).2 hz
    change p (⁅x,y⁆ - ⁅x,p y⁆) = 0 at he
    rw [map_sub, Submodule.projection_apply_of_mem_left hpq hy, sub_eq_zero] at he
    exact he
  let j : F →ₗ[F] K := Algebra.linearMap F K
  obtain ⟨ε, hε⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective F K))
  have hε₁ : ε 1 = 1 := by
    simpa [j] using LinearMap.congr_fun hε (1 : F)
  let lower : K ⊗[F] V →ₗ[F] V :=
    (TensorProduct.lid F V).toLinearMap.comp (TensorProduct.map ε LinearMap.id)
  have lower_tmul (a : K) (v : V) : lower (a ⊗ₜ[F] v) = ε a • v := by
    simp [lower]
  have lower_mem (y : K ⊗[F] V) (hy : y ∈ P) : lower y ∈ N := by
    change y ∈ LinearMap.range (N.toSubmodule.subtype.baseChange K) at hy
    obtain ⟨w, rfl⟩ := hy
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, lower_tmul]
      exact Submodule.smul_mem N.toSubmodule _ v.property
    | add _ _ ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  have lower_lie (x : L) (y : K ⊗[F] V) :
      lower ⁅(1 : K) ⊗ₜ[F] x,y⁆ = ⁅x,lower y⁆ := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a v => rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lower_tmul,
        lower_tmul, lie_smul]
    | add _ _ ha hb => simp only [lie_add, map_add, ha, hb]
  let proj := lower.comp ((p.restrictScalars F).comp (TensorProduct.mk F K V 1))
  have proj_mem (v : V) : proj v ∈ N :=
    lower_mem _ (Submodule.projection_apply_mem hpq _)
  have proj_fix (v : V) (hv : v ∈ N) : proj v = v := by
    change lower (p (1 ⊗ₜ[F] v)) = v
    rw [Submodule.projection_apply_of_mem_left hpq
      (LieSubmodule.tmul_mem_baseChange_of_mem (1 : K) hv), lower_tmul, hε₁, one_smul]
  have proj_lie (x : L) (v : V) : proj ⁅x,v⁆ = ⁅x,proj v⁆ := by
    change lower (p (1 ⊗ₜ[F] ⁅x,v⁆)) = ⁅x,lower (p (1 ⊗ₜ[F] v))⁆
    rw [← lower_lie, ← p_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
  let M : LieSubmodule F L V :=
    { proj.ker with
      lie_mem := by
        intro x v hv
        change proj v = 0 at hv
        change proj ⁅x,v⁆ = 0
        rw [proj_lie, hv, lie_zero] }
  refine ⟨M, LieSubmodule.isCompl_toSubmodule.mp ?_⟩
  have hp := LinearMap.isCompl_of_proj (f := LinearMap.codRestrict N.toSubmodule proj proj_mem)
    (fun v => Subtype.ext (proj_fix v v.property))
  rwa [LinearMap.ker_codRestrict] at hp
