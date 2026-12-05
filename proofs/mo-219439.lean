import OMAStatements.S_mo_219439

open nonZeroDivisors
open scoped TensorProduct

-- The fraction-field localization argument is due to Jason Starr.
theorem OMA.solution : type_of% @OMA.S_mo_219439.main := by
  intro D _ _ M _ _ _
  let K := FractionRing D
  let V := K ⊗[D] M
  let A := SymmetricAlgebra D M
  let B := SymmetricAlgebra K V
  let C := K ⊗[D] A
  let j : A →ₐ[D] C := Algebra.TensorProduct.includeRight
  let i : M →ₗ[D] B :=
    ((SymmetricAlgebra.ι K V).restrictScalars D).comp (TensorProduct.mk D K M 1)
  let l : M →ₗ[D] C := j.toLinearMap.comp (SymmetricAlgebra.ι D M)
  let f : A →ₐ[D] B := SymmetricAlgebra.lift i
  let g : B →ₐ[K] C := SymmetricAlgebra.lift (l.liftBaseChange K)
  have comp_eq : (g.restrictScalars D).comp f = j := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro m
    change g (SymmetricAlgebra.lift i (SymmetricAlgebra.ι D M m)) = l m
    rw [SymmetricAlgebra.lift_ι_apply]
    change SymmetricAlgebra.lift (l.liftBaseChange K)
      (SymmetricAlgebra.ι K V (1 ⊗ₜ[D] m)) = l m
    rw [SymmetricAlgebra.lift_ι_apply, LinearMap.liftBaseChange_one_tmul]
  have ker_eq : RingHom.ker f = OMA.S_mo_219439.torsionIdeal D M := by
    ext x
    change f x = 0 ↔ ∃ d : D⁰, d • x = 0
    constructor
    · intro hx
      have hj : j x = 0 := by
        rw [← comp_eq]
        change g (f x) = 0
        rw [hx, map_zero]
      exact (IsLocalizedModule.eq_zero_iff D⁰ (TensorProduct.mk D K A 1)).mp hj
    · rintro ⟨d, hd⟩
      change (d : D) • x = 0 at hd
      have hfx : (d : D) • f x = 0 := by
        rw [← map_smul f, hd, map_zero]
      rw [← IsScalarTower.algebraMap_smul K] at hfx
      have hdK : algebraMap D K (d : D) ≠ 0 :=
        fun h ↦ (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
          (IsFractionRing.to_map_eq_zero_iff.mp h)
      have h := congrArg (fun y : B ↦ (algebraMap D K (d : D))⁻¹ • y) hfx
      simpa only [smul_smul, inv_mul_cancel₀ hdK, one_smul, smul_zero] using h
  rw [← ker_eq]
  exact RingHom.ker_isPrime f
