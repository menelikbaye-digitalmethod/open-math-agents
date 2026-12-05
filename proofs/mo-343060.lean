import OMAStatements.S_mo_343060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343060.main := by
  constructor
  · intro R _ M _ _
    let ε := SymmetricAlgebra.lift (0 : M →ₗ[R] R)
    have hε (m : M) : ε (SymmetricAlgebra.ι R M m) = 0 :=
      SymmetricAlgebra.lift_ι_apply _ _
    refine ⟨ε, ⟨hε, ε.comp_algebraMap, ?_⟩, ?_⟩
    · intro A _ _
      apply SymmetricAlgebra.algHom_ext
      ext m
      change (Algebra.ofId R A) (ε (SymmetricAlgebra.ι R M m)) = _
      simp [hε, SymmetricAlgebra.lift_ι_apply]
    · intro φ hφ
      apply SymmetricAlgebra.algHom_ext
      ext m
      exact (hφ.1 m).trans (hε m).symm
  intro h
  obtain ⟨e⟩ := h ℤ (ZMod 2) (ZMod 2)
  have hzdual : ∀ f : Module.Dual ℤ (ZMod 2), f = 0 := by
    intro f
    apply LinearMap.ext
    intro x
    have htwo : (2 : ZMod 2) = 0 := by decide
    have hx : (2 : ℤ) • x = 0 := by simp [htwo]
    have hz : (2 : ℤ) * f x = 0 := by
      have ht := f.map_smul (2 : ℤ) x
      rw [hx, map_zero] at ht
      simpa [smul_eq_mul] using ht.symm
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  have hztensor : ∀ t : TensorProduct ℤ (ZMod 2) (Module.Dual ℤ (ZMod 2)), t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a f => rw [hzdual f, TensorProduct.tmul_zero]
    | add a b ha hb => simp [ha, hb]
  have ha : SymmetricAlgebra.lift (0 : ZMod 2 →ₗ[ℤ] ZMod 2) ≠
      SymmetricAlgebra.lift (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) := by
    intro heq
    have hv := congrArg (fun q : SymmetricAlgebra ℤ (ZMod 2) →ₐ[ℤ] ZMod 2 =>
      q ((SymmetricAlgebra.ι ℤ (ZMod 2)) 1)) heq
    have hv' : (0 : ZMod 2) = 1 := by
      simpa only [SymmetricAlgebra.lift_ι_apply, LinearMap.zero_apply,
        LinearMap.id_apply] using hv
    exact zero_ne_one hv'
  apply ha
  apply e.injective
  exact (hztensor _).trans (hztensor _).symm
