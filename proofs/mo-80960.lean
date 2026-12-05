import OMAStatements.S_mo_80960
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_80960.main := by
  constructor
  · intro n k hk
    infer_instance
  · intro A _ _ _
    let L : Aˣ →* (Module.End ℂ A)ˣ :=
      Units.map (Algebra.lmul ℂ A).toRingHom.toMonoidHom
    refine ⟨L, ?_, ?_, ?_⟩
    · intro u v huv
      apply Units.ext
      apply Algebra.lmul_injective (R := ℂ)
      exact congrArg Units.val huv
    · intro u a
      rfl
    · intro G _ _ ρ
      refine ⟨L.comp ρ, ?_, ?_⟩
      · intro g
        rfl
      · intro g h
        simp only [map_mul, map_inv, Units.val_mul]
        rw [LinearMap.trace_mul_comm]
        simp [← mul_assoc]
