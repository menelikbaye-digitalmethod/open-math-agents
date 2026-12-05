import OMAStatements.S_mo_356194
import Mathlib

/-! A module structure gives `r ↦ r • 1`; each `r • ·` is additive on `ℤ`, so
`r • z = z * (r • 1)`, which makes `r ↦ r • 1` multiplicative. A ring homomorphism `f` gives
the module structure `Module.compHom ℤ f`. -/

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨m⟩
    let _ := m
    have key : ∀ (r : R) (z : ℤ), r • z = z * (r • (1 : ℤ)) := by
      intro r z
      have h := map_zsmul (DistribSMul.toAddMonoidHom ℤ r) z (1 : ℤ)
      simp only [DistribSMul.toAddMonoidHom_apply, zsmul_eq_mul, mul_one] at h
      exact h
    exact ⟨{ toFun := fun r => r • (1 : ℤ)
             map_one' := one_smul R (1 : ℤ)
             map_mul' := fun r s => by
               show (r * s) • (1 : ℤ) = r • (1 : ℤ) * s • (1 : ℤ)
               rw [mul_smul, key r (s • (1 : ℤ)), mul_comm]
             map_zero' := zero_smul R (1 : ℤ)
             map_add' := fun r s => add_smul r s (1 : ℤ) }⟩
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
