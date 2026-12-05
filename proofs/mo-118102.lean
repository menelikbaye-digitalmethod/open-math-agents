import OMAStatements.S_mo_118102

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @OMA.S_mo_118102.main := by
  intro G _ C hC hidx g h
  have : C.FiniteIndex := ⟨hidx⟩
  have key : ∀ (x : G) (k : ℕ) (g₀ : G), g₀⁻¹ * x ^ k * g₀ ∈ C →
      g₀⁻¹ * x ^ k * g₀ = x ^ k := by
    intro x k g₀ hk
    have h1 := (Subgroup.mem_center_iff.mp (hC hk)) g₀
    have h2 : g₀ * (g₀⁻¹ * x ^ k * g₀) = x ^ k * g₀ := by group
    rw [h2] at h1
    exact (mul_right_cancel h1).symm
  refine ⟨MonoidHom.transfer_eq_pow_aux g (key g), ?_⟩
  let ϕ : C →* Subgroup.center G := Subgroup.inclusion hC
  have e := map_mul (MonoidHom.transfer ϕ) g h
  rw [MonoidHom.transfer_eq_pow ϕ g (key g), MonoidHom.transfer_eq_pow ϕ h (key h),
    MonoidHom.transfer_eq_pow ϕ (g * h) (key (g * h))] at e
  exact congrArg (fun z : Subgroup.center G => (z : G)) e
