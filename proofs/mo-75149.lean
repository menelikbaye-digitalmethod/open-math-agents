import OMAStatements.S_mo_75149
open TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_75149.main := by
  intro G V _ _ _ _ ρ c hc hlocal
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨w, hw⟩ := hlocal 2
  let i : ℚ →ₗ[ℚ] Padic 2 := Algebra.linearMap ℚ (Padic 2)
  have hi : Function.Injective i := by
    intro x y h
    exact Rat.cast_injective h
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  let R : TensorProduct ℚ V (Padic 2) →ₗ[ℚ] V :=
    TensorProduct.lift (LinearMap.mk₂ ℚ (fun v a => (r a) • v)
      (fun x y a => by simp [add_smul])
      (fun q v a => by simp [smul_smul, mul_comm])
      (fun v x y => by rw [map_add, add_smul])
      (fun q v a => by simp [mul_smul, mul_comm]))
  refine ⟨R w, ?_⟩
  intro g
  have h := congrArg R (hw g)
  simp only [map_sub] at h
  rw [TensorProduct.lift.tmul] at h
  have hri : r (1 : Padic 2) = 1 := by
    have := LinearMap.congr_fun hr (1 : ℚ)
    simpa [i] using this
  change r 1 • c g = _ at h
  rw [hri, one_smul] at h
  rw [h]
  have hcomm : ∀ z : TensorProduct ℚ V (Padic 2),
      R (TensorProduct.map (ρ g) (LinearMap.id : Padic 2 →ₗ[ℚ] Padic 2) z) = ρ g (R z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [R]
    | tmul v a => simp [R, TensorProduct.map_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hcomm]
