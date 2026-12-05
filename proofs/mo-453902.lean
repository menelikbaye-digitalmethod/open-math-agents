import OMAStatements.S_mo_453902

open OMA.S_mo_453902

theorem OMA.solution : type_of% @OMA.S_mo_453902.main := by
  intro H _ _ _
  have h (P : Set ℂ) (hu : ∀ z ∈ P, ‖z‖ = 1) (hm : ∀ z ∈ P, ∀ w ∈ P, z * w ∈ P) :
      locallyUniformMul H P := by
    refine ⟨1, one_pos, fun ε hε => ⟨ε / 2, half_pos hε, ?_⟩⟩
    rintro a a' b b' - - - - ⟨z, hz, ha⟩ ⟨w, hw, hb⟩
    refine ⟨z * w, hm z hz w hw, ?_⟩
    let o (u : H ≃ₗᵢ[ℂ] H) := u.toLinearIsometry.toContinuousLinearMap
    have h1 : o a * o b - (z * w) • (o a' * o b') =
        (o a - z • o a') * o b + z • (o a' * (o b - w • o b')) := by
      simp [sub_mul, mul_sub, smul_sub, smul_smul]
    have h2 : ‖(o a - z • o a') * o b + z • (o a' * (o b - w • o b'))‖ ≤
        ‖o a - z • o a'‖ * ‖o b‖ + ‖o a'‖ * ‖o b - w • o b'‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
        (by rw [norm_smul, hu z hz, one_mul]; exact norm_mul_le _ _))
    have ha' := a'.toLinearIsometry.norm_toContinuousLinearMap_le
    have hb' := b.toLinearIsometry.norm_toContinuousLinearMap_le
    change ‖o a * o b - (z * w) • (o a' * o b')‖ < ε
    rw [h1]
    nlinarith [norm_nonneg (o a - z • o a'), norm_nonneg (o b - w • o b')]
  exact ⟨h _ (by simp) (by simp), h _ (fun _ => id) fun z (hz : ‖z‖ = 1) w (hw : ‖w‖ = 1) => by simp [hz, hw]⟩
