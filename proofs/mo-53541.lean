import OMAStatements.S_mo_53541

open OMA.S_mo_53541
theorem OMA.solution : type_of% @OMA.S_mo_53541.main := by
  classical
  refine ⟨fun g => ?_, fun p x y => ?_⟩
  · have hn : (sampleSize g : ℝ) ≠ 0 := by fin_cases g <;> norm_num [sampleSize]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, weight]
    field_simp
  let w (i : Obs) := √(weight i.1)
  have hw (i : Obs) : w i ^ 2 = weight i.1 :=
    Real.sq_sqrt (by obtain ⟨g, _⟩ := i; fin_cases g <;> norm_num [weight, share, sampleSize])
  let v : EuclideanSpace ℝ Obs := WithLp.toLp 2 fun i => w i * y i
  let A : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ Obs :=
    { toFun b := WithLp.toLp 2 fun i => w i * x i b
      map_add' b c := by ext; simp [mul_add]
      map_smul' r b := by ext; simp [mul_left_comm] }
  have H b : ‖v - A b‖ ^ 2 = loss x y b := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => show (w i * y i - w i * x i b) ^ 2 = weight i.1 * (y i - x i b) ^ 2 by
      rw [← mul_sub, mul_pow, hw]
  obtain ⟨b, hb⟩ := (LinearMap.range A).starProjection_apply_mem v
  refine ⟨b, fun c => ?_⟩
  rw [← H, ← H]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [hb, Submodule.starProjection_minimal]
  exact ciInf_le (f := fun u : LinearMap.range A => ‖v - u.1‖)
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ ⟨A c, c, rfl⟩
