import OMAStatements.S_mo_89176

open OMA.S_mo_89176

private lemma abs_sum_le_two_norm (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0) :
    |u 0| + |u 1| + |u 2| ≤ 2 * ‖u‖ := by
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  rcases le_total 0 (u 0) with ha | ha <;>
    rcases le_total 0 (u 1) with hb | hb <;>
    rcases le_total 0 (u 2) with hc | hc
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
    linarith [norm_nonneg u]
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonpos hc]; linarith [abs_of_nonpos hc]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg hc]; linarith [abs_of_nonpos hb]
  · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonpos hc]; linarith [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonneg hc]; linarith [abs_of_nonpos ha]
  · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos hc]; linarith [abs_of_nonneg hb]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonneg hc]; linarith [abs_of_nonneg hc]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos hc]
    linarith [norm_nonneg u]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89176.main) := by
  intro hmain
  let U : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 0 + x 1 + x 2 = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linarith
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
        calc c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2) := by ring
          _ = 0 := by rw [hx, mul_zero] }
  let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun x y => ‖x‖ * ‖y‖
  have hS : IsSymmetricBisublinear S :=
    { symm := fun x y => mul_comm ‖x‖ ‖y‖
      nonneg := fun x y => mul_nonneg (norm_nonneg x) (norm_nonneg y)
      even_left := fun x y => by simp [S]
      pos_hom_left := fun c hc x y => by
        simp only [S, norm_smul, Real.norm_of_nonneg hc]
        ring
      subadd_left := fun x₁ x₂ y => by
        simp only [S]
        calc ‖x₁ + x₂‖ * ‖y‖ ≤ (‖x₁‖ + ‖x₂‖) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (norm_add_le x₁ x₂) (norm_nonneg y)
          _ = ‖x₁‖ * ‖y‖ + ‖x₂‖ * ‖y‖ := add_mul _ _ _ }
  have hS_cont : Continuous (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => S p.1 p.2) := by
    dsimp only [S]
    fun_prop
  let T : U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v : U => (1 / 2 : ℝ) * (u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2))
      (fun u₁ u₂ v => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
      (fun c u v => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring)
      (fun u v₁ v₂ => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
      (fun c u v => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]; ring)
  have hT_symm : ∀ u v : U, T u v = T v u := fun u v => by
    simp only [T, LinearMap.mk₂_apply]
    ring
  have hT_cont : Continuous (fun p : U × U => T p.1 p.2) := by
    have hc : ∀ i : Fin 3, Continuous (fun x : U => x.1 i) :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    have h1 : ∀ i : Fin 3, Continuous (fun p : U × U => p.1.1 i) :=
      fun i => (hc i).comp continuous_fst
    have h2 : ∀ i : Fin 3, Continuous (fun p : U × U => p.2.1 i) :=
      fun i => (hc i).comp continuous_snd
    exact continuous_const.mul
      (((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1)) |>.add ((h1 2).mul (h2 2)))
  have hT_dom : ∀ u v : U, T u v ≤ S u.1 v.1 := by
    intro u v
    have hu : u.1 0 + u.1 1 + u.1 2 = 0 := u.2
    have hsum : |u.1 0| + |u.1 1| + |u.1 2| ≤ 2 * ‖u.1‖ := abs_sum_le_two_norm u.1 hu
    have hv0 : |v.1 0| ≤ ‖v.1‖ := norm_le_pi_norm v.1 0
    have hv1 : |v.1 1| ≤ ‖v.1‖ := norm_le_pi_norm v.1 1
    have hv2 : |v.1 2| ≤ ‖v.1‖ := norm_le_pi_norm v.1 2
    have habs : |T u v| ≤ ‖u.1‖ * ‖v.1‖ := by
      simp only [T, LinearMap.mk₂_apply, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2|
        ≤ (1 / 2 : ℝ) * (|u.1 0 * v.1 0| + |u.1 1 * v.1 1| + |u.1 2 * v.1 2|) := by
            gcongr
            exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = (1 / 2 : ℝ) * (|u.1 0| * |v.1 0| + |u.1 1| * |v.1 1| + |u.1 2| * |v.1 2|) := by
            simp only [abs_mul]
        _ ≤ (1 / 2 : ℝ) * (|u.1 0| * ‖v.1‖ + |u.1 1| * ‖v.1‖ + |u.1 2| * ‖v.1‖) := by
            gcongr
        _ = (1 / 2 : ℝ) * ((|u.1 0| + |u.1 1| + |u.1 2|) * ‖v.1‖) := by ring
        _ ≤ (1 / 2 : ℝ) * ((2 * ‖u.1‖) * ‖v.1‖) := by
            gcongr
        _ = ‖u.1‖ * ‖v.1‖ := by ring
    exact (le_abs_self _).trans habs
  obtain ⟨T_ext, h_ext, h_dom⟩ := hmain (Fin 3 → ℝ) U S hS hS_cont T hT_symm hT_cont hT_dom
  have h_abs_ext : ∀ x y : Fin 3 → ℝ, |T_ext x y| ≤ ‖x‖ * ‖y‖ := by
    intro x y
    refine abs_le.mpr ⟨?_, h_dom x y⟩
    have hneg := h_dom (-x) y
    simp only [map_neg, LinearMap.neg_apply, S, norm_neg] at hneg
    linarith
  let e₁ : Fin 3 → ℝ := ![1, 1, 1]
  let e₂ : Fin 3 → ℝ := ![1, 1, -1]
  let e₃ : Fin 3 → ℝ := ![1, -1, 1]
  let e₄ : Fin 3 → ℝ := ![-1, 1, 1]
  have he_norm : ∀ e ∈ ({e₁, e₂, e₃, e₄} : Finset (Fin 3 → ℝ)), ‖e‖ ≤ 1 := by
    intro e he
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    rcases Finset.mem_insert.mp he with rfl | he
    · intro i; fin_cases i <;> norm_num [e₁]
    rcases Finset.mem_insert.mp he with rfl | he
    · intro i; fin_cases i <;> norm_num [e₂]
    rcases Finset.mem_insert.mp he with rfl | he
    · intro i; fin_cases i <;> norm_num [e₃]
    · rw [Finset.mem_singleton] at he; subst he
      intro i; fin_cases i <;> norm_num [e₄]
  have hb₁ : |T_ext e₁ e₁| ≤ 1 :=
    (h_abs_ext e₁ e₁).trans (mul_le_one₀ (he_norm e₁ (by simp)) (norm_nonneg _) (he_norm e₁ (by simp)))
  have hb₂ : |T_ext e₂ e₂| ≤ 1 :=
    (h_abs_ext e₂ e₂).trans (mul_le_one₀ (he_norm e₂ (by simp)) (norm_nonneg _) (he_norm e₂ (by simp)))
  have hb₃ : |T_ext e₃ e₃| ≤ 1 :=
    (h_abs_ext e₃ e₃).trans (mul_le_one₀ (he_norm e₃ (by simp)) (norm_nonneg _) (he_norm e₃ (by simp)))
  have hb₄ : |T_ext e₄ e₄| ≤ 1 :=
    (h_abs_ext e₄ e₄).trans (mul_le_one₀ (he_norm e₄ (by simp)) (norm_nonneg _) (he_norm e₄ (by simp)))
  have hv0 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 0 = a := fun _ _ _ => rfl
  have hv1 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 1 = b := fun _ _ _ => rfl
  have hv2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
  let u₁ : U := ⟨![1, -1, 0], by simp [U, hv0, hv1, hv2]⟩
  let u₂ : U := ⟨![1, 0, -1], by simp [U, hv0, hv1, hv2]⟩
  let u₃ : U := ⟨![0, 1, -1], by simp [U, hv0, hv1, hv2]⟩
  have hu₁ : T_ext u₁.1 u₁.1 = 1 := by
    rw [h_ext u₁ u₁]
    simp only [T, LinearMap.mk₂_apply, u₁, hv0, hv1, hv2]
    norm_num
  have hu₂ : T_ext u₂.1 u₂.1 = 1 := by
    rw [h_ext u₂ u₂]
    simp only [T, LinearMap.mk₂_apply, u₂, hv0, hv1, hv2]
    norm_num
  have hu₃ : T_ext u₃.1 u₃.1 = 1 := by
    rw [h_ext u₃ u₃]
    simp only [T, LinearMap.mk₂_apply, u₃, hv0, hv1, hv2]
    norm_num
  have he₁_eq : e₁ = e₂ + e₃ + e₄ := by ext i; fin_cases i <;> norm_num [e₁, e₂, e₃, e₄]
  have hu₁_eq : (2 : ℝ) • u₁.1 = e₃ - e₄ := by ext i; fin_cases i <;> norm_num [u₁, e₃, e₄]
  have hu₂_eq : (2 : ℝ) • u₂.1 = e₂ - e₄ := by ext i; fin_cases i <;> norm_num [u₂, e₂, e₄]
  have hu₃_eq : (2 : ℝ) • u₃.1 = e₂ - e₃ := by ext i; fin_cases i <;> norm_num [u₃, e₂, e₃]
  have h4u₁ : 4 * T_ext u₁.1 u₁.1 = T_ext (e₃ - e₄) (e₃ - e₄) := by
    rw [← hu₁_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h4u₂ : 4 * T_ext u₂.1 u₂.1 = T_ext (e₂ - e₄) (e₂ - e₄) := by
    rw [← hu₂_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h4u₃ : 4 * T_ext u₃.1 u₃.1 = T_ext (e₂ - e₃) (e₂ - e₃) := by
    rw [← hu₃_eq]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have h_id : 4 * (T_ext u₁.1 u₁.1 + T_ext u₂.1 u₂.1 + T_ext u₃.1 u₃.1) + T_ext e₁ e₁ =
      3 * (T_ext e₂ e₂ + T_ext e₃ e₃ + T_ext e₄ e₄) := by
    rw [mul_add, mul_add, h4u₁, h4u₂, h4u₃, he₁_eq]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  rw [hu₁, hu₂, hu₃] at h_id
  have hle1 : -1 ≤ T_ext e₁ e₁ := (abs_le.mp hb₁).1
  have hle2 : T_ext e₂ e₂ ≤ 1 := (abs_le.mp hb₂).2
  have hle3 : T_ext e₃ e₃ ≤ 1 := (abs_le.mp hb₃).2
  have hle4 : T_ext e₄ e₄ ≤ 1 := (abs_le.mp hb₄).2
  linarith
