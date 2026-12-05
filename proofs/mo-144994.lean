import OMAStatements.S_mo_144994

private lemma half_add_le_of_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v₁ v₂ : X} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖v₁ + v₂‖ ≤ ‖v₁ + t • v₂‖ := by
  have h1 : ‖v₁ + v₂‖ ≤ ‖v₁ + t • v₂‖ + |1 - t| := by
    calc ‖v₁ + v₂‖
        = ‖(v₁ + t • v₂) + (1 - t) • v₂‖ := by congr 1; module
      _ ≤ ‖v₁ + t • v₂‖ + ‖(1 - t) • v₂‖ := norm_add_le _ _
      _ = ‖v₁ + t • v₂‖ + |1 - t| := by rw [norm_smul, Real.norm_eq_abs, hv₂, mul_one]
  have h2 : |1 - t| ≤ ‖v₁ + t • v₂‖ := by
    calc |1 - t|
        = |‖v₁‖ - ‖-(t • v₂)‖| := by
          rw [hv1_eq hv₁, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv₂, mul_one]
      _ ≤ ‖v₁ - -(t • v₂)‖ := abs_norm_sub_norm_le v₁ (-(t • v₂))
      _ = ‖v₁ + t • v₂‖ := by rw [sub_neg_eq_add]
  linarith
where
  hv1_eq {v₁ : X} (h : ‖v₁‖ = 1) : (1 : ℝ) = ‖v₁‖ := h.symm

private lemma lowerBound_le_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v₁ v₂ : X} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) (t : ℝ) :
    OMA.S_mo_144994.lowerBound v₁ v₂ ≤ ‖v₁ + t • v₂‖ := by
  unfold OMA.S_mo_144994.lowerBound
  rcases le_total 0 t with ht | ht
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
      (half_add_le_of_nonneg hv₁ hv₂ ht)
  · have hneg : ‖-v₂‖ = 1 := by simpa using hv₂
    have h := half_add_le_of_nonneg hv₁ hneg (neg_nonneg.mpr ht)
    have hsub : v₁ + (-v₂) = v₁ - v₂ := sub_eq_add_neg v₁ v₂ |>.symm
    have hsmul : v₁ + (-t) • (-v₂) = v₁ + t • v₂ := by module
    rw [hsub, hsmul] at h
    exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) h

theorem OMA.solution : type_of% @OMA.S_mo_144994.main := by
  have huniv : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (v₁ v₂ : X),
      ‖v₁‖ = 1 → ‖v₂‖ = 1 →
        0 ≤ OMA.S_mo_144994.lowerBound v₁ v₂ ∧
        OMA.S_mo_144994.lowerBound v₁ v₂ ≤ ⨅ t : ℝ, ‖v₁ + t • v₂‖ ∧
        (OMA.S_mo_144994.lowerBound v₁ v₂ = 0 ↔ v₁ = v₂ ∨ v₁ = -v₂) ∧
        (OMA.S_mo_144994.lowerBound v₁ v₂ = 0 ↔ ∃ c : ℝ, v₁ = c • v₂) := by
    intro X _ _ v₁ v₂ hv₁ hv₂
    have hnonneg : 0 ≤ OMA.S_mo_144994.lowerBound v₁ v₂ :=
      mul_nonneg (by norm_num) (le_min (norm_nonneg _) (norm_nonneg _))
    have hinf : OMA.S_mo_144994.lowerBound v₁ v₂ ≤ ⨅ t : ℝ, ‖v₁ + t • v₂‖ :=
      le_ciInf (lowerBound_le_norm hv₁ hv₂)
    have hpar : OMA.S_mo_144994.lowerBound v₁ v₂ = 0 ↔ v₁ = v₂ ∨ v₁ = -v₂ := by
      unfold OMA.S_mo_144994.lowerBound
      rw [mul_eq_zero, or_iff_right (by norm_num), min_eq_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · left; exact sub_eq_zero.mp (norm_eq_zero.mp h)
        · right; exact add_eq_zero_iff_eq_neg.mp (norm_eq_zero.mp h)
      · rintro (rfl | rfl)
        · left; exact ⟨by simp, by simp⟩
        · right; exact ⟨by simp, by simp⟩
    have hcol : OMA.S_mo_144994.lowerBound v₁ v₂ = 0 ↔ ∃ c : ℝ, v₁ = c • v₂ := by
      rw [hpar]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      · rintro ⟨c, rfl⟩
        have hc : |c| = 1 := by
          have := hv₁
          rwa [norm_smul, Real.norm_eq_abs, hv₂, mul_one] at this
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc with rfl | rfl
        · left; simp
        · right; simp
    exact ⟨hnonneg, hinf, hpar, hcol⟩
  refine ⟨huniv, ?_⟩
  let v₁ : Fin 2 → ℝ := ![1, 1]
  let v₂ : Fin 2 → ℝ := ![1, -1]
  have hv₁ : ‖v₁‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_) ?_
    · exact Fin.forall_fin_two.2 ⟨by norm_num [v₁], by norm_num [v₁]⟩
    · simpa [v₁] using norm_le_pi_norm v₁ 0
  have hv₂ : ‖v₂‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 ?_) ?_
    · exact Fin.forall_fin_two.2 ⟨by norm_num [v₂], by norm_num [v₂]⟩
    · simpa [v₂] using norm_le_pi_norm v₂ 0
  have hsub : ‖v₁ - v₂‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_) ?_
    · exact Fin.forall_fin_two.2 ⟨by norm_num [v₁, v₂], by norm_num [v₁, v₂]⟩
    · refine le_trans ?_ (norm_le_pi_norm (v₁ - v₂) 1)
      norm_num [v₁, v₂]
  have hadd : ‖v₁ + v₂‖ = 2 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 ?_) ?_
    · exact Fin.forall_fin_two.2 ⟨by norm_num [v₁, v₂], by norm_num [v₁, v₂]⟩
    · refine le_trans ?_ (norm_le_pi_norm (v₁ + v₂) 0)
      norm_num [v₁, v₂]
  have hlb : OMA.S_mo_144994.lowerBound v₁ v₂ = 1 := by
    unfold OMA.S_mo_144994.lowerBound
    rw [hsub, hadd]
    norm_num
  have hsharp : (⨅ t : ℝ, ‖v₁ + t • v₂‖) = 1 := by
    refine le_antisymm ?_ ?_
    · calc ⨅ t : ℝ, ‖v₁ + t • v₂‖
          ≤ ‖v₁ + (0 : ℝ) • v₂‖ := ciInf_le ⟨0, fun _ ⟨t, ht⟩ => ht ▸ norm_nonneg _⟩ 0
        _ = 1 := by simpa using hv₁
    · exact hlb ▸ (huniv (Fin 2 → ℝ) v₁ v₂ hv₁ hv₂).2.1
  exact ⟨v₁, v₂, hv₁, hv₂, hlb, hsharp⟩
