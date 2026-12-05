import OMAStatements.S_mo_427161

open MeasureTheory OMA.S_mo_427161 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427161.main) := fun h => by
  let q (j : ℕ) : ℝ := if j = 2 then 1 else 0
  have ⟨ρ, ⟨hρ, hnn, hint, h1⟩, hk⟩ := h 1 one_pos q (fun j => by dsimp [q]; split_ifs <;> norm_num) (hasSum_ite_eq 2 1)
  have hc (n : ℕ) : convPow q n 1 = 0 := by cases n <;> simp [convPow, q, Finset.Nat.antidiagonal_succ]
  have hI : ∫ x in Set.Ici (0 : ℝ), Real.exp (-x) * x * ρ x = 0 := by simpa [mixedPMF, compoundPMF, hc] using hk 1
  rw [integral_Ici_eq_integral_Ioi] at hI h1
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have h0 : ρ =ᵐ[μ] 0 := by
    have hgi : Integrable (fun x => Real.exp (-x) * x * ρ x) μ := (hint.mono_set Set.Ioi_subset_Ici_self).mono'
      (((Real.measurable_exp.comp measurable_neg).mul measurable_id).mul hρ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x (hx : 0 < x) => by
        have := (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.2 (by norm_num))
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le) (hnn x hx.le))]; nlinarith [hnn x hx.le]))
    have hgn : 0 ≤ᵐ[μ] fun x => Real.exp (-x) * x * ρ x :=
      (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x (hx : 0 < x) => mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le) (hnn x hx.le))
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hgn hgi).1 hI, ae_restrict_mem measurableSet_Ioi] with x hx (hx0 : 0 < x)
    exact (mul_eq_zero.1 hx).resolve_left (mul_pos (Real.exp_pos _) hx0).ne'
  rw [integral_congr_ae h0] at h1; simp at h1
