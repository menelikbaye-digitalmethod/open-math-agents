import OMAStatements.S_mo_448285

open scoped RealInnerProductSpace

open OMA.S_mo_448285

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem projection_apply (u x : H) : projection u x = ⟪u,x⟫ • u := by
  simp [projection, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

private theorem unit_inner (u : H) (hu : ‖u‖=1) : ⟪u,u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu]
  norm_num

private theorem abs_inner_unit (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1) : |⟪u,v⟫| ≤ 1 := by
  simpa [hu,hv] using abs_real_inner_le_norm u v

private theorem signed_eigen (C : H →L[ℝ] H) (l : ℝ) (u : H)
    (hu : ‖u‖=1) (hCu : C u = l • u) :
    C (-u) = l • (-u) ∧ -u ≠ u ∧ ‖(-u)-u‖ = 2 ∧
      ((∀ w, C w = l • w → w ∈ Submodule.span ℝ ({u}:Set H)) →
        ∀ v, ‖v‖ = 1 → C v = l • v → v = u ∨ v = -u) := by
  have E : ‖(-u)-u‖ = 2 := by
    have H : -u-u = (-2:ℝ) • u := by module
    rw [H,norm_smul,hu]
    norm_num
  refine ⟨by simp [hCu], ?_, E, ?_⟩
  · intro h
    rw [h,sub_self,norm_zero] at E
    norm_num at E
  · intro h v hv hCv
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (h v hCv)
    subst v
    have H : |s|=1 := by simpa [norm_smul,Real.norm_eq_abs,hu] using hv
    rcases le_or_gt 0 s with h|h
    · left
      rw [abs_of_nonneg h] at H
      simp [H]
    · right
      rw [abs_of_neg h] at H
      rw [show s = -1 by linarith]
      simp

private theorem aligned (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    (alignment u v = 1 ∨ alignment u v = -1) ∧
    ‖u-(alignment u v) • v‖^2 = min (‖u-v‖^2) (‖u+v‖^2) ∧
    min (‖u-v‖^2) (‖u+v‖^2) = 2-2*|⟪u,v⟫| := by
  let a := ⟪u,v⟫
  have hM : ‖u-v‖^2 = 2-2*a := by rw [norm_sub_sq_real,hu,hv]; dsimp [a]; ring
  have hP : ‖u+v‖^2 = 2+2*a := by rw [norm_add_sq_real,hu,hv]; dsimp [a]; ring
  change ((if 0 ≤ a then (1:ℝ) else -1) = 1 ∨ (if 0 ≤ a then (1:ℝ) else -1) = -1) ∧
    ‖u-(if 0 ≤ a then (1:ℝ) else -1) • v‖^2 = _ ∧ _ = 2-2*|a|
  by_cases ha : 0 ≤ a
  · simp only [ha, if_true, one_smul, hM, hP, abs_of_nonneg ha]
    rw [min_eq_left (by linarith)]
    simp
  · have H : a < 0 := lt_of_not_ge ha
    simp only [ha, if_false, neg_smul, one_smul, sub_neg_eq_add, hM, hP, abs_of_neg H]
    rw [min_eq_right (by linarith)]
    norm_num <;> ring

private theorem perpendicular_norm (u x : H) (hu : ‖u‖ = 1) :
    ‖x-⟪u,x⟫ • u‖^2 = ‖x‖^2-⟪u,x⟫^2 := by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm x u]
  ring

private theorem projection_action (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1) (x : H) :
    ‖(projection u-projection v) x‖^2 =
      (1-⟪u,v⟫^2)*⟪u,x⟫^2 + (⟪v-⟪u,v⟫ • u,x-⟪u,x⟫ • u⟫)^2 := by
  change ‖projection u x-projection v x‖^2 = _
  rw [projection_apply,projection_apply,norm_sub_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    unit_inner u hu]
  rw [real_inner_comm v u]
  ring

private theorem projection_distance (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖projection u-projection v‖ = Real.sqrt (1-⟪u,v⟫^2) := by
  let a := ⟪u,v⟫
  let b := Real.sqrt (1-a^2)
  have ha : a^2 ≤ 1 := by
    have H := pow_le_pow_left₀ (abs_nonneg a) (abs_inner_unit u v hu hv) 2
    simpa [sq_abs] using H
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr ha)
  have act (x : H) : ‖(projection u-projection v) x‖ ≤ b*‖x‖ := by
    have H := abs_real_inner_le_norm (v-a • u) (x-⟪u,x⟫ • u)
    have H' := pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow,perpendicular_norm u v hu,perpendicular_norm u x hu,hv,one_pow] at H'
    have hsq : ‖(projection u-projection v) x‖^2 ≤ (b*‖x‖)^2 := by
      rw [projection_action u v hu hv, mul_pow,hb2]
      change (1-a^2)*⟪u,x⟫^2 + _ ≤ _
      linarith only [H']
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))
      (by decide : (2:ℕ) ≠ 0)).mp hsq
  change ‖projection u-projection v‖ = b
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hb act) ?_
  have he : ‖(projection u-projection v) u‖^2 = b^2 := by
    rw [projection_action u v hu hv,unit_inner u hu,hb2,one_smul,sub_self,inner_zero_right]
    ring
  have H := (pow_left_inj₀ (norm_nonneg _) hb (by decide : (2:ℕ) ≠ 0)).mp he
  rw [← H]
  simpa [hu] using (projection u-projection v).le_opNorm u

private theorem invariance (u x y : H) :
    projection (-u) = projection u ∧ scoreProduct (-u) x y = scoreProduct u x y := by
  constructor
  · ext z
    simp [projection_apply,inner_neg_left,neg_smul]
  · simp [scoreProduct,inner_neg_left]

private theorem aligned_gap (C D : H →L[ℝ] H) (l m gap : ℝ) (u v : H)
    (hg : 0<gap) (hu : ‖u‖=1) (hv : ‖v‖=1) (hCu : C u = l • u) (hDv : D v = m • v)
    (hGap : ∀ w, ⟪u,w⟫ = 0 → gap*‖w‖ ≤ ‖C w-l • w‖) :
    ‖projection u-projection v‖ ≤ (‖C-D‖+|m-l|)/gap ∧
      ‖u-(alignment u v) • v‖^2 ≤ 2*((‖C-D‖+|m-l|)/gap)^2 := by
  let a := ⟪u,v⟫
  let w := v-a • u
  let r := (‖C-D‖+|m-l|)/gap
  have hW : ⟪u,w⟫ = 0 := by
    simp [w,a,inner_sub_right,real_inner_smul_right,hu]
  have hRes : C w-l • w = (C-D) v + (m-l) • v := by
    simp only [w,map_sub,map_smul,hCu,smul_sub,smul_smul,ContinuousLinearMap.sub_apply,hDv,sub_smul]
    rw [mul_comm a l]
    abel
  have hR : ‖w‖ ≤ r := by
    apply (le_div_iff₀ hg).2
    calc
      ‖w‖*gap = gap*‖w‖ := mul_comm _ _
      _ ≤ ‖C w-l • w‖ := hGap w hW
      _ ≤ ‖(C-D) v‖+‖(m-l) • v‖ := by rw [hRes]; exact norm_add_le _ _
      _ ≤ ‖C-D‖+|m-l| := by
        exact add_le_add (by simpa [hv] using (C-D).le_opNorm v)
          (by simp [norm_smul,Real.norm_eq_abs,hv])
  have hw2 : ‖w‖^2 = 1-a^2 := by simpa [w,a,hv] using perpendicular_norm u v hu
  have hPos : 0 ≤ 1-a^2 := by rw [← hw2]; positivity
  have hWN : ‖w‖ = Real.sqrt (1-a^2) := by
    exact (pow_left_inj₀ (norm_nonneg _) (Real.sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)).mp
      (hw2.trans (Real.sq_sqrt hPos).symm)
  obtain ⟨_,hA,hMin⟩ := aligned u v hu hv
  refine ⟨?_,?_⟩
  · rw [projection_distance u v hu hv,← hWN]
    exact hR
  · rw [hA,hMin]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hR 2
    have hAbs : |a| ≤ 1 := abs_inner_unit u v hu hv
    have hxx : |a|^2 ≤ |a| := by nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hAbs)]
    rw [sq_abs] at hxx
    change 2-2*|a| ≤ 2*r^2
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_448285.main := by
  intro H _ _
  refine ⟨signed_eigen, ?_, invariance, aligned_gap⟩
  intro u v hu hv
  obtain ⟨hS,hE,hM⟩ := aligned u v hu hv
  exact ⟨hS,hE,hM,projection_distance u v hu hv⟩
