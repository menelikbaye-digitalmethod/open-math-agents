import OMAStatements.S_mo_314558

open OMA.S_mo_314558 Real Set MeasureTheory Filter

namespace SideShift

theorem wheel_bound (v w : ℝ) : max |v-w| |v+w| = |v|+|w| := by
  rcases le_total 0 v with hv | hv <;> rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hv, abs_of_nonneg hw, abs_of_nonneg (add_nonneg hv hw)]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rw [abs_of_nonneg hv, abs_of_nonpos hw, abs_of_nonneg (sub_nonneg.mpr (hw.trans hv))]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h : |v+w| ≤ -(v-w) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos hv, abs_of_nonneg hw, abs_of_nonpos (sub_nonpos.mpr (hv.trans hw)),
      max_eq_left h]
    ring
  · rw [abs_of_nonpos hv, abs_of_nonpos hw, abs_of_nonpos (add_nonpos hv hw)]
    have H : |v-w| ≤ -(v+w) := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [max_eq_right H]
    ring

private theorem projection_bound (m r θ : ℝ) (hr : 0 ≤ r) (hrπ : r ≤ π/4)
    (hm : |m| ≤ r) (hθ : |θ-m| ≤ r) :
    |sin θ - tan m*cos θ| ≤ sin r / cos r := by
  have hp := pi_pos
  have hcm : 0 < cos m := cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hm).1], by linarith [(abs_le.mp hm).2]⟩
  have hcr : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcc : cos r ≤ cos m := by
    rw [← cos_abs m]
    exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith⟩
      ⟨hr, by linarith⟩ hm
  have hsin : |sin (θ-m)| ≤ sin r := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith : |θ-m| ≤ π)]
    exact strictMonoOn_sin.monotoneOn ⟨by linarith [abs_nonneg (θ-m)], by linarith⟩
      ⟨by linarith, by linarith⟩ hθ
  have hproj : sin θ - tan m*cos θ = sin (θ-m) / cos m := by
    rw [tan_eq_sin_div_cos, sin_sub]
    field_simp
  rw [hproj, abs_div, abs_of_pos hcm]
  exact (div_le_div_of_nonneg_right hsin hcm.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans hsin) hcr hcc)

theorem integrated_lateral_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (v θ : Ω → ℝ) (m r d : ℝ) (hr : 0 < r) (hrπ : r ≤ π/4)
    (hm : |m| ≤ r) (hθ : ∀ᵐ t ∂μ, |θ t-m| ≤ r)
    (hv : Integrable v μ) (hMeas : Measurable θ)
    (hx : (∫ t, v t*cos (θ t) ∂μ) = 0)
    (hy : (∫ t, v t*sin (θ t) ∂μ) = d) :
    d*(cos r/sin r) ≤ ∫ t, |v t| ∂μ := by
  have hπ := pi_pos
  have hs : 0 < sin r := sin_pos_of_pos_of_lt_pi hr (by linarith)
  have hc : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hX : Integrable (fun t => v t*cos (θ t)) μ :=
    hv.mul_bdd (continuous_cos.measurable.comp hMeas).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hY : Integrable (fun t => v t*sin (θ t)) μ :=
    hv.mul_bdd (continuous_sin.measurable.comp hMeas).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  have hLeft : Integrable (fun t => v t*sin (θ t)-tan m*(v t*cos (θ t))) μ :=
    hY.sub (hX.const_mul (tan m))
  have hRight : Integrable (fun t => (sin r/cos r)* |v t|) μ :=
    hv.abs.const_mul _
  have hI := integral_mono_ae hLeft hRight (show ∀ᵐ t ∂μ,
      v t*sin (θ t)-tan m*(v t*cos (θ t)) ≤ (sin r/cos r)* |v t| by
    filter_upwards [hθ] with t ht
    have he : v t*sin (θ t)-tan m*(v t*cos (θ t)) =
        v t*(sin (θ t)-tan m*cos (θ t)) := by ring
    rw [he]
    calc
      _ ≤ |v t*(sin (θ t)-tan m*cos (θ t))| := le_abs_self _
      _ = |v t| * |sin (θ t)-tan m*cos (θ t)| := abs_mul _ _
      _ ≤ _ := by rw [mul_comm (sin r/cos r)]; exact
        mul_le_mul_of_nonneg_left (projection_bound m r (θ t) hr.le hrπ hm ht) (abs_nonneg _))
  rw [integral_sub hY (hX.const_mul (tan m)), integral_const_mul, hx, hy,
    mul_zero, sub_zero, integral_const_mul] at hI
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hs).2
  rw [div_mul_eq_mul_div] at hI
  exact ((le_div_iff₀ hc).1 hI).trans_eq (mul_comm _ _)

private theorem sideways_deriv (b d α : ℝ) (hs : sin α ≠ 0) :
    HasDerivAt (sidewaysCost b d) (4*b-d/(sin α)^2) α := by
  have hq := (hasDerivAt_cos α).div (hasDerivAt_sin α) hs
  have h : HasDerivAt (sidewaysCost b d)
      (4*b*1+d*((-sin α*sin α-cos α*cos α)/(sin α)^2)) α :=
    ((hasDerivAt_id α).const_mul (4*b)).add (hq.const_mul d)
  have hk : -sin α*sin α-cos α*cos α = -1 := by nlinarith [sin_sq_add_cos_sq α]
  have he : 4*b*1+d*((-sin α*sin α-cos α*cos α)/(sin α)^2) =
      4*b-d/(sin α)^2 := by rw [hk]; ring
  exact he ▸ h

theorem solve_sideways (b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    0 < bestHalfAngle b d ∧ bestHalfAngle b d ≤ π/4 ∧
    ∀ α : ℝ, 0 < α → α ≤ π/4 →
      sidewaysCost b d (bestHalfAngle b d) ≤ sidewaysCost b d α := by
  let k := min (1/2) (d/(4*b))
  let a := bestHalfAngle b d
  have hp := pi_pos
  have hq : 0 < d/(4*b) := div_pos hd (by positivity)
  have hk : 0 < k := lt_min (by norm_num) hq
  have hk' : k ≤ 1/2 := min_le_left _ _
  have hkq : k ≤ d/(4*b) := min_le_right _ _
  have hsqrt : 0 < √k := Real.sqrt_pos.2 hk
  have hk_sq : (√k)^2 = k := sq_sqrt hk.le
  have half_sq : (sin (π/4))^2 = 1/2 := by
    rw [sin_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ha0 : 0 < a := arcsin_pos.2 hsqrt
  have hhigh : √k ≤ sin (π/4) := by
    have hpos : 0 < sin (π/4) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    by_contra! h
    nlinarith [sq_nonneg (√k-sin (π/4)),
      mul_pos (sub_pos.mpr h) (add_pos hsqrt hpos)]
  have haπ : a ≤ π/4 := by
    change arcsin (√k) ≤ π/4
    rw [← arcsin_sin (by linarith : -(π/2) ≤ π/4)
      (by linarith : π/4 ≤ π/2)] 
    exact monotone_arcsin hhigh
  have hz : sin a = √k := by
    change sin (arcsin (√k)) = √k
    exact sin_arcsin (by linarith) (hhigh.trans (sin_le_one _))
  have hsin x (hx : 0 < x) (hxp : x ≤ π/4) : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hder x (hx : 0 < x) (hxp : x ≤ π/4) :=
    sideways_deriv b d x (hsin x hx hxp).ne'
  have hmonoSin {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ π/4) :
      sin x ≤ sin y := strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hxy
  refine ⟨ha0, haπ, ?_⟩
  intro x hx hxπ
  rcases le_total x a with hxa | hax
  · apply (antitoneOn_of_deriv_nonpos (convex_Icc x a) ?_ ?_ ?_)
      (show x ∈ Icc x a from ⟨le_rfl,hxa⟩) (show a ∈ Icc x a from ⟨hxa,le_rfl⟩) hxa
    · intro t ht
      exact (hder t (hx.trans_le ht.1) (ht.2.trans haπ)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' : t ∈ Icc x a := interior_subset ht
      exact (hder t (hx.trans_le ht'.1) (ht'.2.trans haπ)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc x a := interior_subset ht
      have ht0 := hx.trans_le ht'.1
      have htπ := ht'.2.trans haπ
      rw [(hder t ht0 htπ).deriv, sub_nonpos, le_div_iff₀ (sq_pos_of_pos (hsin t ht0 htπ))]
      have hts := hmonoSin ht0 ht'.2 haπ
      rw [hz] at hts
      have htSq : (sin t)^2 ≤ k := by
        rw [← hk_sq]
        exact sq_le_sq.2 (by simpa [abs_of_pos (hsin t ht0 htπ), abs_of_pos hsqrt] using hts)
      have htK := (htSq.trans hkq)
      have H := (le_div_iff₀ (by positivity : 0 < 4*b)).1 htK
      simpa [mul_comm] using H
  · by_cases hlarge : (1/2 : ℝ) ≤ d/(4*b)
    · have haEq : a = π/4 := by
        apply strictMonoOn_sin.injOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
        have hkEq : k = 1/2 := min_eq_left hlarge
        rw [hz]
        nlinarith [mul_nonneg (sub_nonneg.mpr hhigh)
          (add_nonneg hsqrt.le ((hsin (π/4) (by linarith) le_rfl).le))]
      rw [show x = a by linarith]
    · have hkEq : k = d/(4*b) := min_eq_right (le_of_not_ge hlarge)
      apply (monotoneOn_of_deriv_nonneg (convex_Icc a x) ?_ ?_ ?_)
        (show a ∈ Icc a x from ⟨le_rfl,hax⟩) (show x ∈ Icc a x from ⟨hax,le_rfl⟩) hax
      · intro t ht
        exact (hder t (ha0.trans_le ht.1) (ht.2.trans hxπ)).continuousAt.continuousWithinAt
      · intro t ht
        have ht' : t ∈ Icc a x := interior_subset ht
        exact (hder t (ha0.trans_le ht'.1) (ht'.2.trans hxπ)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Icc a x := interior_subset ht
        have ht0 := ha0.trans_le ht'.1
        have htπ := ht'.2.trans hxπ
        rw [(hder t ht0 htπ).deriv, sub_nonneg, div_le_iff₀ (sq_pos_of_pos (hsin t ht0 htπ))]
        have hts := hmonoSin ha0 ht'.1 htπ
        rw [hz] at hts
        have htSq : k ≤ (sin t)^2 := by
          rw [← hk_sq]
          exact sq_le_sq.2 (by simpa [abs_of_pos (hsin t ht0 htπ), abs_of_pos hsqrt] using hts)
        rw [hkEq] at htSq
        have H := (div_le_iff₀ (by positivity : 0 < 4*b)).1 htSq
        simpa [mul_comm] using H

theorem corrective_motion (d a : ℝ) (hd : 0 < d) (ha : 0 < a) (hp : a ≤ π/4) :
    ∃ v u : ℝ, v*cos (2*a)+u = 0 ∧ v*sin (2*a) = d ∧
      |v|+|u| = d*(cos a / sin a) := by
  have hπ := pi_pos
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hc : 0 < cos a := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hs' : 0 < sin (2*a) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc' : 0 ≤ cos (2*a) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  let v := d/sin (2*a)
  refine ⟨v, -v*cos (2*a), by ring, ?_, ?_⟩
  · exact div_mul_cancel₀ d hs'.ne'
  · have hv : 0 < v := div_pos hd hs'
    rw [abs_of_pos hv, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv.le) hc')]
    dsimp [v]
    rw [sin_two_mul, cos_two_mul]
    field_simp
    nlinarith [sin_sq_add_cos_sq a]

theorem motion_lower_bound (V b d T turnVar length : ℝ) (hb : 0 < b) (hd : 0 < d)
    (hbudget : length+b*turnVar ≤ V*T)
    (hcases : (π ≤ turnVar ∧ d ≤ length) ∨
      ∃ a : ℝ, 0 < a ∧ a ≤ π/4 ∧ 4*a ≤ turnVar ∧ d*(cos a/sin a) ≤ length) :
    sidewaysCost b d (bestHalfAngle b d) ≤ V*T := by
  obtain ⟨_, _, hMin⟩ := solve_sideways b d hb hd
  have hπ := pi_pos
  rcases hcases with ⟨hvar, hlen⟩ | ⟨a, ha, haπ, hvar, hlen⟩
  · have h := hMin (π/4) (by linarith) le_rfl
    apply h.trans
    unfold sidewaysCost
    rw [cos_pi_div_four, sin_pi_div_four,
      div_self (show √2/2 ≠ (0:ℝ) from (by positivity : 0 < √(2:ℝ)/2).ne')]
    linarith [mul_le_mul_of_nonneg_left hvar hb.le]
  · apply (hMin a ha haπ).trans
    unfold sidewaysCost
    linarith [mul_le_mul_of_nonneg_left hvar hb.le]

end SideShift

theorem OMA.solution : type_of% @OMA.S_mo_314558.main := by
  refine ⟨SideShift.wheel_bound, ?_, SideShift.solve_sideways, SideShift.corrective_motion,
    SideShift.motion_lower_bound⟩
  intro Ω _ μ v θ m r d hr hrπ hm hθ hv hMeas hx hy
  exact SideShift.integrated_lateral_bound μ v θ m r d hr hrπ hm hθ hv hMeas hx hy
