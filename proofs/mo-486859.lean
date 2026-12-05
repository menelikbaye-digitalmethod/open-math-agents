import OMAStatements.S_mo_486859

open MeasureTheory ProbabilityTheory

private noncomputable def ceS (y : ℝ) : ℝ := Real.sqrt (y ^ 2 + 1 / 250)

private noncomputable def ceG (y : ℝ) : ℝ := (y + ceS y) / 2

private noncomputable def ceH (y : ℝ) : ℝ := 1 + (ceG y) ^ 2 / 2

private noncomputable def ceHp (y : ℝ) : ℝ := (ceG y) ^ 2 / ceS y

private noncomputable def ceHpp (y : ℝ) : ℝ :=
  (ceG y) ^ 2 * (2 * ceS y - y) / (ceS y) ^ 3

private lemma ceS_sq (y : ℝ) : (ceS y) ^ 2 = y ^ 2 + 1 / 250 := by
  simpa [ceS] using Real.sq_sqrt (by positivity)

private lemma ceS_pos (y : ℝ) : 0 < ceS y :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abs_lt_ceS (y : ℝ) : |y| < ceS y := by
  have hsq : |y| ^ 2 < (ceS y) ^ 2 := by
    rw [sq_abs, ceS_sq]
    linarith
  exact (sq_lt_sq₀ (abs_nonneg y) (ceS_pos y).le).mp hsq

private lemma ceS_sub_pos (y : ℝ) : 0 < ceS y - y := by
  linarith [le_abs_self y, abs_lt_ceS y]

private lemma ceS_add_pos (y : ℝ) : 0 < ceS y + y := by
  linarith [neg_le_abs y, abs_lt_ceS y]

private lemma two_ceS_sub_pos (y : ℝ) : 0 < 2 * ceS y - y := by
  linarith [ceS_sub_pos y, ceS_pos y]

private lemma ceG_pos (y : ℝ) : 0 < ceG y := by
  unfold ceG
  linarith [ceS_add_pos y]

private lemma ceG_mul_sub (y : ℝ) : ceG y * (ceS y - y) = 1 / 500 := by
  have hsq : (ceS y) ^ 2 - y ^ 2 = 1 / 250 := by
    linarith [ceS_sq y]
  unfold ceG
  linarith

private lemma ceHp_pos (y : ℝ) : 0 < ceHp y := by
  unfold ceHp
  exact div_pos (sq_pos_of_pos (ceG_pos y)) (ceS_pos y)

private lemma ceHpp_pos (y : ℝ) : 0 < ceHpp y := by
  unfold ceHpp
  exact div_pos (mul_pos (sq_pos_of_pos (ceG_pos y)) (two_ceS_sub_pos y))
    (pow_pos (ceS_pos y) 3)

private lemma ceH_pos (y : ℝ) : 0 < ceH y := by
  unfold ceH
  positivity

private lemma ceH_smooth : ContDiff ℝ (⊤ : ℕ∞) ceH := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) ceS :=
    ContDiff.sqrt (by fun_prop) (fun y => ne_of_gt (by positivity))
  have hg : ContDiff ℝ (⊤ : ℕ∞) ceG := ((contDiff_id.add hs).div_const 2)
  exact contDiff_const.add ((hg.pow 2).div_const 2)

private lemma hasDerivAt_ceS (y : ℝ) : HasDerivAt ceS (y / ceS y) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1 / 250) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).add_const (1 / 250 : ℝ))
  have h2 := h1.sqrt (ne_of_gt (by positivity))
  have heq : y / ceS y = 2 * y / (2 * √(y ^ 2 + 1 / 250)) := by
    have hs : ceS y ≠ 0 := ne_of_gt (ceS_pos y)
    unfold ceS at hs ⊢
    field_simp
  exact heq ▸ h2

private lemma hasDerivAt_ceG (y : ℝ) : HasDerivAt ceG (ceG y / ceS y) y := by
  have h1 := ((hasDerivAt_id y).add (hasDerivAt_ceS y)).div_const 2
  have heq : ceG y / ceS y = (1 + y / ceS y) / 2 := by
    have hs : ceS y ≠ 0 := ne_of_gt (ceS_pos y)
    unfold ceG
    field_simp
    ring
  exact heq ▸ h1

private lemma hasDerivAt_ceH (y : ℝ) : HasDerivAt ceH (ceHp y) y := by
  have hpow : HasDerivAt (fun t : ℝ => (ceG t) ^ 2 / 2)
      (((2 : ℕ) * ceG y ^ (2 - 1) * (ceG y / ceS y)) / 2) y :=
    ((hasDerivAt_ceG y).pow 2).div_const 2
  have hadd : HasDerivAt (fun t : ℝ => 1 + (ceG t) ^ 2 / 2)
      (0 + ((2 : ℕ) * ceG y ^ (2 - 1) * (ceG y / ceS y)) / 2) y :=
    (hasDerivAt_const y (1 : ℝ)).add hpow
  have heq : ceHp y = 0 + ((2 : ℕ) * ceG y ^ (2 - 1) * (ceG y / ceS y)) / 2 := by
    unfold ceHp
    ring
  exact heq ▸ hadd

private lemma hasDerivAt_ceHp (y : ℝ) : HasDerivAt ceHp (ceHpp y) y := by
  have hs : ceS y ≠ 0 := ne_of_gt (ceS_pos y)
  have hnum : HasDerivAt (fun t : ℝ => (ceG t) ^ 2) ((2 : ℕ) * ceG y ^ (2 - 1) * (ceG y / ceS y)) y :=
    (hasDerivAt_ceG y).pow 2
  have hdiv := hnum.div (hasDerivAt_ceS y) hs
  have heq : ceHpp y =
      (((2 : ℕ) * ceG y ^ (2 - 1) * (ceG y / ceS y)) * ceS y - (ceG y) ^ 2 * (y / ceS y)) /
        (ceS y) ^ 2 := by
    unfold ceHpp
    field_simp
    ring
  exact heq ▸ hdiv

private lemma ceHp_strictMono : StrictMono ceHp :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_ceHp y).deriv]
    exact ceHpp_pos y

private lemma ceH_convex : ConvexOn ℝ Set.univ ceH := by
  refine convexOn_of_deriv2_nonneg convex_univ ceH_smooth.continuous.continuousOn ?_ ?_ ?_
  · intro y _
    exact (hasDerivAt_ceH y).differentiableAt.differentiableWithinAt
  · intro y _
    have hd : deriv ceH = ceHp := funext fun t => (hasDerivAt_ceH t).deriv
    rw [hd]
    exact (hasDerivAt_ceHp y).differentiableAt.differentiableWithinAt
  · intro y _
    have hd : deriv ceH = ceHp := funext fun t => (hasDerivAt_ceH t).deriv
    change 0 ≤ deriv (deriv ceH) y
    rw [hd, (hasDerivAt_ceHp y).deriv]
    exact le_of_lt (ceHpp_pos y)

private noncomputable def ceF (v y : ℝ) : ℝ := y + v * ceHp y

private lemma hasDerivAt_ceF {v : ℝ} (y : ℝ) :
    HasDerivAt (ceF v) (1 + v * ceHpp y) y :=
  (hasDerivAt_id y).add ((hasDerivAt_ceHp y).const_mul v)

private lemma ceF_deriv_pos {v : ℝ} (hv : 0 < v) (y : ℝ) :
    0 < 1 + v * ceHpp y := by
  have := ceHpp_pos y
  positivity

private lemma ceF_strictMono {v : ℝ} (hv : 0 < v) : StrictMono (ceF v) :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_ceF y).deriv]
    exact ceF_deriv_pos hv y

private lemma ceF_continuous (v : ℝ) : Continuous (ceF v) :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_ceF y).continuousAt

private lemma ceF_surj {v : ℝ} (hv : 0 < v) (x : ℝ) : ∃ y : ℝ, ceF v y = x := by
  set a : ℝ := x - v * ceHp x
  have hpos : 0 < v * ceHp x := mul_pos hv (ceHp_pos x)
  have hab : a ≤ x := by linarith
  have hfa : ceF v a ≤ x := by
    have hlt : ceHp a < ceHp x := ceHp_strictMono (by linarith)
    unfold ceF
    have : v * ceHp a ≤ v * ceHp x := mul_le_mul_of_nonneg_left hlt.le hv.le
    linarith
  have hfx : x ≤ ceF v x := by
    unfold ceF
    linarith
  have hiv := intermediate_value_Icc hab (ceF_continuous v).continuousOn
  obtain ⟨y, _, hy⟩ := hiv ⟨hfa, hfx⟩
  exact ⟨y, hy⟩

private lemma prox_eq_of_ceF_eq {v x y : ℝ} (hv : 0 < v) (hF : ceF v y = x) :
    OMA.S_mo_486859.prox v ceH x = y := by
  set φ : ℝ → ℝ := fun t => ceH t + (t - x) ^ 2 / (2 * v)
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hderiv : ∀ t : ℝ, HasDerivAt φ ((ceF v t - x) / v) t := by
    intro t
    have hq0 := (((hasDerivAt_id t).sub_const x).pow 2).div_const (2 * v)
    have hsum := (hasDerivAt_ceH t).add hq0
    have heq : (ceF v t - x) / v =
        ceHp t + ((2 : ℕ) * (t - x) ^ (2 - 1) * 1) / (2 * v) := by
      unfold ceF
      field_simp
      ring
    exact heq ▸ hsum
  have hcont : Continuous φ :=
    ceH_smooth.continuous.add (((continuous_id.sub continuous_const).pow 2).div_const (2 * v))
  have hmin_lt : ∀ t : ℝ, t < y → φ y < φ t := by
    intro t hty
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun u => (ceF v u - x) / v)
      hty hcont.continuousOn (fun u _ => hderiv u)
    have hFc : ceF v c < ceF v y := ceF_strictMono hv hc.2
    have hneg : (ceF v c - x) / v < 0 := by
      rw [hF] at hFc
      exact div_neg_of_neg_of_pos (sub_neg.mpr hFc) hv
    rw [hslope] at hneg
    have hy_t : 0 < y - t := sub_pos.mpr hty
    rcases div_neg_iff.mp hneg with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · linarith
  have hmin_gt : ∀ t : ℝ, y < t → φ y < φ t := by
    intro t hyt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun u => (ceF v u - x) / v)
      hyt hcont.continuousOn (fun u _ => hderiv u)
    have hFc : ceF v y < ceF v c := ceF_strictMono hv hc.1
    have hpos : 0 < (ceF v c - x) / v := by
      rw [hF] at hFc
      exact div_pos (sub_pos.mpr hFc) hv
    rw [hslope] at hpos
    have ht_y : 0 < t - y := sub_pos.mpr hyt
    rcases div_pos_iff.mp hpos with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith
  have hy_min : IsMinOn φ Set.univ y := by
    intro t _
    rcases lt_trichotomy t y with hlt | rfl | hgt
    · exact (hmin_lt t hlt).le
    · change φ t ≤ φ t
      exact le_rfl
    · exact (hmin_gt t hgt).le
  have hspec := Classical.epsilon_spec (⟨y, hy_min⟩ : ∃ t, IsMinOn φ Set.univ t)
  change IsMinOn φ Set.univ (OMA.S_mo_486859.prox v ceH x) at hspec
  set p := OMA.S_mo_486859.prox v ceH x
  rcases lt_trichotomy p y with hlt | heq | hgt
  · exact absurd (hspec (Set.mem_univ y)) (not_le.mpr (hmin_lt p hlt))
  · exact heq
  · exact absurd (hspec (Set.mem_univ y)) (not_le.mpr (hmin_gt p hgt))

private lemma ceF_prox {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ceF v (OMA.S_mo_486859.prox v ceH x) = x := by
  obtain ⟨y, hy⟩ := ceF_surj hv x
  rw [prox_eq_of_ceF_eq hv hy, hy]

private lemma prox_lipschitz {v : ℝ} (hv : 0 < v) (x₁ x₂ : ℝ) :
    |OMA.S_mo_486859.prox v ceH x₁ - OMA.S_mo_486859.prox v ceH x₂| ≤ |x₁ - x₂| := by
  set y₁ := OMA.S_mo_486859.prox v ceH x₁
  set y₂ := OMA.S_mo_486859.prox v ceH x₂
  have h1 : y₁ + v * ceHp y₁ = x₁ := ceF_prox hv x₁
  have h2 : y₂ + v * ceHp y₂ = x₂ := ceF_prox hv x₂
  rcases le_total y₁ y₂ with hle | hle
  · have hhp : ceHp y₁ ≤ ceHp y₂ := ceHp_strictMono.monotone hle
    have hx : x₁ ≤ x₂ := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hx)]
    nlinarith
  · have hhp : ceHp y₂ ≤ ceHp y₁ := ceHp_strictMono.monotone hle
    have hx : x₂ ≤ x₁ := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr hx)]
    nlinarith

private lemma prox_continuous {v : ℝ} (hv : 0 < v) :
    Continuous (OMA.S_mo_486859.prox v ceH) :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε, hε, fun {x'} hx' => lt_of_le_of_lt (prox_lipschitz hv x' x) hx'⟩

private lemma hasDerivAt_prox {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (OMA.S_mo_486859.prox v ceH)
      (1 / (1 + v * ceHpp (OMA.S_mo_486859.prox v ceH x))) x := by
  have hinv := HasDerivAt.of_local_left_inverse
    (prox_continuous hv).continuousAt
    (hasDerivAt_ceF (OMA.S_mo_486859.prox v ceH x))
    (ne_of_gt (ceF_deriv_pos hv _))
    (Filter.Eventually.of_forall (ceF_prox hv))
  simpa [one_div] using hinv

private lemma deriv_prox_eq {v : ℝ} (hv : 0 < v) (x : ℝ) :
    deriv (OMA.S_mo_486859.prox v ceH) x =
      1 / (1 + v * ceHpp (OMA.S_mo_486859.prox v ceH x)) :=
  (hasDerivAt_prox hv x).deriv

private lemma deriv_prox_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 ≤ deriv (OMA.S_mo_486859.prox v ceH) x := by
  rw [deriv_prox_eq hv x]
  exact div_nonneg zero_le_one (ceF_deriv_pos hv _).le

private lemma deriv_prox_le_one {v : ℝ} (hv : 0 < v) (x : ℝ) :
    deriv (OMA.S_mo_486859.prox v ceH) x ≤ 1 := by
  rw [deriv_prox_eq hv x, div_le_one (ceF_deriv_pos hv _)]
  have := ceHpp_pos (OMA.S_mo_486859.prox v ceH x)
  linarith [mul_nonneg hv.le this.le]

private lemma deriv_prox_continuous {v : ℝ} (hv : 0 < v) :
    Continuous (deriv (OMA.S_mo_486859.prox v ceH)) := by
  have heq : deriv (OMA.S_mo_486859.prox v ceH) =
      fun x => 1 / (1 + v * ceHpp (OMA.S_mo_486859.prox v ceH x)) :=
    funext (deriv_prox_eq hv)
  rw [heq]
  have hpp_cont : Continuous ceHpp := by
    have hs : Continuous ceS :=
      Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
    have hg : Continuous ceG := (continuous_id.add hs).div_const 2
    unfold ceHpp
    exact Continuous.div ((hg.pow 2).mul ((continuous_const.mul hs).sub continuous_id))
      (hs.pow 3) (fun y => pow_ne_zero 3 (ne_of_gt (ceS_pos y)))
  exact continuous_const.div (continuous_const.add (continuous_const.mul (hpp_cont.comp (prox_continuous hv))))
    (fun x => ne_of_gt (ceF_deriv_pos hv _))

private lemma deriv_prox_integrable_prod {v : ℝ} (hv : 0 < v) :
    Integrable (fun p : ℝ × ℝ => deriv (OMA.S_mo_486859.prox v ceH) (p.1 + v * 1 * p.2))
      ((Measure.dirac (100 : ℝ)).prod (gaussianReal 0 1)) := by
  have hcont : Continuous (fun p : ℝ × ℝ =>
      deriv (OMA.S_mo_486859.prox v ceH) (p.1 + v * 1 * p.2)) :=
    (deriv_prox_continuous hv).comp (continuous_fst.add (continuous_const.mul continuous_snd))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (deriv_prox_nonneg hv _)]
  exact deriv_prox_le_one hv _

private lemma deriv_prox_integrable_gauss {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℝ => deriv (OMA.S_mo_486859.prox v ceH) (100 + v * z))
      (gaussianReal 0 1) := by
  have hcont : Continuous (fun z : ℝ =>
      deriv (OMA.S_mo_486859.prox v ceH) (100 + v * z)) :=
    (deriv_prox_continuous hv).comp (continuous_const.add (continuous_const.mul continuous_id))
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (deriv_prox_nonneg hv _)]
  exact deriv_prox_le_one hv _

private lemma prod_integral_eq_gauss {v : ℝ} (hv : 0 < v) :
    ∫ p : ℝ × ℝ, deriv (OMA.S_mo_486859.prox v ceH) (p.1 + v * 1 * p.2)
        ∂((Measure.dirac (100 : ℝ)).prod (gaussianReal 0 1)) =
      ∫ z : ℝ, deriv (OMA.S_mo_486859.prox v ceH) (100 + v * z) ∂(gaussianReal 0 1) := by
  rw [MeasureTheory.integral_prod _ (deriv_prox_integrable_prod hv), MeasureTheory.integral_dirac]
  simp

private lemma ceHpp_lower_of_ge_four {y : ℝ} (hy : 4 ≤ y) :
    17 / 20 < ceHpp y := by
  have hs_gt_y : y < ceS y := lt_of_le_of_lt (le_abs_self y) (abs_lt_ceS y)
  have hs_lt : ceS y < (21 / 20 : ℝ) * y := by
    unfold ceS
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith
  have hg_gt : y < ceG y := by
    unfold ceG
    linarith
  have h2s_gt : y < 2 * ceS y - y := by linarith
  have hs_cub_lt : (ceS y) ^ 3 < (9261 / 8000 : ℝ) * y ^ 3 := by
    have hpow := pow_lt_pow_left₀ hs_lt (ceS_pos y).le (by norm_num : 3 ≠ 0)
    have : ((21 / 20 : ℝ) * y) ^ 3 = (9261 / 8000 : ℝ) * y ^ 3 := by ring
    linarith
  have hnum_gt : y ^ 3 < (ceG y) ^ 2 * (2 * ceS y - y) := by
    have hg2 : y ^ 2 < (ceG y) ^ 2 := by nlinarith
    nlinarith
  have hy3_pos : 0 < y ^ 3 := by positivity
  unfold ceHpp
  rw [lt_div_iff₀ (pow_pos (ceS_pos y) 3)]
  nlinarith

private lemma v10_pointwise_bound (z : ℝ) :
    deriv (OMA.S_mo_486859.prox 10 ceH) (100 + 10 * z) ≤ 11 / 100 + z ^ 2 / 25 := by
  have hv10 : (0 : ℝ) < 10 := by norm_num
  by_cases hz : 5 ≤ |z|
  · have hz2 : 1 ≤ z ^ 2 / 25 := by
      have : 25 ≤ z ^ 2 := by
        rw [← sq_abs]
        nlinarith
      linarith
    linarith [deriv_prox_le_one hv10 (100 + 10 * z)]
  · have hzl : -5 < z := by
      have := lt_of_not_ge hz
      linarith [neg_le_abs z]
    have hx : 50 < 100 + 10 * z := by linarith
    set y := OMA.S_mo_486859.prox 10 ceH (100 + 10 * z)
    have hFy : ceF 10 y = 100 + 10 * z := ceF_prox hv10 _
    have hs4_lt : ceS 4 < 401 / 100 := by
      unfold ceS
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs4_gt : (4 : ℝ) < ceS 4 := by
      unfold ceS
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hg4_lt : ceG 4 < 4005 / 1000 := by
      unfold ceG
      linarith
    have hhp4_lt : ceHp 4 < 41 / 10 := by
      unfold ceHp
      rw [div_lt_iff₀ (ceS_pos 4)]
      have hg4_pos : 0 < ceG 4 := ceG_pos 4
      nlinarith
    have hF4_lt : ceF 10 4 < ceF 10 y := by
      rw [hFy]
      unfold ceF
      linarith
    have hy4 : 4 < y := by
      by_contra hnot
      have hle : y ≤ 4 := le_of_not_gt hnot
      exact absurd hF4_lt (not_lt.mpr ((ceF_strictMono hv10).monotone hle))
    have hpp_gt : 17 / 20 < ceHpp y := ceHpp_lower_of_ge_four hy4.le
    have hden_gt : 100 / 11 < 1 + 10 * ceHpp y := by linarith
    have hderiv_le : deriv (OMA.S_mo_486859.prox 10 ceH) (100 + 10 * z) ≤ 11 / 100 := by
      rw [deriv_prox_eq hv10 (100 + 10 * z)]
      change 1 / (1 + 10 * ceHpp y) ≤ 11 / 100
      rw [div_le_iff₀ (ceF_deriv_pos hv10 y)]
      linarith
    have hz2_nn : 0 ≤ z ^ 2 / 25 := by positivity
    linarith

private lemma integral_sq_gaussianReal :
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hv
  simpa using hv

private lemma v10_integral_le :
    ∫ p : ℝ × ℝ, deriv (OMA.S_mo_486859.prox 10 ceH) (p.1 + 10 * 1 * p.2)
        ∂((Measure.dirac (100 : ℝ)).prod (gaussianReal 0 1)) ≤ 3 / 20 := by
  have hv10 : (0 : ℝ) < 10 := by norm_num
  rw [prod_integral_eq_gauss hv10]
  have hsq_int : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
  have hrhs_int : Integrable (fun z : ℝ => (11 / 100 : ℝ) + z ^ 2 / 25) (gaussianReal 0 1) :=
    (integrable_const _).add (hsq_int.div_const 25)
  have hmono := MeasureTheory.integral_mono (deriv_prox_integrable_gauss hv10)
    hrhs_int v10_pointwise_bound
  have hrhs_val : ∫ z : ℝ, ((11 / 100 : ℝ) + z ^ 2 / 25) ∂(gaussianReal 0 1) = 3 / 20 := by
    rw [integral_add (integrable_const _) (hsq_int.div_const 25),
      integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, integral_div, integral_sq_gaussianReal]
    norm_num
  linarith

private lemma ceHpp_upper_of_lt_neg_ten {y : ℝ} (hy : y < -10) :
    ceHpp y < 3 / 10 ^ 10 := by
  have hs_gt : -y < ceS y := by
    have := abs_lt_ceS y
    linarith [neg_le_abs y]
  have hs10 : 10 < ceS y := by linarith
  have hs_sub : 20 < ceS y - y := by linarith
  have hg_lt : ceG y < 1 / 10000 := by
    have hmul := ceG_mul_sub y
    have hgp := ceG_pos y
    nlinarith
  have h2s_lt : 2 * ceS y - y < 3 * ceS y := by linarith
  have hs_pos := ceS_pos y
  have hg_pos := ceG_pos y
  have hg2_lt : (ceG y) ^ 2 < 1 / 10 ^ 8 := by nlinarith
  have hnum_lt : (ceG y) ^ 2 * (2 * ceS y - y) < (3 / 10 ^ 8 : ℝ) * ceS y := by
    nlinarith
  have hs2_gt : (100 : ℝ) < (ceS y) ^ 2 := by nlinarith
  have hden_gt : (100 : ℝ) * ceS y < (ceS y) ^ 3 := by
    have : (ceS y) ^ 3 = (ceS y) ^ 2 * ceS y := by ring
    nlinarith
  unfold ceHpp
  rw [div_lt_iff₀ (pow_pos hs_pos 3)]
  nlinarith

private lemma v1000_interval_lower {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) (-1 / 5)) :
    99 / 100 ≤ deriv (OMA.S_mo_486859.prox 1000 ceH) (100 + 1000 * z) := by
  have hv1000 : (0 : ℝ) < 1000 := by norm_num
  have hx : 100 + 1000 * z ≤ -100 := by
    have := hz.2
    linarith
  set y := OMA.S_mo_486859.prox 1000 ceH (100 + 1000 * z)
  have hFy : ceF 1000 y = 100 + 1000 * z := ceF_prox hv1000 _
  have hF_neg10 : ceF 1000 y < ceF 1000 (-10) := by
    rw [hFy]
    unfold ceF
    linarith [ceHp_pos (-10)]
  have hy_lt : y < -10 := by
    by_contra hnot
    exact absurd hF_neg10 (not_lt.mpr ((ceF_strictMono hv1000).monotone (le_of_not_gt hnot)))
  have hpp_lt : ceHpp y < 3 / 10 ^ 10 := ceHpp_upper_of_lt_neg_ten hy_lt
  have hden_lt : 1 + 1000 * ceHpp y < 100 / 99 := by linarith
  rw [deriv_prox_eq hv1000 (100 + 1000 * z)]
  change 99 / 100 ≤ 1 / (1 + 1000 * ceHpp y)
  rw [le_div_iff₀ (ceF_deriv_pos hv1000 y)]
  linarith

private lemma gaussianReal_interval_lower :
    24 / 125 ≤ (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) (-1 / 5)) := by
  have hv1 : (1 : NNReal) ≠ 0 := one_ne_zero
  have happly := ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv1 (Set.Icc (-1 : ℝ) (-1 / 5))
  rw [MeasureTheory.measureReal_def, happly]
  have hnn_pdf : 0 ≤ ∫ x in Set.Icc (-1 : ℝ) (-1 / 5), gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg 0 1 x
  rw [ENNReal.toReal_ofReal hnn_pdf]
  have hsqrt_pi : √(2 * Real.pi * (1 : ℝ)) < 63 / 25 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 33 / 20 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      norm_num
    have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < (33 / 20 : ℝ) ^ 2 := by
      rw [hsq]
      linarith [Real.exp_one_lt_d9]
    exact (sq_lt_sq₀ (Real.exp_pos _).le (by norm_num)).mp hlt
  have hpdf_lb : ∀ z ∈ Set.Icc (-1 : ℝ) (-1 / 5), (24 / 100 : ℝ) ≤ gaussianPDFReal 0 1 z := by
    intro z hz
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hz2 : z ^ 2 ≤ 1 := by
      have h1 := hz.1
      have h2 := hz.2
      nlinarith
    have hexp_z : (20 / 33 : ℝ) ≤ Real.exp (-z ^ 2 / 2) := by
      have harg : (-1 / 2 : ℝ) ≤ -z ^ 2 / 2 := by linarith
      have h1 : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-z ^ 2 / 2) := Real.exp_le_exp.mpr harg
      have h2 : (20 / 33 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ (Real.exp_pos _)]
        linarith
      have h3 : (Real.exp (1 / 2 : ℝ))⁻¹ = Real.exp (-1 / 2 : ℝ) := by
        rw [← Real.exp_neg]
        ring_nf
      linarith
    have hinv_pi : (25 / 63 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := by
      rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hsqrt_pi' : √(2 * Real.pi) < 63 / 25 := by simpa using hsqrt_pi
      linarith
    have hprod : (25 / 63 : ℝ) * (20 / 33) ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) :=
      mul_le_mul hinv_pi hexp_z (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    linarith
  have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
    ((integrable_gaussianPDFReal 0 1).integrableOn) measurableSet_Icc hpdf_lb
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul] at hmono
  linarith

private lemma v1000_integral_ge :
    594 / 3125 ≤
      ∫ p : ℝ × ℝ, deriv (OMA.S_mo_486859.prox 1000 ceH) (p.1 + 1000 * 1 * p.2)
        ∂((Measure.dirac (100 : ℝ)).prod (gaussianReal 0 1)) := by
  have hv1000 : (0 : ℝ) < 1000 := by norm_num
  rw [prod_integral_eq_gauss hv1000]
  have hint : Integrable (fun z : ℝ => deriv (OMA.S_mo_486859.prox 1000 ceH) (100 + 1000 * z))
      (gaussianReal 0 1) := deriv_prox_integrable_gauss hv1000
  have hset_le : ∫ z in Set.Icc (-1 : ℝ) (-1 / 5),
        deriv (OMA.S_mo_486859.prox 1000 ceH) (100 + 1000 * z) ∂(gaussianReal 0 1) ≤
      ∫ z : ℝ, deriv (OMA.S_mo_486859.prox 1000 ceH) (100 + 1000 * z) ∂(gaussianReal 0 1) :=
    MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun z =>
      deriv_prox_nonneg hv1000 _)
  have hmono := setIntegral_mono_on (integrableOn_const) hint.integrableOn measurableSet_Icc
    (fun z hz => v1000_interval_lower hz)
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
  have hmeas := gaussianReal_interval_lower
  have : (594 / 3125 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) (-1 / 5)) * (99 / 100) := by
    nlinarith
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486859.main) := by
  intro hmain
  have hanti := hmain ceH ceH_pos ceH_smooth ceH_convex 1 zero_lt_one (Measure.dirac (100 : ℝ))
  have hv10 : (10 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hv1000 : (1000 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have hle := hanti hv10 hv1000 (by norm_num : (10 : ℝ) ≤ 1000)
  dsimp only at hle
  have hcomb : (594 / 3125 : ℝ) ≤ 3 / 20 := v1000_integral_ge.trans (hle.trans v10_integral_le)
  norm_num at hcomb
