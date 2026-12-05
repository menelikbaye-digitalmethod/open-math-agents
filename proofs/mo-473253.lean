import OMAStatements.S_mo_473253

open MeasureTheory Set
open scoped NNReal ENNReal Interval

namespace Sonnet473253

open OMA.S_mo_473253

noncomputable def psi (u : ℝ) : ℝ := max (-1) (min (max (1 - 2 * |u|) (2 * u - 3)) 1)
noncomputable def xc (x : ℝ) : ℝ := max 0 (min x 1)
noncomputable def W (v : Point) : ℝ := 1 + xc v.1.1 * psi (v.2 + v.1.2)

lemma psi_bound (u : ℝ) : -1 ≤ psi u ∧ psi u ≤ 1 := by
  unfold psi
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma psi_lip (u u' : ℝ) : |psi u - psi u'| ≤ 2 * |u - u'| := by
  unfold psi
  have h1 := abs_max_sub_max_le_max (-1) (min (max (1 - 2 * |u|) (2 * u - 3)) 1)
    (-1) (min (max (1 - 2 * |u'|) (2 * u' - 3)) 1)
  have h2 := abs_min_sub_min_le_max (max (1 - 2 * |u|) (2 * u - 3)) 1
    (max (1 - 2 * |u'|) (2 * u' - 3)) 1
  have h3 := abs_max_sub_max_le_max (1 - 2 * |u|) (2 * u - 3) (1 - 2 * |u'|) (2 * u' - 3)
  have e1 : |(1 - 2 * |u|) - (1 - 2 * |u'|)| ≤ 2 * |u - u'| := by
    have : (1 - 2 * |u|) - (1 - 2 * |u'|) = 2 * (|u'| - |u|) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := abs_abs_sub_abs_le_abs_sub u' u
    rw [abs_sub_comm u' u] at this
    linarith
  have e2 : |(2 * u - 3) - (2 * u' - 3)| ≤ 2 * |u - u'| := by
    have : (2 * u - 3) - (2 * u' - 3) = 2 * (u - u') := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h3' := h3.trans (max_le e1 e2)
  have hz : (0:ℝ) ≤ 2 * |u - u'| := by positivity
  have h2' := h2.trans (max_le h3' (by simpa using hz))
  exact h1.trans (max_le (by simpa using hz) h2')

lemma psi_cont : Continuous psi := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro u u'
  simpa [Real.dist_eq] using psi_lip u u'

lemma xc_bound (x : ℝ) : 0 ≤ xc x ∧ xc x ≤ 1 := by
  unfold xc
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma xc_lip (x x' : ℝ) : |xc x - xc x'| ≤ |x - x'| := by
  unfold xc
  have h1 := abs_max_sub_max_le_max 0 (min x 1) 0 (min x' 1)
  have h2 := abs_min_sub_min_le_max x 1 x' 1
  simp only [sub_self, abs_zero] at h1 h2
  have h2' : |min x 1 - min x' 1| ≤ |x - x'| := by
    refine h2.trans (max_le le_rfl (abs_nonneg _))
  exact h1.trans (max_le (abs_nonneg _) h2')

lemma xc_of {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : xc x = x := by
  unfold xc
  rw [min_eq_left h1, max_eq_right h0]

lemma W_lip : LipschitzWith 5 W := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
  have hd : dist (((x, y), z) : Point) ((x', y'), z') = max (max |x - x'| |y - y'|) |z - z'| := by
    simp [Prod.dist_eq, Real.dist_eq]
  have hx : |x - x'| ≤ dist (((x, y), z) : Point) ((x', y'), z') := by
    rw [hd]; exact le_max_of_le_left (le_max_left _ _)
  have hy : |y - y'| ≤ dist (((x, y), z) : Point) ((x', y'), z') := by
    rw [hd]; exact le_max_of_le_left (le_max_right _ _)
  have hz : |z - z'| ≤ dist (((x, y), z) : Point) ((x', y'), z') := by
    rw [hd]; exact le_max_right _ _
  have hpsi := psi_lip (z + y) (z' + y')
  have hsum : |(z + y) - (z' + y')| ≤ |z - z'| + |y - y'| := by
    have : (z + y) - (z' + y') = (z - z') + (y - y') := by ring
    rw [this]; exact abs_add_le _ _
  have hxc := xc_lip x x'
  obtain ⟨a0, a1⟩ := xc_bound x
  obtain ⟨b0, b1⟩ := psi_bound (z + y)
  obtain ⟨c0, c1⟩ := psi_bound (z' + y')
  have hab : |xc x| ≤ 1 := by rw [abs_of_nonneg a0]; exact a1
  have hbc : |psi (z' + y')| ≤ 1 := abs_le.mpr ⟨c0, c1⟩
  show dist (W ((x, y), z)) (W ((x', y'), z')) ≤
    ((5 : ℝ≥0) : ℝ) * dist (((x, y), z) : Point) ((x', y'), z')
  rw [Real.dist_eq]
  simp only [W]
  rw [← Real.dist_eq] at hd
  simp only [Real.dist_eq] at hd
  have key : (1 + xc x * psi (z + y)) - (1 + xc x' * psi (z' + y')) =
      xc x * (psi (z + y) - psi (z' + y')) + (xc x - xc x') * psi (z' + y') := by ring
  rw [key]
  have t1 : |xc x * (psi (z + y) - psi (z' + y'))| ≤ 1 * |psi (z + y) - psi (z' + y')| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)
  have t2 : |(xc x - xc x') * psi (z' + y')| ≤ |xc x - xc x'| * 1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbc (abs_nonneg _)
  have := abs_add_le (xc x * (psi (z + y) - psi (z' + y'))) ((xc x - xc x') * psi (z' + y'))
  push_cast
  linarith

lemma W_nonneg (v : Point) : 0 ≤ W v := by
  unfold W
  obtain ⟨a0, a1⟩ := xc_bound v.1.1
  obtain ⟨b0, b1⟩ := psi_bound (v.2 + v.1.2)
  nlinarith [mul_nonneg a0 (by linarith : 0 ≤ psi (v.2 + v.1.2) + 1)]

lemma W_adm : Admissible W := ⟨⟨5, W_lip⟩, W_nonneg⟩

lemma W_box (x y z : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : W ((x, y), z) = 1 + x * psi (z + y) := by
  unfold W; simp only; rw [xc_of h0 h1]

lemma psi0 : psi 0 = 1 := by norm_num [psi]
lemma psi1 : psi 1 = -1 := by norm_num [psi]
lemma psi_q : psi (1/4) = 1/2 := by
  norm_num [psi, abs_of_pos]
lemma psi_h : psi (1/2) = 0 := by
  norm_num [psi, abs_of_pos]

lemma W_varies : varies W := by
  constructor
  · refine ⟨1/4, by norm_num, 1/2, by norm_num, 1/4, by norm_num, 0, by norm_num, ?_⟩
    rw [W_box _ _ _ (by norm_num) (by norm_num), W_box _ _ _ (by norm_num) (by norm_num)]
    norm_num [psi_q]
  · refine ⟨1/2, by norm_num, 1/4, by norm_num, 1/2, by norm_num, 0, by norm_num, ?_⟩
    rw [W_box _ _ _ (by norm_num) (by norm_num), W_box _ _ _ (by norm_num) (by norm_num)]
    norm_num [psi_q, psi_h]

lemma psi_eq1 {u : ℝ} (h0 : -1 ≤ u) (h1 : u ≤ 0) : psi u = 1 + 2 * u := by
  unfold psi
  rw [abs_of_nonpos h1, max_eq_left (a := 1 - 2 * -u) (b := 2 * u - 3) (by linarith),
    min_eq_left (a := 1 - 2 * -u) (b := 1) (by linarith),
    max_eq_right (a := -1) (b := 1 - 2 * -u) (by linarith)]
  ring

lemma psi_eq2 {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : psi u = 1 - 2 * u := by
  unfold psi
  rw [abs_of_nonneg h0, max_eq_left (a := 1 - 2 * u) (b := 2 * u - 3) (by linarith),
    min_eq_left (a := 1 - 2 * u) (b := 1) (by linarith),
    max_eq_right (a := -1) (b := 1 - 2 * u) (by linarith)]

lemma psi_eq3 {u : ℝ} (h0 : 1 ≤ u) (h1 : u ≤ 2) : psi u = 2 * u - 3 := by
  unfold psi
  rw [abs_of_nonneg (by linarith : 0 ≤ u), max_eq_right (a := 1 - 2 * u) (b := 2 * u - 3) (by linarith),
    min_eq_left (a := 2 * u - 3) (b := 1) (by linarith),
    max_eq_right (a := -1) (b := 2 * u - 3) (by linarith)]

lemma shift (F : ℝ → ℝ) (hF : Continuous F) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∫ z in (-1:ℝ)..1, F (psi (z + y)) = ∫ s in (-1:ℝ)..1, F s := by
  have hG : Continuous fun u => F (psi u) := hF.comp psi_cont
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable a b
  have hGi : ∀ a b : ℝ, IntervalIntegrable (fun u => F (psi u)) volume a b :=
    fun a b => hG.intervalIntegrable a b
  rw [intervalIntegral.integral_comp_add_right (fun u => F (psi u)) y]
  have s1 : ∫ u in (-1 + y)..0, F (psi u) = ∫ u in (-1 + y)..0, F (2 * u + 1) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only
    rw [psi_eq1 (by linarith [hu.1]) hu.2]; ring_nf
  have s2 : ∫ u in (0:ℝ)..1, F (psi u) = ∫ u in (0:ℝ)..1, F (1 - 2 * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    simp only
    rw [psi_eq2 hu.1 hu.2]
  have s3 : ∫ u in (1:ℝ)..(1 + y), F (psi u) = ∫ u in (1:ℝ)..(1 + y), F (2 * u + (-3)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    simp only
    rw [psi_eq3 hu.1 (by linarith [hu.2])]; ring_nf
  have sp1 := intervalIntegral.integral_add_adjacent_intervals (hGi (-1 + y) 0) (hGi 0 1)
  have sp2 := intervalIntegral.integral_add_adjacent_intervals (hGi (-1 + y) 1) (hGi 1 (1 + y))
  have p1 := intervalIntegral.integral_comp_mul_add (a := -1 + y) (b := 0) F
    (two_ne_zero : (2:ℝ) ≠ 0) 1
  have p2 := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1) F
    (two_ne_zero : (2:ℝ) ≠ 0) 1
  have p3 := intervalIntegral.integral_comp_mul_add (a := 1) (b := 1 + y) F
    (two_ne_zero : (2:ℝ) ≠ 0) (-3)
  have b1 : 2 * (-1 + y) + 1 = 2 * y - 1 := by ring
  have b2 : 2 * (0:ℝ) + 1 = 1 := by norm_num
  have b3 : 1 - 2 * (1:ℝ) = -1 := by norm_num
  have b4 : 1 - 2 * (0:ℝ) = 1 := by norm_num
  have b5 : 2 * (1:ℝ) + (-3) = -1 := by norm_num
  have b6 : 2 * (1 + y) + (-3) = 2 * y - 1 := by ring
  rw [b1, b2] at p1
  rw [b3, b4] at p2
  rw [b5, b6] at p3
  have sp3 := intervalIntegral.integral_add_adjacent_intervals (hFi (-1) (2 * y - 1))
    (hFi (2 * y - 1) 1)
  rw [← sp2, ← sp1, s1, s2, s3, p1, p2, p3]
  simp only [smul_eq_mul]
  linarith

lemma K_cont {p : ℝ} (hp : 0 ≤ p) : Continuous fun t : ℝ => |t| ^ p :=
  (Real.continuous_rpow_const hp).comp continuous_abs

lemma int_abs_rpow {p : ℝ} (hp : 0 < p) : ∫ s in (-1:ℝ)..1, |s| ^ p = 2 / (p + 1) := by
  have hK := K_cont hp.le
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ p) volume a b :=
    fun a b => hK.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)]
  have e1 : ∫ s in (0:ℝ)..1, |s| ^ p = 1 / (p + 1) := by
    have : ∫ s in (0:ℝ)..1, |s| ^ p = ∫ s in (0:ℝ)..1, s ^ p := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num)] at hu
      simp only
      rw [abs_of_nonneg hu.1]
    rw [this, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith), Real.one_rpow]
    simp
  have e2 : ∫ s in (-1:ℝ)..0, |s| ^ p = 1 / (p + 1) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun t : ℝ => |t| ^ p)
    simp only [abs_neg, neg_zero] at this
    rw [← this, e1]
  rw [e1, e2]; ring

lemma L1 {p : ℝ} (hp : 0 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (-1:ℝ)..1, |s| ^ p ≤ ∫ s in (-1:ℝ)..1, |s - a| ^ p := by
  have hK := K_cont hp
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ p) volume a b :=
    fun a b => hK.intervalIntegrable a b
  have h0 := intervalIntegral.integral_comp_sub_right (a := -1) (b := 1) (fun t : ℝ => |t| ^ p) a
  rw [h0]
  have sa := intervalIntegral.integral_add_adjacent_intervals (hi (-1 - a) (-1)) (hi (-1) (1 - a))
  have sb := intervalIntegral.integral_add_adjacent_intervals (hi (-1) (1 - a)) (hi (1 - a) 1)
  have A1 := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) (fun t : ℝ => |t| ^ p) (-1)
  have A3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := a) (fun t : ℝ => |t| ^ p) 1
  simp only [sub_zero] at A1 A3
  have hm : ∫ x in (0:ℝ)..a, |1 - x| ^ p ≤ ∫ x in (0:ℝ)..a, |-1 - x| ^ p := by
    apply intervalIntegral.integral_mono_on ha
    · exact (K_cont hp |>.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · exact (K_cont hp |>.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    · intro x hx
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp
      rw [abs_of_nonpos (by linarith [hx.1] : -1 - x ≤ 0)]
      exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.1]⟩
  linarith

lemma L1' {p : ℝ} (hp : 0 ≤ p) (a : ℝ) :
    ∫ s in (-1:ℝ)..1, |s| ^ p ≤ ∫ s in (-1:ℝ)..1, |s - a| ^ p := by
  rcases le_total 0 a with ha | ha
  · exact L1 hp ha
  · have h := L1 hp (a := -a) (by linarith)
    have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) (fun t : ℝ => |t - -a| ^ p)
    simp only [neg_neg] at this
    have e : ∀ x : ℝ, |-x - -a| = |x - a| := by
      intro x; rw [← abs_neg]; ring_nf
    simp only [e] at this
    rw [this]; exact h

lemma M_ge {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    2 * x ^ p / (p + 1) ≤ ∫ s in (-1:ℝ)..1, |x * s - c| ^ p := by
  rcases hx.eq_or_lt with h | h
  · subst h
    rw [Real.zero_rpow hp.ne']
    simp only [mul_zero, zero_div]
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u _; positivity
  · have e : ∀ s : ℝ, |x * s - c| ^ p = x ^ p * |s - c / x| ^ p := by
      intro s
      have : |x * s - c| = x * |s - c / x| := by
        have : x * s - c = x * (s - c / x) := by field_simp
        rw [this, abs_mul, abs_of_pos h]
      rw [this, Real.mul_rpow h.le (abs_nonneg _)]
    simp only [e]
    rw [intervalIntegral.integral_const_mul]
    have := L1' hp.le (c / x)
    rw [int_abs_rpow hp] at this
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos h p
    calc 2 * x ^ p / (p + 1) = x ^ p * (2 / (p + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hxp.le

lemma M_zero {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in (-1:ℝ)..1, |x * s - 0| ^ p = 2 * x ^ p / (p + 1) := by
  have e : ∀ s : ℝ, |x * s - 0| ^ p = x ^ p * |s| ^ p := by
    intro s
    rw [sub_zero, abs_mul, abs_of_nonneg hx, Real.mul_rpow hx (abs_nonneg _)]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, int_abs_rpow hp]; ring

lemma setInt_I (φ : ℝ → ℝ) : ∫ x in I, φ x = ∫ x in (0:ℝ)..1, φ x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

lemma setInt_J (φ : ℝ → ℝ) : ∫ x in J, φ x = ∫ x in (-1:ℝ)..1, φ x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

lemma box_integral (G : Point → ℝ) (hG : Continuous G) :
    ∫ v in box, G v = ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (-1:ℝ)..1, G ((x, y), z) := by
  have hcpt : IsCompact box :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hint : IntegrableOn G box volume := hG.continuousOn.integrableOn_compact hcpt
  have h1 : ∫ v in box, G v = ∫ q in I ×ˢ I, ∫ z in J, G (q, z) :=
    setIntegral_prod (μ := (volume : Measure Pair)) (ν := (volume : Measure ℝ)) G hint
  set H : Pair → ℝ := fun q => ∫ z in (-1:ℝ)..1, G (q, z) with hH
  have hHc : Continuous H := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hG.comp (by fun_prop)
  have h2 : ∀ q, ∫ z in J, G (q, z) = H q := fun q => setInt_J (fun z => G (q, z))
  simp only [h2] at h1
  have hcpt2 : IsCompact (I ×ˢ I) := isCompact_Icc.prod isCompact_Icc
  have hint2 : IntegrableOn H (I ×ˢ I) volume := hHc.continuousOn.integrableOn_compact hcpt2
  have h3 : ∫ q in I ×ˢ I, H q = ∫ x in I, ∫ y in I, H (x, y) :=
    setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) H hint2
  rw [h1, h3, setInt_I]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  rw [setInt_I]

lemma inner_eq {p : ℝ} (hp : 0 ≤ p) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (t : ℝ) :
    ∫ z in (-1:ℝ)..1, |W ((x, y), z) - t| ^ p = ∫ s in (-1:ℝ)..1, |x * s - (t - 1)| ^ p := by
  have e : ∀ z : ℝ, |W ((x, y), z) - t| ^ p =
      (fun s : ℝ => |x * s - (t - 1)| ^ p) (psi (z + y)) := by
    intro z
    simp only
    rw [W_box x y z hx0 hx1]
    congr 2; ring
  simp only [e]
  exact shift (fun s => |x * s - (t - 1)| ^ p) ((K_cont hp).comp (by fun_prop)) y hy0 hy1

lemma W_cont : Continuous W := W_lip.continuous

lemma loss_integrand_cont {p : ℝ} (hp : 0 ≤ p) (g : Pair → ℝ) (hg : Continuous g) :
    Continuous fun v : Point => |W v - g v.1| ^ p :=
  (K_cont hp).comp (W_cont.sub (hg.comp continuous_fst))

lemma inner_cont (G : Point → ℝ) (hG : Continuous G) :
    Continuous fun q : Pair => ∫ z in (-1:ℝ)..1, G (q, z) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hG.comp (by fun_prop)

lemma outer_cont (φ : Pair → ℝ) (hφ : Continuous φ) :
    Continuous fun x : ℝ => ∫ y in (0:ℝ)..1, φ (x, y) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hφ.comp (by fun_prop)

lemma inner_ge {p : ℝ} (hp : 0 < p) (g : Pair → ℝ) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    2 * x ^ p / (p + 1) ≤ ∫ z in (-1:ℝ)..1, |W ((x, y), z) - g (x, y)| ^ p := by
  rw [inner_eq hp.le hx.1 hx.2 hy.1 hy.2]
  exact M_ge hp hx.1 _

lemma inner_exact {p : ℝ} (hp : 0 < p) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∫ z in (-1:ℝ)..1, |W ((x, y), z) - 1| ^ p = 2 * x ^ p / (p + 1) := by
  rw [inner_eq hp.le hx.1 hx.2 hy.1 hy.2, sub_self]
  exact M_zero hp hx.1

lemma h_cont {p : ℝ} (hp : 0 < p) : Continuous fun q : Pair => 2 * q.1 ^ p / (p + 1) := by
  have := Real.continuous_rpow_const hp.le
  fun_prop

lemma const_int {p : ℝ} (hp : 0 < p) :
    ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, 2 * x ^ p / (p + 1) = 2 / (p + 1) ^ 2 := by
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  rw [Real.zero_rpow (by linarith), Real.one_rpow]
  field_simp
  ring

lemma loss_lower {p : ℝ} (hp : 0 < p) (g : Pair → ℝ) (hg : Continuous g) :
    2 / (p + 1) ^ 2 ≤ ∫ v in box, |W v - g v.1| ^ p := by
  have hGc := loss_integrand_cont hp.le g hg
  rw [box_integral _ hGc, ← const_int hp]
  have hφ := inner_cont _ hGc
  have hψ := outer_cont _ hφ
  have hh := outer_cont _ (h_cont hp)
  apply intervalIntegral.integral_mono_on (by norm_num) (hh.intervalIntegrable _ _)
    (hψ.intervalIntegrable _ _)
  intro x hx
  have hf1 : Continuous fun y : ℝ => 2 * x ^ p / (p + 1) := continuous_const
  have hf2 : Continuous fun y : ℝ => ∫ z in (-1:ℝ)..1, |W ((x, y), z) - g (x, y)| ^ p :=
    hφ.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
  apply intervalIntegral.integral_mono_on (by norm_num) (hf1.intervalIntegrable _ _)
    (hf2.intervalIntegrable _ _)
  intro y hy
  exact inner_ge hp g hx hy

lemma loss_one {p : ℝ} (hp : 0 < p) :
    ∫ v in box, |W v - (fun _ : Pair => (1:ℝ)) v.1| ^ p = 2 / (p + 1) ^ 2 := by
  have hGc := loss_integrand_cont hp.le (fun _ : Pair => (1:ℝ)) continuous_const
  rw [box_integral _ hGc, ← const_int hp]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  simp only
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le (by norm_num)] at hy
  exact inner_exact hp hx hy

lemma adm_cont {E : Type*} [PseudoMetricSpace E] {g : E → ℝ} (hg : Admissible g) :
    Continuous g := by
  obtain ⟨⟨K, hK⟩, _⟩ := hg
  exact hK.continuous

lemma const_adm {E : Type*} [PseudoMetricSpace E] : Admissible (fun _ : E => (1:ℝ)) :=
  ⟨⟨0, LipschitzWith.const 1⟩, fun _ => zero_le_one⟩

lemma lower_of {p : ℝ} (hp : 0 < p) (g : Pair → ℝ) (hg : Continuous g) :
    1 / (p + 1) ^ 2 ≤ loss p W g := by
  unfold loss
  have := loss_lower hp g hg
  have e : 2 / (p + 1) ^ 2 = 2 * (1 / (p + 1) ^ 2) := by ring
  linarith

lemma one_least {p : ℝ} (hp : 0 < p) : IsLeast (oneLosses p W) (1 / (p + 1) ^ 2) := by
  constructor
  · refine ⟨fun _ => 1, const_adm, ?_⟩
    unfold loss
    rw [loss_one hp]; ring
  · rintro r ⟨g, hg, rfl⟩
    exact lower_of hp _ ((adm_cont hg).comp continuous_fst)

lemma two_least {p : ℝ} (hp : 0 < p) : IsLeast (twoLosses p W) (1 / (p + 1) ^ 2) := by
  constructor
  · refine ⟨fun _ => 1, const_adm, ?_⟩
    unfold loss
    rw [loss_one hp]; ring
  · rintro r ⟨g, hg, rfl⟩
    exact lower_of hp _ (adm_cont hg)

lemma box_meas : MeasurableSet box :=
  (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc

lemma sup_lower (g : Pair → ℝ) (hg : Continuous g) (r : ℝ)
    (h : ∀ᵐ v ∂(volume : Measure Point).restrict box, |W v - g v.1| ≤ r) : 1 ≤ r := by
  by_contra hr
  push_neg at hr
  have hae := (ae_restrict_iff' box_meas).mp h
  set Wset : Set Point := (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ×ˢ Ioo (-1:ℝ) 1 with hWset
  have hWo : IsOpen Wset := ((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo)
  have hWb : Wset ⊆ box :=
    prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self
  have key : ∀ w ∈ Wset, |W w - g w.1| ≤ r := by
    intro w hw
    by_contra hlt
    push_neg at hlt
    have hU : IsOpen ({v : Point | r < |W v - g v.1|} ∩ Wset) := by
      apply IsOpen.inter _ hWo
      exact isOpen_lt continuous_const
        (continuous_abs.comp (W_cont.sub (hg.comp continuous_fst)))
    have hpos : 0 < volume ({v : Point | r < |W v - g v.1|} ∩ Wset) :=
      hU.measure_pos volume ⟨w, hlt, hw⟩
    have hz : volume {v : Point | ¬ (v ∈ box → |W v - g v.1| ≤ r)} = 0 := ae_iff.mp hae
    have hsub : ({v : Point | r < |W v - g v.1|} ∩ Wset) ⊆
        {v : Point | ¬ (v ∈ box → |W v - g v.1| ≤ r)} := by
      rintro v ⟨hv1, hv2⟩ hcon
      exact absurd (hcon (hWb hv2)) (not_le.mpr hv1)
    exact absurd (measure_mono_null hsub hz) hpos.ne'
  set x : ℝ := (max r 0 + 1) / 2 with hx
  have hm : max r 0 < 1 := max_lt hr (by norm_num)
  have hx0 : 0 < x := by have := le_max_right r 0; rw [hx]; linarith
  have hx1 : x < 1 := by rw [hx]; linarith
  have hrx : r < x := by have := le_max_left r 0; rw [hx]; linarith
  have w1 := key ((x, 1/2), -1/2) ⟨⟨⟨hx0, hx1⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have w2 := key ((x, 1/2), 1/2) ⟨⟨⟨hx0, hx1⟩, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  rw [W_box x _ _ hx0.le hx1.le] at w1 w2
  have e1 : (-1/2 : ℝ) + 1/2 = 0 := by norm_num
  have e2 : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  rw [e1, psi0] at w1
  rw [e2, psi1] at w2
  have a1 := (abs_le.mp w1).2
  have a2 := (abs_le.mp w2).1
  linarith

lemma W_close : ∀ v ∈ box, |W v - (fun _ : ℝ => (1:ℝ)) v.1.1| ≤ 1 := by
  rintro ⟨⟨x, y⟩, z⟩ hv
  have hx : x ∈ I := hv.1.1
  simp only
  rw [W_box x y z hx.1 hx.2]
  obtain ⟨b0, b1⟩ := psi_bound (z + y)
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

theorem sonnet_473253 :
    ∃ f : Point → ℝ, Admissible f ∧ varies f ∧
    (∀ p : ℝ, 0 < p →
      IsLeast (oneLosses p f) (1/(p+1)^2) ∧ IsLeast (twoLosses p f) (1/(p+1)^2)) ∧
    (∃ h : ℝ → ℝ, Admissible h ∧ ∀ v ∈ box, |f v-h v.1.1| ≤ 1) ∧
    (∀ (g : Pair → ℝ), Admissible g → ∀ r : ℝ,
      (∀ᵐ v ∂(volume : Measure Point).restrict box, |f v-g v.1| ≤ r) → 1 ≤ r) :=
  ⟨W, W_adm, W_varies, fun p hp => ⟨one_least hp, two_least hp⟩,
    ⟨fun _ => 1, const_adm, W_close⟩,
    fun g hg r h => sup_lower g (adm_cont hg) r h⟩


end Sonnet473253

theorem OMA.solution : type_of% @OMA.S_mo_473253.main := Sonnet473253.sonnet_473253
