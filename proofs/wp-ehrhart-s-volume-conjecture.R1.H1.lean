import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1

-- Step wp-ehrhart-s-volume-conjecture.R1.H1: hypothesis H1 of reduction wp-ehrhart-s-volume-conjecture.R1
-- Credit: @SeriousRising
-- Self-contained proof of Ehrhart (1955) in dimension 2: vol K <= 9/2.

namespace OMA.Ehrhart2D

open MeasureTheory Set Filter
open scoped Pointwise

/-! ### Section 1: 1D Concave Slice Lemmas -/

lemma concave_slope_le {u v : ℝ} {L : ℝ → ℝ} (hL : ConcaveOn ℝ (Icc u v) L)
    {x c z : ℝ} (hx : x ∈ Icc u v) (hz : z ∈ Icc u v) (hxc : x < c) (hcz : c < z) :
    (L z - L c) / (z - c) ≤ (L c - L x) / (c - x) := by
  have hxz : 0 < z - x := by linarith
  have h1 : 0 ≤ (z - c) / (z - x) := div_nonneg (by linarith) hxz.le
  have h2 : 0 ≤ (c - x) / (z - x) := div_nonneg (by linarith) hxz.le
  have hsum : (z - c) / (z - x) + (c - x) / (z - x) = 1 := by
    rw [← add_div, show (z - c) + (c - x) = z - x by ring, div_self hxz.ne']
  have hcomb : ((z - c) / (z - x)) • x + ((c - x) / (z - x)) • z = c := by
    simp only [smul_eq_mul]
    field_simp [hxz.ne']
    ring
  have hconc := hL.2 hx hz h1 h2 hsum
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  have hmul : (z - c) * L x + (c - x) * L z ≤ (z - x) * L c := by
    have h' := mul_le_mul_of_nonneg_left hconc hxz.le
    have hEq : (z - x) * ((z - c) / (z - x) * L x + (c - x) / (z - x) * L z) =
        (z - c) * L x + (c - x) * L z := by
      field_simp [hxz.ne']
    linarith
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [hmul]

lemma exists_supergradient {u v c : ℝ} {L : ℝ → ℝ} (hL : ConcaveOn ℝ (Icc u v) L)
    (hc : c ∈ Ioo u v) :
    ∃ s : ℝ, ∀ y ∈ Icc u v, L y ≤ L c + s * (y - c) := by
  let S : Set ℝ := (fun z => (L z - L c) / (z - c)) '' Ioc c v
  have hne : S.Nonempty := ⟨(L v - L c) / (v - c), v, ⟨hc.2, le_rfl⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨(L c - L u) / (c - u), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact concave_slope_le hL ⟨le_rfl, hc.1.le.trans hc.2.le⟩ ⟨hc.1.le.trans hz.1.le, hz.2⟩ hc.1 hz.1
  refine ⟨sSup S, fun y hy => ?_⟩
  rcases lt_trichotomy y c with hlt | rfl | hgt
  · have hub : sSup S ≤ (L c - L y) / (c - y) := by
      apply csSup_le hne
      rintro _ ⟨z, hz, rfl⟩
      exact concave_slope_le hL hy ⟨hc.1.le.trans hz.1.le, hz.2⟩ hlt hz.1
    have hmul : sSup S * (c - y) ≤ L c - L y := by
      have := mul_le_mul_of_nonneg_right hub (by linarith : 0 ≤ c - y)
      rwa [div_mul_cancel₀ _ (by linarith : c - y ≠ 0)] at this
    linarith
  · linarith
  · have hmem : (L y - L c) / (y - c) ∈ S := ⟨y, ⟨hgt, hy.2⟩, rfl⟩
    have hle : (L y - L c) / (y - c) ≤ sSup S := le_csSup hbdd hmem
    have hmul : L y - L c ≤ sSup S * (y - c) := by
      have := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ y - c)
      rwa [div_mul_cancel₀ _ (by linarith : y - c ≠ 0)] at this
    linarith

lemma supergradient_anti {u v c₁ c₂ s₁ s₂ : ℝ} {L : ℝ → ℝ}
    (hc₁ : c₁ ∈ Icc u v) (hc₂ : c₂ ∈ Icc u v) (hlt : c₁ < c₂)
    (hs₁ : ∀ y ∈ Icc u v, L y ≤ L c₁ + s₁ * (y - c₁))
    (hs₂ : ∀ y ∈ Icc u v, L y ≤ L c₂ + s₂ * (y - c₂)) :
    s₂ ≤ s₁ := by
  have h1 := hs₁ c₂ hc₂
  have h2 := hs₂ c₁ hc₁
  nlinarith only [h1, h2, hlt]

lemma intervalIntegral_linear (u v A B : ℝ) :
    ∫ y in u..v, (A + B * y) = A * (v - u) + B * ((v ^ 2 - u ^ 2) / 2) := by
  have h1 : IntervalIntegrable (fun _ : ℝ => A) volume u v := continuous_const.intervalIntegrable u v
  have h2 : IntervalIntegrable (fun y : ℝ => B * y) volume u v :=
    (continuous_const.mul continuous_id).intervalIntegrable u v
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id]
  ring

lemma intervalIntegral_quad (u v A B C : ℝ) :
    ∫ y in u..v, (A + B * y + C * y ^ 2) =
      A * (v - u) + B * ((v ^ 2 - u ^ 2) / 2) + C * ((v ^ 3 - u ^ 3) / 3) := by
  have h1 : IntervalIntegrable (fun y : ℝ => A + B * y) volume u v :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable u v
  have h2 : IntervalIntegrable (fun y : ℝ => C * y ^ 2) volume u v :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable u v
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral_linear,
    intervalIntegral.integral_const_mul, integral_pow]
  ring

lemma hammer_1d {a b : ℝ} {L : ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : ConcaveOn ℝ (Icc (-a) b) L)
    (hnn : ∀ y ∈ Icc (-a) b, 0 ≤ L y)
    (hL0 : 0 < L 0)
    (hint : IntervalIntegrable L volume (-a) b)
    (hcen : ∫ y in (-a)..b, y * L y = 0) :
    b ≤ 2 * a := by
  have hpt : ∀ y ∈ Icc (-a) b, y * ((1 - y / b) * L 0) ≤ y * L y := by
    intro y hy
    by_cases hy0 : 0 ≤ y
    · have ht1 : 0 ≤ 1 - y / b := by
        rw [sub_nonneg, div_le_one hb]; exact hy.2
      have ht2 : 0 ≤ y / b := div_nonneg hy0 hb.le
      have hcomb : (1 - y / b) • (0 : ℝ) + (y / b) • b = y := by
        simp only [smul_eq_mul]; field_simp [hb.ne']; ring
      have hconc := hL.2 ⟨by linarith, hb.le⟩ ⟨by linarith, le_rfl⟩ ht1 ht2 (by ring)
      rw [hcomb] at hconc
      simp only [smul_eq_mul] at hconc
      have hLb : 0 ≤ L b := hnn b ⟨by linarith, le_rfl⟩
      have hle : (1 - y / b) * L 0 ≤ L y := by nlinarith only [hconc, ht2, hLb]
      exact mul_le_mul_of_nonneg_left hle hy0
    · push Not at hy0
      have hby : 0 < b - y := by linarith
      have ht1 : 0 ≤ b / (b - y) := div_nonneg hb.le hby.le
      have ht2 : 0 ≤ (-y) / (b - y) := div_nonneg (by linarith) hby.le
      have hsum : b / (b - y) + (-y) / (b - y) = 1 := by
        rw [← add_div, show b + -y = b - y by ring, div_self hby.ne']
      have hcomb : (b / (b - y)) • y + ((-y) / (b - y)) • b = 0 := by
        simp only [smul_eq_mul]; field_simp [hby.ne']; ring
      have hconc := hL.2 hy ⟨by linarith, le_rfl⟩ ht1 ht2 hsum
      rw [hcomb] at hconc
      simp only [smul_eq_mul] at hconc
      have hLb : 0 ≤ L b := hnn b ⟨by linarith, le_rfl⟩
      have h1 : b / (b - y) * L y ≤ L 0 := by nlinarith only [hconc, ht2, hLb]
      have h2 : L y ≤ (1 - y / b) * L 0 := by
        have hm := mul_le_mul_of_nonneg_left h1 hby.le
        have hEq1 : (b - y) * (b / (b - y) * L y) = b * L y := by field_simp [hby.ne']
        have hEq2 : (b - y) * L 0 = b * ((1 - y / b) * L 0) := by field_simp [hb.ne']
        nlinarith only [hm, hEq1, hEq2, hb]
      nlinarith only [h2, hy0]
  have hint_lhs : IntervalIntegrable (fun y : ℝ => y * ((1 - y / b) * L 0)) volume (-a) b := by
    have : (fun y : ℝ => y * ((1 - y / b) * L 0)) =
        fun y => 0 + L 0 * y + (-(L 0 / b)) * y ^ 2 := by ext y; ring
    rw [this]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).intervalIntegrable (-a) b
  have hint_rhs : IntervalIntegrable (fun y : ℝ => y * L y) volume (-a) b :=
    hint.continuousOn_mul continuous_id.continuousOn
  have hmono : ∫ y in (-a)..b, y * ((1 - y / b) * L 0) ≤ ∫ y in (-a)..b, y * L y :=
    intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
  rw [hcen] at hmono
  have heval : ∫ y in (-a)..b, y * ((1 - y / b) * L 0) =
      L 0 / (6 * b) * (a + b) ^ 2 * (b - 2 * a) := by
    have : (fun y : ℝ => y * ((1 - y / b) * L 0)) =
        fun y => 0 + L 0 * y + (-(L 0 / b)) * y ^ 2 := by ext y; ring
    rw [this, intervalIntegral_quad]
    field_simp [hb.ne']
    ring
  rw [heval] at hmono
  have hpos : 0 < L 0 / (6 * b) * (a + b) ^ 2 := by positivity
  by_contra hlt
  push Not at hlt
  have : 0 < L 0 / (6 * b) * (a + b) ^ 2 * (b - 2 * a) := mul_pos hpos (by linarith)
  linarith

lemma intervalIntegral_tangent_bound {u v c s : ℝ} {L : ℝ → ℝ} (huv : u ≤ v)
    (hint : IntervalIntegrable L volume u v)
    (hs : ∀ y ∈ Icc u v, L y ≤ L c + s * (y - c)) :
    ∫ y in u..v, L y ≤ L c * (v - u) + s * ((v ^ 2 - u ^ 2) / 2 - c * (v - u)) := by
  have hlin : IntervalIntegrable (fun y : ℝ => (L c - s * c) + s * y) volume u v :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable u v
  have hmono := intervalIntegral.integral_mono_on huv hint hlin (fun y hy => by
    have := hs y hy; linarith)
  rw [intervalIntegral_linear] at hmono
  linarith

lemma concave_integral_le_nine_halves {a b : ℝ} {L : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) (hsum : a + b ≤ 9 / 2)
    (hL : ConcaveOn ℝ (Icc (-a) b) L)
    (hnn : ∀ y ∈ Icc (-a) b, 0 ≤ L y)
    (hint : IntervalIntegrable L volume (-a) b)
    (hcen : ∫ y in (-a)..b, y * L y = 0)
    (hL0 : L 0 ≤ 2)
    (hLm1 : 1 < a → L (-1) ≤ 1)
    (hLp1 : 1 < b → L 1 ≤ 1) :
    ∫ y in (-a)..b, L y ≤ 9 / 2 := by
  by_cases ha1 : a ≤ 1
  · -- Case 1: a <= 1, weighted tangent at c = 0
    obtain ⟨s, hs⟩ := exists_supergradient hL (c := 0) ⟨by linarith, by linarith⟩
    have hdenom_pos : 0 < b ^ 2 - a * b + a ^ 2 := by nlinarith only [ha, hab]
    have hdenom_ne : b ^ 2 - a * b + a ^ 2 ≠ 0 := hdenom_pos.ne'
    set lam : ℝ := -(3 * (b - a)) / (2 * (b ^ 2 - a * b + a ^ 2))
    have hw_nn : ∀ y ∈ Icc (-a) b, 0 ≤ 1 + lam * y := by
      intro y hy
      have hlam_nonpos : lam ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h1 : 0 ≤ 1 + lam * b := by
        have hEq : 1 + lam * b = (2 * a - b) * (a + b) / (2 * (b ^ 2 - a * b + a ^ 2)) := by
          simp only [lam]
          rw [div_mul_eq_mul_div, one_add_div (by positivity)]
          congr 1; ring
        rw [hEq]
        exact div_nonneg (by nlinarith only [ha, hab, hb2a]) (by linarith)
      nlinarith only [h1, hlam_nonpos, hy.2]
    have hpt : ∀ y ∈ Icc (-a) b, (1 + lam * y) * L y ≤ (1 + lam * y) * (L 0 + s * y) := by
      intro y hy
      have h1 := hs y hy
      rw [sub_zero] at h1
      exact mul_le_mul_of_nonneg_left h1 (hw_nn y hy)
    have hint_lhs : IntervalIntegrable (fun y : ℝ => (1 + lam * y) * L y) volume (-a) b :=
      hint.continuousOn_mul (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    have hint_rhs : IntervalIntegrable (fun y : ℝ => (1 + lam * y) * (L 0 + s * y)) volume (-a) b := by
      have : (fun y : ℝ => (1 + lam * y) * (L 0 + s * y)) =
          fun y => L 0 + (s + lam * L 0) * y + (lam * s) * y ^ 2 := by ext y; ring
      rw [this]
      exact ((continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (continuous_pow 2))).intervalIntegrable (-a) b
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_lhs hint_rhs hpt
    have hlhs_eq : ∫ y in (-a)..b, (1 + lam * y) * L y = ∫ y in (-a)..b, L y := by
      have h1 : (fun y : ℝ => (1 + lam * y) * L y) = fun y => L y + lam * (y * L y) := by
        ext y; ring
      have hint_yL : IntervalIntegrable (fun y : ℝ => y * L y) volume (-a) b :=
        hint.continuousOn_mul continuous_id.continuousOn
      rw [h1, intervalIntegral.integral_add hint (hint_yL.const_mul lam),
        intervalIntegral.integral_const_mul, hcen, mul_zero, add_zero]
    have hrhs_eq : ∫ y in (-a)..b, (1 + lam * y) * (L 0 + s * y) =
        L 0 * ((a + b) ^ 3 / (4 * (b ^ 2 - a * b + a ^ 2))) := by
      have h1 : (fun y : ℝ => (1 + lam * y) * (L 0 + s * y)) =
          fun y => L 0 + (s + lam * L 0) * y + (lam * s) * y ^ 2 := by ext y; ring
      rw [h1, intervalIntegral_quad]
      have h2d : (2 * (b ^ 2 - a * b + a ^ 2)) ≠ 0 := by linarith
      have h4d : (4 * (b ^ 2 - a * b + a ^ 2)) ≠ 0 := by linarith
      have hlam : lam * (2 * (b ^ 2 - a * b + a ^ 2)) = -(3 * (b - a)) :=
        div_mul_cancel₀ _ h2d
      apply mul_right_cancel₀ h4d
      rw [mul_assoc (L 0), div_mul_cancel₀ _ h4d]
      linear_combination
        (L 0 * (b ^ 2 - a ^ 2) + s * (2 / 3 * (b ^ 3 + a ^ 3))) * hlam
    rw [hlhs_eq, hrhs_eq] at hmono
    have hfrac_le : (a + b) ^ 3 / (4 * (b ^ 2 - a * b + a ^ 2)) ≤ 9 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      have hid : 9 * (b ^ 2 - a * b + a ^ 2) - (a + b) ^ 3 =
          9 * (1 - a) * (b ^ 2 - a * b + a ^ 2) + (2 * a - b) ^ 3 := by ring
      have hcub : 0 ≤ (2 * a - b) ^ 3 := pow_nonneg (by linarith) 3
      have hterm : 0 ≤ 9 * (1 - a) * (b ^ 2 - a * b + a ^ 2) := by
        nlinarith only [ha1, hdenom_pos]
      linarith
    have hfrac_nn : 0 ≤ (a + b) ^ 3 / (4 * (b ^ 2 - a * b + a ^ 2)) :=
      div_nonneg (pow_nonneg (by linarith) 3) (by linarith)
    have hL0_nn : 0 ≤ L 0 := hnn 0 ⟨by linarith, by linarith⟩
    calc ∫ y in (-a)..b, L y
        ≤ L 0 * ((a + b) ^ 3 / (4 * (b ^ 2 - a * b + a ^ 2))) := hmono
      _ ≤ 2 * (9 / 4) := mul_le_mul hL0 hfrac_le hfrac_nn (by norm_num)
      _ = 9 / 2 := by norm_num
  · push Not at ha1
    have hb1 : 1 < b := lt_of_lt_of_le ha1 hab
    have hLm := hLm1 ha1
    have hLp := hLp1 hb1
    by_cases h4 : 4 ≤ a + b
    · -- Case 2: 1 < a <= b <= 2a and 4 <= a + b <= 9/2
      obtain ⟨s1, hs1⟩ := exists_supergradient hL (c := -1) ⟨by linarith, by linarith⟩
      obtain ⟨s2, hs2⟩ := exists_supergradient hL (c := 1) ⟨by linarith, by linarith⟩
      have hs_anti : s2 ≤ s1 :=
        supergradient_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by norm_num) hs1 hs2
      set t : ℝ := ((a - 1) ^ 2 - (b - 1) ^ 2) / 4
      have hba : b - a ≤ 2 := by nlinarith only [ha1, hab, hb2a, hsum]
      have hta : -a ≤ t := by simp only [t]; nlinarith only [ha1, hab, hba]
      have htb : t ≤ b := by simp only [t]; nlinarith only [ha1, hab, hba]
      have hint1 : IntervalIntegrable L volume (-a) t :=
        hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hta htb))
      have hint2 : IntervalIntegrable L volume t b :=
        hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hta htb) right_mem_uIcc)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hbnd1 := intervalIntegral_tangent_bound hta hint1 (fun y hy => hs1 y ⟨hy.1, hy.2.trans htb⟩)
      have hbnd2 := intervalIntegral_tangent_bound htb hint2 (fun y hy => hs2 y ⟨hta.trans hy.1, hy.2⟩)
      set I1 : ℝ := (t ^ 2 - (-a) ^ 2) / 2 - (-1) * (t - (-a))
      set I2 : ℝ := (b ^ 2 - t ^ 2) / 2 - 1 * (b - t)
      have hI1_le : I1 ≤ 0 := by
        have hEq : I1 = ((t + 1) ^ 2 - (a - 1) ^ 2) / 2 := by simp only [I1]; ring
        rw [hEq]
        have h1 : t + 1 ≤ a - 1 := by simp only [t]; nlinarith only [ha1, hab, h4]
        have h2 : -(a - 1) ≤ t + 1 := by linarith
        nlinarith only [h1, h2]
      have hI12 : I1 + I2 = 0 := by simp only [I1, I2, t]; ring
      have hs_comb : s1 * I1 + s2 * I2 ≤ 0 := by
        have hEq : s1 * I1 + s2 * I2 = (s1 - s2) * I1 := by linear_combination s2 * hI12
        rw [hEq]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hI1_le
      have ht_len1 : 0 ≤ t - (-a) := by linarith
      have ht_len2 : 0 ≤ b - t := by linarith
      calc ∫ y in (-a)..b, L y
          = (∫ y in (-a)..t, L y) + ∫ y in t..b, L y := hsplit
        _ ≤ L (-1) * (t - (-a)) + L 1 * (b - t) := by linarith only [hbnd1, hbnd2, hs_comb]
        _ ≤ 1 * (t - (-a)) + 1 * (b - t) := by
            have := mul_le_mul_of_nonneg_right hLm ht_len1
            have := mul_le_mul_of_nonneg_right hLp ht_len2
            linarith
        _ = a + b := by ring
        _ ≤ 9 / 2 := hsum
    · -- Case 3: 1 < a <= b <= 2a and a + b < 4
      push Not at h4
      obtain ⟨s1, hs1⟩ := exists_supergradient hL (c := -1) ⟨by linarith, by linarith⟩
      obtain ⟨s0, hs0⟩ := exists_supergradient hL (c := 0) ⟨by linarith, by linarith⟩
      obtain ⟨s2, hs2⟩ := exists_supergradient hL (c := 1) ⟨by linarith, by linarith⟩
      have hs0_ge : L 1 - L 0 ≤ s0 := by
        have := hs0 1 ⟨by linarith, by linarith⟩
        linarith
      have h1 : -a ≤ a - 2 := by linarith
      have h2 : a - 2 ≤ 2 - b := by linarith
      have h3 : 2 - b ≤ b := by linarith
      have hint1 : IntervalIntegrable L volume (-a) (a - 2) :=
        hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le h1 (h2.trans h3)))
      have hint2 : IntervalIntegrable L volume (a - 2) (2 - b) :=
        hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le h1 (h2.trans h3))
          (mem_uIcc_of_le (h1.trans h2) h3))
      have hint3 : IntervalIntegrable L volume (2 - b) b :=
        hint.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (h1.trans h2) h3) right_mem_uIcc)
      have hint12 : IntervalIntegrable L volume (-a) (2 - b) :=
        hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le (h1.trans h2) h3))
      have hsplit : ∫ y in (-a)..b, L y =
          (∫ y in (-a)..(a - 2), L y) + (∫ y in (a - 2)..(2 - b), L y) + ∫ y in (2 - b)..b, L y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint12 hint3,
          ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hbnd1 := intervalIntegral_tangent_bound h1 hint1
        (fun y hy => hs1 y ⟨hy.1, hy.2.trans (h2.trans h3)⟩)
      have hbnd2 := intervalIntegral_tangent_bound h2 hint2
        (fun y hy => hs0 y ⟨h1.trans hy.1, hy.2.trans h3⟩)
      have hbnd3 := intervalIntegral_tangent_bound h3 hint3
        (fun y hy => hs2 y ⟨(h1.trans h2).trans hy.1, hy.2⟩)
      have hmid1 : ((a - 2) ^ 2 - (-a) ^ 2) / 2 - (-1) * ((a - 2) - (-a)) = 0 := by ring
      have hmid3 : (b ^ 2 - (2 - b) ^ 2) / 2 - 1 * (b - (2 - b)) = 0 := by ring
      have hmid2 : ((2 - b) ^ 2 - (a - 2) ^ 2) / 2 - 0 * ((2 - b) - (a - 2)) =
          (4 - a - b) * (a - b) / 2 := by ring
      rw [hmid1, mul_zero, add_zero] at hbnd1
      rw [hmid3, mul_zero, add_zero] at hbnd3
      rw [hmid2] at hbnd2
      have hmid2_np : (4 - a - b) * (a - b) / 2 ≤ 0 := by nlinarith only [h4, hab]
      have hterm0 : s0 * ((4 - a - b) * (a - b) / 2) ≤ (L 1 - L 0) * ((4 - a - b) * (a - b) / 2) :=
        mul_le_mul_of_nonpos_right hs0_ge hmid2_np
      have hc1_nn : 0 ≤ 2 * (b - 1) + (4 - a - b) * (a - b) / 2 := by
        have hba_lt : b - a < b - 1 := by linarith
        have h4_lt : 4 - a - b < 2 := by linarith
        nlinarith only [ha1, hb1, hab, h4, hba_lt, h4_lt]
      have hc0_nn : 0 ≤ (4 - a - b) * (1 + (b - a) / 2) := by nlinarith only [h4, hab]
      have hcm_nn : 0 ≤ 2 * (a - 1) := by linarith
      have hcomb : L (-1) * ((a - 2) - (-a)) +
          (L 0 * ((2 - b) - (a - 2)) + (L 1 - L 0) * ((4 - a - b) * (a - b) / 2)) +
          L 1 * (b - (2 - b)) =
          L (-1) * (2 * (a - 1)) + L 0 * ((4 - a - b) * (1 + (b - a) / 2)) +
          L 1 * (2 * (b - 1) + (4 - a - b) * (a - b) / 2) := by ring
      have hfinal : 1 * (2 * (a - 1)) + 2 * ((4 - a - b) * (1 + (b - a) / 2)) +
          1 * (2 * (b - 1) + (4 - a - b) * (a - b) / 2) ≤ 9 / 2 := by
        have hEq : 1 * (2 * (a - 1)) + 2 * ((4 - a - b) * (1 + (b - a) / 2)) +
            1 * (2 * (b - 1) + (4 - a - b) * (a - b) / 2) =
            4 + (4 - a - b) * (b - a) / 2 := by ring
        rw [hEq]
        have hx : 4 - a - b ≤ 2 - (b - a) := by linarith
        nlinarith only [hx, hab, sq_nonneg (b - a - 1)]
      have hmulm := mul_le_mul_of_nonneg_right hLm hcm_nn
      have hmul0 := mul_le_mul_of_nonneg_right hL0 hc0_nn
      have hmulp := mul_le_mul_of_nonneg_right hLp hc1_nn
      linarith only [hsplit, hbnd1, hbnd2, hbnd3, hterm0, hcomb, hfinal, hmulm, hmul0, hmulp]

/-! ### Section 2: 2D Slice Representation on `ℝ × ℝ` -/

def Z2 : Set (ℝ × ℝ) := {p | (∃ m : ℤ, p.1 = m) ∧ (∃ n : ℤ, p.2 = n)}

def slice (K : Set (ℝ × ℝ)) (y : ℝ) : Set ℝ := {x : ℝ | (x, y) ∈ K}

noncomputable def sliceLen (K : Set (ℝ × ℝ)) (y : ℝ) : ℝ := (volume (slice K y)).toReal

lemma convex_interior_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hconv : Convex ℝ K) {p q : E} (hp : p ∈ K) (hq : q ∈ interior K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • p + t • q ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq ⊢
  obtain ⟨r, hr, hball⟩ := hq
  refine ⟨t * r, mul_pos ht0 hr, fun z hz => ?_⟩
  have hdist : dist (q + t⁻¹ • (z - ((1 - t) • p + t • q))) q < r := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    rw [inv_mul_lt_iff₀ ht0]
    exact hz
  have hmem : q + t⁻¹ • (z - ((1 - t) • p + t • q)) ∈ K := hball (Metric.mem_ball.mpr hdist)
  have hEq : z = (1 - t) • p + t • (q + t⁻¹ • (z - ((1 - t) • p + t • q))) := by
    rw [smul_add, smul_inv_smul₀ ht0.ne']
    abel
  rw [hEq]
  exact hconv hp hmem (by linarith) ht0.le (by ring)

lemma compact_convex_eq_Icc {A : Set ℝ} (hconv : Convex ℝ A) (hcomp : IsCompact A)
    (hne : A.Nonempty) :
    A = Icc (sInf A) (sSup A) := by
  ext x
  constructor
  · intro hx
    exact ⟨csInf_le hcomp.bddBelow hx, le_csSup hcomp.bddAbove hx⟩
  · intro hx
    exact hconv.ordConnected.out (hcomp.sInf_mem hne) (hcomp.sSup_mem hne) hx

lemma slice_props {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) :
    let a := -sInf (Prod.snd '' K)
    let b := sSup (Prod.snd '' K)
    0 < a ∧ 0 < b ∧ (∀ p ∈ K, p.2 ∈ Icc (-a) b) ∧
    (∀ y ∈ Icc (-a) b, (slice K y).Nonempty ∧ IsCompact (slice K y) ∧ Convex ℝ (slice K y)) ∧
    0 < sliceLen K 0 ∧ ConcaveOn ℝ (Icc (-a) b) (sliceLen K) := by
  intro a b
  have hneK : K.Nonempty := ⟨0, interior_subset h0⟩
  have hcomp_snd : IsCompact (Prod.snd '' K) := hcomp.image continuous_snd
  have hne_snd : (Prod.snd '' K).Nonempty := hneK.image Prod.snd
  have hball_ex : ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : ℝ × ℝ) δ ⊆ K :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨δ, hδ, hball⟩ := hball_ex
  have hmem_neg : (0, -(δ / 2)) ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    simp [abs_of_pos hδ]
    linarith
  have hmem_pos : (0, δ / 2) ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    simp [abs_of_pos hδ]
    linarith
  have ha : 0 < a := by
    have hle : sInf (Prod.snd '' K) ≤ -(δ / 2) := csInf_le hcomp_snd.bddBelow ⟨_, hmem_neg, rfl⟩
    simp only [a]; linarith
  have hb : 0 < b := by
    have hle : δ / 2 ≤ sSup (Prod.snd '' K) := le_csSup hcomp_snd.bddAbove ⟨_, hmem_pos, rfl⟩
    simp only [b]; linarith
  have hmem_Icc : ∀ p ∈ K, p.2 ∈ Icc (-a) b := by
    intro p hp
    refine ⟨?_, le_csSup hcomp_snd.bddAbove ⟨p, hp, rfl⟩⟩
    have := csInf_le hcomp_snd.bddBelow ⟨p, hp, rfl⟩
    simp only [a]; linarith
  obtain ⟨p_lo, hp_lo, hplo_y⟩ := hcomp_snd.sInf_mem hne_snd
  obtain ⟨p_hi, hp_hi, hphi_y⟩ := hcomp_snd.sSup_mem hne_snd
  have hslice_all : ∀ y ∈ Icc (-a) b,
      (slice K y).Nonempty ∧ IsCompact (slice K y) ∧ Convex ℝ (slice K y) := by
    intro y hy
    have hne_y : (slice K y).Nonempty := by
      have hab : 0 < b - (-a) := by linarith
      set t : ℝ := (y - (-a)) / (b - (-a))
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hy.1]) hab.le
      have ht1 : t ≤ 1 := (div_le_one hab).mpr (by linarith [hy.2])
      have hcomb := hconv hp_lo hp_hi (by linarith : 0 ≤ 1 - t) ht0 (by ring)
      refine ⟨(1 - t) * p_lo.1 + t * p_hi.1, ?_⟩
      change ((1 - t) * p_lo.1 + t * p_hi.1, y) ∈ K
      have hEq : ((1 - t) * p_lo.1 + t * p_hi.1, y) = (1 - t) • p_lo + t • p_hi := by
        ext
        · simp [smul_eq_mul]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hplo_y, hphi_y]
          simp only [t, a, b]
          have hne' : sSup (Prod.snd '' K) - sInf (Prod.snd '' K) ≠ 0 := by
            simp only [a, b] at hab; linarith
          field_simp [hne']
          ring
      rw [hEq]
      exact hcomb
    have hcomp_y : IsCompact (slice K y) := by
      have hclosed : IsClosed (slice K y) :=
        hcomp.isClosed.preimage (continuous_id.prodMk continuous_const)
      have hsub : slice K y ⊆ Prod.fst '' K := fun x hx => ⟨(x, y), hx, rfl⟩
      exact (hcomp.image continuous_fst).of_isClosed_subset hclosed hsub
    have hconv_y : Convex ℝ (slice K y) := by
      intro x₁ hx₁ x₂ hx₂ t₁ t₂ ht₁ ht₂ hsum
      have h := hconv hx₁ hx₂ ht₁ ht₂ hsum
      have hEq : (t₁ • x₁ + t₂ • x₂, y) = t₁ • (x₁, y) + t₂ • (x₂, y) := by
        ext
        · simp [smul_eq_mul]
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          linear_combination -y * hsum
      change (t₁ • x₁ + t₂ • x₂, y) ∈ K
      rw [hEq]
      exact h
    exact ⟨hne_y, hcomp_y, hconv_y⟩
  have hlen_eq : ∀ y ∈ Icc (-a) b, sliceLen K y = sSup (slice K y) - sInf (slice K y) := by
    intro y hy
    obtain ⟨hne_y, hcomp_y, hconv_y⟩ := hslice_all y hy
    have hEq := compact_convex_eq_Icc hconv_y hcomp_y hne_y
    have hle : sInf (slice K y) ≤ sSup (slice K y) := by
      obtain ⟨x0, hx0⟩ := hne_y
      exact (csInf_le hcomp_y.bddBelow hx0).trans (le_csSup hcomp_y.bddAbove hx0)
    have hvol : volume (slice K y) = ENNReal.ofReal (sSup (slice K y) - sInf (slice K y)) :=
      (congrArg volume hEq).trans Real.volume_Icc
    rw [sliceLen, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hL0 : 0 < sliceLen K 0 := by
    have hsub : Icc (-(δ / 2)) (δ / 2) ⊆ slice K 0 := by
      intro x hx
      apply hball
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_zero, sup_eq_left.mpr (abs_nonneg x), abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hmono : volume (Icc (-(δ / 2)) (δ / 2)) ≤ volume (slice K 0) := measure_mono hsub
    have hfin : volume (slice K 0) ≠ ⊤ := (hslice_all 0 ⟨by linarith, by linarith⟩).2.1.measure_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hmono
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hto
    simp only [sliceLen]
    linarith
  have hconc : ConcaveOn ℝ (Icc (-a) b) (sliceLen K) := by
    refine ⟨convex_Icc (-a) b, fun y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ hsum => ?_⟩
    have hy : t₁ • y₁ + t₂ • y₂ ∈ Icc (-a) b := (convex_Icc (-a) b) hy₁ hy₂ ht₁ ht₂ hsum
    obtain ⟨hne₁, hcomp₁, _⟩ := hslice_all y₁ hy₁
    obtain ⟨hne₂, hcomp₂, _⟩ := hslice_all y₂ hy₂
    obtain ⟨_, hcomp_y, _⟩ := hslice_all _ hy
    have hl₁ : (sInf (slice K y₁), y₁) ∈ K := hcomp₁.sInf_mem hne₁
    have hr₁ : (sSup (slice K y₁), y₁) ∈ K := hcomp₁.sSup_mem hne₁
    have hl₂ : (sInf (slice K y₂), y₂) ∈ K := hcomp₂.sInf_mem hne₂
    have hr₂ : (sSup (slice K y₂), y₂) ∈ K := hcomp₂.sSup_mem hne₂
    have hl_mem : t₁ * sInf (slice K y₁) + t₂ * sInf (slice K y₂) ∈ slice K (t₁ • y₁ + t₂ • y₂) := by
      exact hconv hl₁ hl₂ ht₁ ht₂ hsum
    have hr_mem : t₁ * sSup (slice K y₁) + t₂ * sSup (slice K y₂) ∈ slice K (t₁ • y₁ + t₂ • y₂) := by
      exact hconv hr₁ hr₂ ht₁ ht₂ hsum
    have hinf_le : sInf (slice K (t₁ • y₁ + t₂ • y₂)) ≤
        t₁ * sInf (slice K y₁) + t₂ * sInf (slice K y₂) := csInf_le hcomp_y.bddBelow hl_mem
    have hle_sup : t₁ * sSup (slice K y₁) + t₂ * sSup (slice K y₂) ≤
        sSup (slice K (t₁ • y₁ + t₂ • y₂)) := le_csSup hcomp_y.bddAbove hr_mem
    rw [hlen_eq y₁ hy₁, hlen_eq y₂ hy₂, hlen_eq _ hy]
    simp only [smul_eq_mul] at hinf_le hle_sup ⊢
    linarith
  exact ⟨ha, hb, hmem_Icc, hslice_all, hL0, hconc⟩

lemma sliceLen_zero_outside {K : Set (ℝ × ℝ)} {a b y : ℝ}
    (hmem : ∀ p ∈ K, p.2 ∈ Icc (-a) b) (hy : y ∉ Icc (-a) b) :
    sliceLen K y = 0 := by
  have hemp : slice K y = ∅ := by
    ext x
    simp only [slice, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro hx
    exact hy (hmem (x, y) hx)
  simp [sliceLen, hemp]

lemma sliceLen_fubini {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) :
    let a := -sInf (Prod.snd '' K)
    let b := sSup (Prod.snd '' K)
    IntervalIntegrable (sliceLen K) volume (-a) b ∧
    (volume K).toReal = ∫ y in (-a)..b, sliceLen K y ∧
    ∫ p in K, p.2 = ∫ y in (-a)..b, y * sliceLen K y := by
  intro a b
  obtain ⟨ha, hb, hmem_Icc, _, _, _⟩ := slice_props hconv hcomp h0
  have hmeasK : MeasurableSet K := hcomp.measurableSet
  have hfinK : volume K ≠ ⊤ := hcomp.measure_lt_top.ne
  -- Indicator of 1 on K
  have hint1 : Integrable (K.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hmeasK).mpr (integrableOn_const hfinK)
  have hvol_eq : (volume K).toReal = ∫ p : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ)) p := by
    rw [integral_indicator_const (1 : ℝ) hmeasK, smul_eq_mul, mul_one]
    rfl
  have hprod1 : ∫ p : ℝ × ℝ, K.indicator (fun _ => (1 : ℝ)) p =
      ∫ y : ℝ, ∫ x : ℝ, K.indicator (fun _ => (1 : ℝ)) (x, y) := by
    simpa [Measure.volume_eq_prod] using integral_prod_symm _ hint1
  have hinner1 : ∀ y : ℝ, ∫ x : ℝ, K.indicator (fun _ => (1 : ℝ)) (x, y) = sliceLen K y := by
    intro y
    have hmeas_y : MeasurableSet (slice K y) :=
      hmeasK.preimage (measurable_id.prodMk measurable_const)
    have hEq : (fun x : ℝ => K.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (slice K y).indicator (fun _ => (1 : ℝ)) := by
      ext x
      by_cases h : (x, y) ∈ K <;> simp [Set.indicator, slice, h]
    rw [hEq, integral_indicator_const (1 : ℝ) hmeas_y, smul_eq_mul, mul_one]
    rfl
  have hint_slice : Integrable (sliceLen K) volume := by
    have h := hint1.integral_prod_right
    have hEq : (fun y => ∫ x, K.indicator (fun _ => (1 : ℝ)) (x, y)) = sliceLen K :=
      funext hinner1
    rwa [hEq] at h
  have hinterval_eq : ∀ f : ℝ → ℝ, (∀ y, y ∉ Icc (-a) b → f y = 0) →
      ∫ y : ℝ, f y = ∫ y in (-a)..b, f y := by
    intro f hf
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ b),
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    ext y
    by_cases hy : y ∈ Icc (-a) b
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy, hf y hy]
  have hvol_final : (volume K).toReal = ∫ y in (-a)..b, sliceLen K y := by
    rw [hvol_eq, hprod1]
    simp_rw [hinner1]
    exact hinterval_eq (sliceLen K) (fun y hy => sliceLen_zero_outside hmem_Icc hy)
  -- Indicator of p.2 on K
  have hint2 : Integrable (K.indicator (fun p : ℝ × ℝ => p.2)) volume :=
    (integrable_indicator_iff hmeasK).mpr (continuous_snd.continuousOn.integrableOn_compact hcomp)
  have hcen_eq : ∫ p in K, p.2 = ∫ p : ℝ × ℝ, K.indicator (fun p => p.2) p :=
    (integral_indicator hmeasK).symm
  have hprod2 : ∫ p : ℝ × ℝ, K.indicator (fun p => p.2) p =
      ∫ y : ℝ, ∫ x : ℝ, K.indicator (fun p => p.2) (x, y) := by
    simpa [Measure.volume_eq_prod] using integral_prod_symm _ hint2
  have hinner2 : ∀ y : ℝ, ∫ x : ℝ, K.indicator (fun p => p.2) (x, y) = y * sliceLen K y := by
    intro y
    have hmeas_y : MeasurableSet (slice K y) :=
      hmeasK.preimage (measurable_id.prodMk measurable_const)
    have hEq : (fun x : ℝ => K.indicator (fun p => p.2) (x, y)) =
        (slice K y).indicator (fun _ => y) := by
      ext x
      by_cases h : (x, y) ∈ K <;> simp [Set.indicator, slice, h]
    rw [hEq, integral_indicator_const y hmeas_y, smul_eq_mul, mul_comm]
    rfl
  have hcen_final : ∫ p in K, p.2 = ∫ y in (-a)..b, y * sliceLen K y := by
    rw [hcen_eq, hprod2]
    simp_rw [hinner2]
    exact hinterval_eq (fun y => y * sliceLen K y) (fun y hy => by
      rw [sliceLen_zero_outside hmem_Icc hy, mul_zero])
  exact ⟨hint_slice.intervalIntegrable, hvol_final, hcen_final⟩

lemma sliceLen_zero_le_two {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hlatt : interior K ∩ Z2 = {0}) :
    sliceLen K 0 ≤ 2 := by
  have hsub : slice K 0 ⊆ Icc (-1 : ℝ) 1 := by
    intro x hx
    constructor
    · by_contra hlt
      push Not at hlt
      have hxpos : 0 < -x := by linarith
      have hxne : x ≠ 0 := by linarith
      set t : ℝ := 1 - 1 / (-x)
      have ht0 : 0 < t := by
        simp only [t, sub_pos, div_lt_one hxpos]; linarith
      have ht1 : t ≤ 1 := by
        simp only [t]; linarith [div_pos one_pos hxpos]
      have hmem := convex_interior_combo hconv hx h0 ht0 ht1
      have hEq : (1 - t) • (x, (0 : ℝ)) + t • (0 : ℝ × ℝ) = (-1, 0) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul, mul_zero, add_zero, t]
          field_simp [hxne]
          ring
        · simp
      rw [hEq] at hmem
      have hZ : ((-1 : ℝ), (0 : ℝ)) ∈ Z2 := ⟨⟨-1, by norm_num⟩, ⟨0, by norm_num⟩⟩
      have h0eq : ((-1 : ℝ), (0 : ℝ)) = 0 := by
        have : ((-1 : ℝ), (0 : ℝ)) ∈ ({0} : Set (ℝ × ℝ)) := hlatt ▸ ⟨hmem, hZ⟩
        exact this
      have := congrArg Prod.fst h0eq
      norm_num at this
    · by_contra hlt
      push Not at hlt
      have hxpos : 0 < x := by linarith
      set t : ℝ := 1 - 1 / x
      have ht0 : 0 < t := by
        simp only [t, sub_pos, div_lt_one hxpos]; linarith
      have ht1 : t ≤ 1 := by
        simp only [t]; linarith [div_pos one_pos hxpos]
      have hmem := convex_interior_combo hconv hx h0 ht0 ht1
      have hEq : (1 - t) • (x, (0 : ℝ)) + t • (0 : ℝ × ℝ) = (1, 0) := by
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_eq_mul, mul_zero, add_zero, t]
          field_simp [hxpos.ne']
          ring
        · simp
      rw [hEq] at hmem
      have hZ : ((1 : ℝ), (0 : ℝ)) ∈ Z2 := ⟨⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
      have h0eq : ((1 : ℝ), (0 : ℝ)) = 0 := by
        have : ((1 : ℝ), (0 : ℝ)) ∈ ({0} : Set (ℝ × ℝ)) := hlatt ▸ ⟨hmem, hZ⟩
        exact this
      have := congrArg Prod.fst h0eq
      norm_num at this
  have hmono : volume (slice K 0) ≤ volume (Icc (-1 : ℝ) 1) := measure_mono hsub
  have hto := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) hmono
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hto
  simp only [sliceLen]
  linarith

lemma sliceLen_int_le_one {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hlatt : interior K ∩ Z2 = {0})
    {k : ℤ} (hk0 : k ≠ 0)
    (hk_lo : -(-sInf (Prod.snd '' K)) < (k : ℝ))
    (hk_hi : (k : ℝ) < sSup (Prod.snd '' K)) :
    sliceLen K (k : ℝ) ≤ 1 := by
  set a := -sInf (Prod.snd '' K)
  set b := sSup (Prod.snd '' K)
  obtain ⟨ha, hb, _, hslice_all, _, _⟩ := slice_props hconv hcomp h0
  have ha' : 0 < a := ha
  have hb' : 0 < b := hb
  obtain ⟨hne_k, hcomp_k, hconv_k⟩ := hslice_all (k : ℝ) ⟨hk_lo.le, hk_hi.le⟩
  have hEq := compact_convex_eq_Icc hconv_k hcomp_k hne_k
  set l := sInf (slice K (k : ℝ))
  set r := sSup (slice K (k : ℝ))
  have hlr : l ≤ r := by
    obtain ⟨x0, hx0⟩ := hne_k
    exact (csInf_le hcomp_k.bddBelow hx0).trans (le_csSup hcomp_k.bddAbove hx0)
  have hlen : sliceLen K (k : ℝ) = r - l := by
    simp only [sliceLen, hEq, Real.volume_Icc]
    exact ENNReal.toReal_ofReal (by linarith)
  rw [hlen]
  by_contra hgt
  push Not at hgt
  -- First obtain a point q in interior K with q.2 = k
  have hq_ex : ∃ q ∈ interior K, q.2 = (k : ℝ) := by
    have hcomp_snd : IsCompact (Prod.snd '' K) := hcomp.image continuous_snd
    have hne_snd : (Prod.snd '' K).Nonempty := ⟨0, ⟨0, interior_subset h0, rfl⟩⟩
    obtain ⟨p_lo, hp_lo, hplo_y⟩ := hcomp_snd.sInf_mem hne_snd
    obtain ⟨p_hi, hp_hi, hphi_y⟩ := hcomp_snd.sSup_mem hne_snd
    by_cases hkpos : (0 : ℝ) < k
    · set s : ℝ := 1 - (k : ℝ) / b
      have hs0 : 0 < s := by
        simp only [s]; rw [sub_pos, div_lt_one hb']; exact hk_hi
      have hs1 : s ≤ 1 := by
        simp only [s]; linarith [div_pos hkpos hb']
      refine ⟨(1 - s) • p_hi + s • (0 : ℝ × ℝ), convex_interior_combo hconv hp_hi h0 hs0 hs1, ?_⟩
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero,
        hphi_y, s]
      have hphi_b : sSup (Prod.snd '' K) = b := rfl
      rw [hphi_b]
      field_simp [hb'.ne']
      ring
    · have hkneg : (k : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) (by exact_mod_cast hk0)
      set s : ℝ := 1 - (-(k : ℝ)) / a
      have hs0 : 0 < s := by
        simp only [s]; rw [sub_pos, div_lt_one ha']; linarith [hk_lo]
      have hs1 : s ≤ 1 := by
        simp only [s]; linarith [div_pos (by linarith : 0 < -(k : ℝ)) ha']
      refine ⟨(1 - s) • p_lo + s • (0 : ℝ × ℝ), convex_interior_combo hconv hp_lo h0 hs0 hs1, ?_⟩
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_zero, add_zero,
        hplo_y, s]
      have hplo_a : sInf (Prod.snd '' K) = -a := by simp [a]
      rw [hplo_a]
      field_simp [ha'.ne']
      ring
  obtain ⟨q, hq_int, hq_y⟩ := hq_ex
  have hl_mem : (l, (k : ℝ)) ∈ K := hcomp_k.sInf_mem hne_k
  have hr_mem : (r, (k : ℝ)) ∈ K := hcomp_k.sSup_mem hne_k
  set t : ℝ := (r - l - 1) / (2 * (r - l))
  have hrl_pos : 0 < r - l := by linarith
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu_int := convex_interior_combo hconv hl_mem hq_int ht0 ht1
  have hv_int := convex_interior_combo hconv hr_mem hq_int ht0 ht1
  set u := ((1 - t) • (l, (k : ℝ)) + t • q).1
  set v := ((1 - t) • (r, (k : ℝ)) + t • q).1
  have huv : 1 < v - u := by
    have hEq : v - u = (1 - t) * (r - l) := by
      simp only [u, v, Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    rw [hEq]
    simp only [t]
    have : (1 - (r - l - 1) / (2 * (r - l))) * (r - l) = (r - l + 1) / 2 := by
      field_simp [hrl_pos.ne']; ring
    linarith
  set m : ℤ := ⌊u⌋ + 1
  have hum : u < (m : ℝ) := by simp only [m, Int.cast_add, Int.cast_one]; exact Int.lt_floor_add_one u
  have hmv : (m : ℝ) < v := by
    have hfl : (⌊u⌋ : ℝ) ≤ u := Int.floor_le u
    simp only [m, Int.cast_add, Int.cast_one]
    linarith
  have hmk_int : ((m : ℝ), (k : ℝ)) ∈ interior K := by
    have hvu_pos : 0 < v - u := by linarith
    set α : ℝ := ((m : ℝ) - u) / (v - u)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) hvu_pos.le
    have hα1 : α ≤ 1 := (div_le_one hvu_pos).mpr (by linarith)
    have hcomb := hconv.interior hu_int hv_int (by linarith : 0 ≤ 1 - α) hα0 (by ring)
    have hEq : ((m : ℝ), (k : ℝ)) =
        (1 - α) • ((1 - t) • (l, (k : ℝ)) + t • q) + α • ((1 - t) • (r, (k : ℝ)) + t • q) := by
      ext
      · change (m : ℝ) = (1 - α) * u + α * v
        simp only [α]; field_simp [hvu_pos.ne']; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq_y]; ring
    rw [hEq]
    exact hcomb
  have hmk_Z : ((m : ℝ), (k : ℝ)) ∈ Z2 := ⟨⟨m, rfl⟩, ⟨k, rfl⟩⟩
  have h0eq : ((m : ℝ), (k : ℝ)) = 0 := by
    have : ((m : ℝ), (k : ℝ)) ∈ ({0} : Set (ℝ × ℝ)) := hlatt ▸ ⟨hmk_int, hmk_Z⟩
    exact this
  have hk_zero : (k : ℝ) = 0 := congrArg Prod.snd h0eq
  exact hk0 (by exact_mod_cast hk_zero)

/-! ### Section 3: Unimodular Linear Maps and Hammer's 1:2 Inclusion -/

def linEquiv2 (a b c d : ℝ) (hdet : a * d - b * c = 1) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  invFun p := (d * p.1 - b * p.2, -c * p.1 + a * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    ext
    · change d * (a * p.1 + b * p.2) - b * (c * p.1 + d * p.2) = p.1
      linear_combination p.1 * hdet
    · change -c * (a * p.1 + b * p.2) + a * (c * p.1 + d * p.2) = p.2
      linear_combination p.2 * hdet
  right_inv p := by
    ext
    · change a * (d * p.1 - b * p.2) + b * (-c * p.1 + a * p.2) = p.1
      linear_combination p.1 * hdet
    · change c * (d * p.1 - b * p.2) + d * (-c * p.1 + a * p.2) = p.2
      linear_combination p.2 * hdet

lemma det_linEquiv2 (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    LinearMap.det (linEquiv2 a b c d hdet : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  let B := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, linEquiv2, LinearMap.coe_mk, AddHom.coe_mk]
  have hB0 : B 0 = (1, 0) := Module.Basis.finTwoProd_zero ℝ
  have hB1 : B 1 = (0, 1) := Module.Basis.finTwoProd_one ℝ
  change (B.repr (a * (B 0).1 + b * (B 0).2, c * (B 0).1 + d * (B 0).2)) 0 *
      (B.repr (a * (B 1).1 + b * (B 1).2, c * (B 1).1 + d * (B 1).2)) 1 -
      (B.repr (a * (B 1).1 + b * (B 1).2, c * (B 1).1 + d * (B 1).2)) 0 *
      (B.repr (a * (B 0).1 + b * (B 0).2, c * (B 0).1 + d * (B 0).2)) 1 = 1
  rw [hB0, hB1]
  have h00 : B.repr (a * 1 + b * 0, c * 1 + d * 0) 0 = a := by simp [B]
  have h10 : B.repr (a * 1 + b * 0, c * 1 + d * 0) 1 = c := by simp [B]
  have h01 : B.repr (a * 0 + b * 1, c * 0 + d * 1) 0 = b := by simp [B]
  have h11 : B.repr (a * 0 + b * 1, c * 0 + d * 1) 1 = d := by simp [B]
  rw [h00, h10, h01, h11]
  exact hdet

lemma measurePreserving_linEquiv2 (a b c d : ℝ) (hdet : a * d - b * c = 1) :
    MeasurePreserving (linEquiv2 a b c d hdet) volume volume := by
  let e := (linEquiv2 a b c d hdet).toContinuousLinearEquiv
  have hm : Measurable (linEquiv2 a b c d hdet) := e.continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  have hdet_symm : LinearMap.det (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    have hmul := LinearMap.det_comp (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    have hcomp : (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = LinearMap.id :=
      LinearMap.ext fun p => by simp [e]
    have hdet_e : LinearMap.det (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := det_linEquiv2 a b c d hdet
    rw [hcomp, LinearMap.det_id, hdet_e, one_mul] at hmul
    exact hmul.symm
  have hpre2 : (linEquiv2 a b c d hdet) ⁻¹' s = (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ s
      rwa [e.apply_symm_apply]
  rw [hpre2, Measure.addHaar_image_linearMap volume (e.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) s, hdet_symm]
  simp

lemma linEquiv2_preserves_body {K : Set (ℝ × ℝ)} (a b c d : ℝ) (hdet : a * d - b * c = 1)
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (h0 : (0 : ℝ × ℝ) ∈ interior K)
    (hcen : ∫ p in K, p = 0) :
    let e := linEquiv2 a b c d hdet
    Convex ℝ (e '' K) ∧ IsCompact (e '' K) ∧ (0 : ℝ × ℝ) ∈ interior (e '' K) ∧
      ∫ p in e '' K, p = 0 ∧ volume (e '' K) = volume K := by
  intro e
  let ec := e.toContinuousLinearEquiv
  have hconv' : Convex ℝ (e '' K) := hconv.linear_image e.toLinearMap
  have hcomp' : IsCompact (e '' K) := hcomp.image ec.continuous
  have hint_eq : interior (e '' K) = e '' interior K := by
    simpa [ec] using (ec.toHomeomorph.image_interior K).symm
  have h0' : (0 : ℝ × ℝ) ∈ interior (e '' K) := by
    rw [hint_eq]; exact ⟨0, h0, map_zero e⟩
  have hmp := measurePreserving_linEquiv2 a b c d hdet
  have hvol' : volume (e '' K) = volume K := by
    change volume ((e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' K) = volume K
    rw [Measure.addHaar_image_linearMap volume (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) K,
      det_linEquiv2 a b c d hdet]
    simp
  have hcen' : ∫ p in e '' K, p = 0 := by
    rw [hmp.setIntegral_image_emb ec.toHomeomorph.measurableEmbedding]
    have hcomp_int : ∫ p in K, ec p = ec (∫ p in K, p) :=
      ec.toContinuousLinearMap.integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact hcomp)
    simpa [ec, hcen] using hcomp_int
  exact ⟨hconv', hcomp', h0', hcen', hvol'⟩

lemma hammer_support_2d {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hcen : ∫ p in K, p = 0)
    (u : ℝ × ℝ) :
    ∀ x ∈ K, ∃ y ∈ K, u.1 * x.1 + u.2 * x.2 ≤ 2 * (-(u.1 * y.1 + u.2 * y.2)) := by
  by_cases hu : u = 0
  · subst hu
    intro x _
    exact ⟨0, interior_subset h0, by simp⟩
  · have hnorm_pos : 0 < Real.sqrt (u.1 ^ 2 + u.2 ^ 2) := by
      apply Real.sqrt_pos.mpr
      by_contra hle
      push Not at hle
      have h1 : u.1 = 0 := by nlinarith only [hle, sq_nonneg u.1, sq_nonneg u.2]
      have h2 : u.2 = 0 := by nlinarith only [hle, sq_nonneg u.1, sq_nonneg u.2]
      exact hu (Prod.ext h1 h2)
    set r := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
    set c := u.1 / r
    set s := u.2 / r
    have hdet : s * s - (-c) * c = 1 := by
      have hsq : r ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
      simp only [c, s]
      field_simp [hnorm_pos.ne']
      linarith
    let e := linEquiv2 s (-c) c s hdet
    obtain ⟨hconv', hcomp', h0', hcen', _⟩ := linEquiv2_preserves_body s (-c) c s hdet hconv hcomp h0 hcen
    obtain ⟨ha, hb, _, _, hL0, hconc⟩ := slice_props hconv' hcomp' h0'
    obtain ⟨hint, _, hcen_y⟩ := sliceLen_fubini hconv' hcomp' h0'
    have hcen_snd : ∫ p in e '' K, p.2 = 0 := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact (μ := volume) hcomp')
      simpa [hcen'] using h
    rw [hcen_snd] at hcen_y
    have hb2a : sSup (Prod.snd '' (e '' K)) ≤ 2 * (-sInf (Prod.snd '' (e '' K))) :=
      hammer_1d ha hb hconc (fun y _ => ENNReal.toReal_nonneg) hL0 hint hcen_y.symm
    have hcomp_snd : IsCompact (Prod.snd '' (e '' K)) := hcomp'.image continuous_snd
    have hne_snd : (Prod.snd '' (e '' K)).Nonempty := ⟨0, ⟨0, interior_subset h0', rfl⟩⟩
    obtain ⟨q, hq_mem, hq_y⟩ := hcomp_snd.sInf_mem hne_snd
    obtain ⟨y, hyK, rfl⟩ := hq_mem
    intro x hxK
    refine ⟨y, hyK, ?_⟩
    have hx_le : (e x).2 ≤ sSup (Prod.snd '' (e '' K)) :=
      le_csSup hcomp_snd.bddAbove ⟨e x, ⟨x, hxK, rfl⟩, rfl⟩
    have hlin : (e x).2 ≤ 2 * (-(e y).2) := by linarith
    have hex : (e x).2 = (u.1 * x.1 + u.2 * x.2) / r := by
      simp only [e, linEquiv2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c, s]; ring
    have hey : (e y).2 = (u.1 * y.1 + u.2 * y.2) / r := by
      simp only [e, linEquiv2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, c, s]; ring
    rw [hex, hey] at hlin
    have hmul := mul_le_mul_of_nonneg_right hlin hnorm_pos.le
    rw [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
    have hrhs : 2 * -((u.1 * y.1 + u.2 * y.2) / r) * r = 2 * -(u.1 * y.1 + u.2 * y.2) := by
      field_simp [hnorm_pos.ne']
    linarith

lemma hammer_neg_half_mem {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hcen : ∫ p in K, p = 0)
    {x : ℝ × ℝ} (hx : x ∈ K) :
    -(2⁻¹ : ℝ) • x ∈ K := by
  by_contra hnot
  obtain ⟨f, r, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hnot
  let u : ℝ × ℝ := (-f (1, 0), -f (0, 1))
  have hf_eq : ∀ p : ℝ × ℝ, f p = -(u.1 * p.1 + u.2 * p.2) := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul, u]
    ring
  obtain ⟨y, hyK, hbound⟩ := hammer_support_2d hconv hcomp h0 hcen u x hx
  have hfy : f y < r := hlt y hyK
  have hfx : r < f (-(2⁻¹ : ℝ) • x) := hgt
  rw [map_smul, neg_smul, smul_eq_mul] at hfx
  rw [hf_eq y] at hfy
  rw [hf_eq x] at hfx
  linarith

lemma third_sub_mem_symm {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hcen : ∫ p in K, p = 0)
    {x y : ℝ × ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    (3⁻¹ : ℝ) • (x - y) ∈ K ∩ (-K) := by
  constructor
  · have hny : -(2⁻¹ : ℝ) • y ∈ K := hammer_neg_half_mem hconv hcomp h0 hcen hy
    have hcomb := hconv hx hny (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    have hEq : (3⁻¹ : ℝ) • (x - y) = (1 / 3 : ℝ) • x + (2 / 3 : ℝ) • (-(2⁻¹ : ℝ) • y) := by
      ext <;> simp <;> ring
    rw [hEq]
    exact hcomb
  · change -((3⁻¹ : ℝ) • (x - y)) ∈ K
    have hnx : -(2⁻¹ : ℝ) • x ∈ K := hammer_neg_half_mem hconv hcomp h0 hcen hx
    have hcomb := hconv hy hnx (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    have hEq : -((3⁻¹ : ℝ) • (x - y)) = (1 / 3 : ℝ) • y + (2 / 3 : ℝ) • (-(2⁻¹ : ℝ) • x) := by
      ext <;> simp <;> ring
    rw [hEq]
    exact hcomb

/-! ### Section 4: 2D Mahler Inequality for Centrally Symmetric Convex Bodies -/

def polar (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | ∀ x ∈ S, u.1 * x.1 + u.2 * x.2 ≤ 1}

lemma polar_props {S : Set (ℝ × ℝ)} (hcomp : IsCompact S)
    (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : ℝ × ℝ) ∈ interior S) :
    Convex ℝ (polar S) ∧ IsCompact (polar S) ∧
    (∀ u ∈ polar S, -u ∈ polar S) ∧ (0 : ℝ × ℝ) ∈ interior (polar S) := by
  have hconv : Convex ℝ (polar S) := by
    intro u hu v hv a b ha hb hsum x hx
    have h1 := hu x hx
    have h2 := hv x hx
    change (a * u.1 + b * v.1) * x.1 + (a * u.2 + b * v.2) * x.2 ≤ 1
    have hEq : (a * u.1 + b * v.1) * x.1 + (a * u.2 + b * v.2) * x.2 =
        a * (u.1 * x.1 + u.2 * x.2) + b * (v.1 * x.1 + v.2 * x.2) := by ring
    rw [hEq]
    nlinarith only [h1, h2, ha, hb, hsum]
  have hsym' : ∀ u ∈ polar S, -u ∈ polar S := by
    intro u hu x hx
    have h := hu (-x) (hsym x hx)
    change (-u.1) * x.1 + (-u.2) * x.2 ≤ 1
    have hEq : (-u.1) * x.1 + (-u.2) * x.2 = u.1 * (-x).1 + u.2 * (-x).2 := by simp
    linarith
  have hclosed : IsClosed (polar S) := by
    have hEq : polar S = ⋂ x ∈ S, {u : ℝ × ℝ | u.1 * x.1 + u.2 * x.2 ≤ 1} := by
      ext u; simp [polar]
    rw [hEq]
    refine isClosed_biInter fun x _ => isClosed_le ?_ continuous_const
    exact (continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hbdd : Bornology.IsBounded (polar S) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨2 / δ, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hmem1 : (δ / 2, (0 : ℝ)) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp [abs_of_pos hδ]; linarith
    have hmem2 : (-(δ / 2), (0 : ℝ)) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp [abs_of_pos hδ]; linarith
    have hmem3 : ((0 : ℝ), δ / 2) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp [abs_of_pos hδ]; linarith
    have hmem4 : ((0 : ℝ), -(δ / 2)) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp [abs_of_pos hδ]; linarith
    have h1 := hu _ hmem1
    have h2 := hu _ hmem2
    have h3 := hu _ hmem3
    have h4 := hu _ hmem4
    simp only [mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    have hu1 : |u.1| ≤ 2 / δ := by
      rw [abs_le]
      constructor
      · rw [neg_le, le_div_iff₀ hδ]; linarith
      · rw [le_div_iff₀ hδ]; linarith
    have hu2 : |u.2| ≤ 2 / δ := by
      rw [abs_le]
      constructor
      · rw [neg_le, le_div_iff₀ hδ]; linarith
      · rw [le_div_iff₀ hδ]; linarith
    exact sup_le hu1 hu2
  have hcomp' : IsCompact (polar S) := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have h0' : (0 : ℝ × ℝ) ∈ interior (polar S) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ) |>.mp hcomp.isBounded
    have hR0 : 0 ≤ R := by
      have := hR (interior_subset h0)
      rw [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
      exact this
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / (2 * R + 1), by positivity, fun u hu x hx => ?_⟩
    have hxR := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxR
    have hx1 : |x.1| ≤ R := le_trans (le_sup_left) hxR
    have hx2 : |x.2| ≤ R := le_trans (le_sup_right) hxR
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hu
    have hu1 : |u.1| < 1 / (2 * R + 1) := lt_of_le_of_lt le_sup_left hu
    have hu2 : |u.2| < 1 / (2 * R + 1) := lt_of_le_of_lt le_sup_right hu
    have hle1 : u.1 * x.1 ≤ |u.1| * |x.1| := by rw [← abs_mul]; exact le_abs_self _
    have hle2 : u.2 * x.2 ≤ |u.2| * |x.2| := by rw [← abs_mul]; exact le_abs_self _
    have hb1 : |u.1| * |x.1| ≤ (1 / (2 * R + 1)) * R :=
      mul_le_mul hu1.le hx1 (abs_nonneg _) (by positivity)
    have hb2 : |u.2| * |x.2| ≤ (1 / (2 * R + 1)) * R :=
      mul_le_mul hu2.le hx2 (abs_nonneg _) (by positivity)
    have hsum : (1 / (2 * R + 1)) * R + (1 / (2 * R + 1)) * R ≤ 1 := by
      have hpos : 0 < 2 * R + 1 := by linarith
      rw [← two_mul, ← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_one hpos]
      linarith
    linarith
  exact ⟨hconv, hcomp', hsym', h0'⟩

def linMap2 (a b c d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (a * p.1 + b * p.2, c * p.1 + d * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring

lemma det_linMap2 (a b c d : ℝ) :
    LinearMap.det (linMap2 a b c d) = a * d - b * c := by
  let B := Module.Basis.finTwoProd ℝ
  rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, linMap2, LinearMap.coe_mk, AddHom.coe_mk]
  have hB0 : B 0 = (1, 0) := Module.Basis.finTwoProd_zero ℝ
  have hB1 : B 1 = (0, 1) := Module.Basis.finTwoProd_one ℝ
  change (B.repr (a * (B 0).1 + b * (B 0).2, c * (B 0).1 + d * (B 0).2)) 0 *
      (B.repr (a * (B 1).1 + b * (B 1).2, c * (B 1).1 + d * (B 1).2)) 1 -
      (B.repr (a * (B 1).1 + b * (B 1).2, c * (B 1).1 + d * (B 1).2)) 0 *
      (B.repr (a * (B 0).1 + b * (B 0).2, c * (B 0).1 + d * (B 0).2)) 1 = a * d - b * c
  rw [hB0, hB1]
  have h00 : B.repr (a * 1 + b * 0, c * 1 + d * 0) 0 = a := by simp [B]
  have h10 : B.repr (a * 1 + b * 0, c * 1 + d * 0) 1 = c := by simp [B]
  have h01 : B.repr (a * 0 + b * 1, c * 0 + d * 1) 0 = b := by simp [B]
  have h11 : B.repr (a * 0 + b * 1, c * 0 + d * 1) 1 = d := by simp [B]
  rw [h00, h10, h01, h11]

def openSimplex : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma volume_openSimplex : volume openSimplex = ENNReal.ofReal (1 / 2) := by
  have hopen : IsOpen openSimplex := by
    have hEq : openSimplex = {p : ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2} ∩ {p | p.1 + p.2 < 1}) := by
      ext p; simp [openSimplex]
    rw [hEq]
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have hmeas : MeasurableSet openSimplex := hopen.measurableSet
  have hsub : openSimplex ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    exact ⟨⟨hx.le, by linarith⟩, ⟨hy.le, by linarith⟩⟩
  have hfin : volume openSimplex ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hint : Integrable (openSimplex.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hmeas).mpr (integrableOn_const hfin)
  have hvol_toReal : (volume openSimplex).toReal = 1 / 2 := by
    have h1 : (volume openSimplex).toReal = ∫ p : ℝ × ℝ, openSimplex.indicator (fun _ => (1 : ℝ)) p := by
      rw [integral_indicator_const (1 : ℝ) hmeas, smul_eq_mul, mul_one]; rfl
    have hprod : ∫ p : ℝ × ℝ, openSimplex.indicator (fun _ => (1 : ℝ)) p =
        ∫ y : ℝ, ∫ x : ℝ, openSimplex.indicator (fun _ => (1 : ℝ)) (x, y) := by
      simpa [Measure.volume_eq_prod] using integral_prod_symm _ hint
    have hinner : ∀ y : ℝ, ∫ x : ℝ, openSimplex.indicator (fun _ => (1 : ℝ)) (x, y) =
        if y ∈ Ioo (0 : ℝ) 1 then 1 - y else 0 := by
      intro y
      by_cases hy : y ∈ Ioo (0 : ℝ) 1
      · have hEq : (fun x : ℝ => openSimplex.indicator (fun _ => (1 : ℝ)) (x, y)) =
            (Ioo (0 : ℝ) (1 - y)).indicator (fun _ => (1 : ℝ)) := by
          ext x
          by_cases hx : x ∈ Ioo (0 : ℝ) (1 - y)
          · have hm : (x, y) ∈ openSimplex := ⟨hx.1, hy.1, by linarith [hx.2]⟩
            simp [Set.indicator_of_mem hx, Set.indicator_of_mem hm]
          · have hm : (x, y) ∉ openSimplex := by
              rintro ⟨h1, _, h3⟩; exact hx ⟨h1, by linarith⟩
            simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hm]
        rw [hEq, integral_indicator_const (1 : ℝ) measurableSet_Ioo, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hy.2]), if_pos hy]
        ring
      · have hEq : (fun x : ℝ => openSimplex.indicator (fun _ => (1 : ℝ)) (x, y)) = fun _ => (0 : ℝ) := by
          ext x
          have hm : (x, y) ∉ openSimplex := by
            rintro ⟨h1, h2, h3⟩; exact hy ⟨h2, by linarith⟩
          simp [Set.indicator_of_notMem hm]
        rw [hEq, integral_zero, if_neg hy]
    rw [h1, hprod]
    simp_rw [hinner]
    have hEq2 : (fun y : ℝ => if y ∈ Ioo (0 : ℝ) 1 then 1 - y else 0) =
        (Ioo (0 : ℝ) 1).indicator (fun y => 1 - y) := by
      ext y; by_cases hy : y ∈ Ioo (0 : ℝ) 1 <;> simp [Set.indicator, hy]
    rw [hEq2, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hlin : (fun y : ℝ => 1 - y) = fun y => 1 + (-1) * y := by ext y; ring
    rw [hlin, intervalIntegral_linear]
    norm_num
  rw [← ENNReal.ofReal_toReal hfin, hvol_toReal]

lemma volume_quad_q1 {Q : Set (ℝ × ℝ)} (hconv : Convex ℝ Q)
    (h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q) (h10 : ((1 : ℝ), (0 : ℝ)) ∈ Q)
    (h01 : ((0 : ℝ), (1 : ℝ)) ∈ Q) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : (x, y) ∈ Q) :
    ENNReal.ofReal ((x + y) / 2) ≤ volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) := by
  let f1 := linMap2 1 x 0 y
  let f2 := linMap2 x 0 y 1
  have hf1_vol : volume (f1 '' openSimplex) = ENNReal.ofReal (y / 2) := by
    rw [Measure.addHaar_image_linearMap volume f1 openSimplex, det_linMap2, volume_openSimplex]
    have hEq : |1 * y - x * 0| = y := by simp [abs_of_nonneg hy]
    rw [hEq, ← ENNReal.ofReal_mul hy]
    ring_nf
  have hf2_vol : volume (f2 '' openSimplex) = ENNReal.ofReal (x / 2) := by
    rw [Measure.addHaar_image_linearMap volume f2 openSimplex, det_linMap2, volume_openSimplex]
    have hEq : |x * 1 - 0 * y| = x := by simp [abs_of_nonneg hx]
    rw [hEq, ← ENNReal.ofReal_mul hx]
    ring_nf
  have hf1_memQ : ∀ p ∈ f1 '' openSimplex, p ∈ Q := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have hst' : 0 < 1 - s - t := by linarith
    have hstne : s + t ≠ 0 := by linarith
    have h1 : (s / (s + t)) • ((1 : ℝ), (0 : ℝ)) + (t / (s + t)) • (x, y) ∈ Q :=
      hconv h10 hxy (div_nonneg hs.le (by linarith)) (div_nonneg ht.le (by linarith))
        (by field_simp [hstne])
    have h2 := hconv h00 h1 hst'.le (by linarith : 0 ≤ s + t) (by ring)
    have hEq : f1 (s, t) =
        (1 - s - t) • ((0 : ℝ), (0 : ℝ)) + (s + t) • ((s / (s + t)) • ((1 : ℝ), (0 : ℝ)) +
          (t / (s + t)) • (x, y)) := by
      ext
      · change 1 * s + x * t = (1 - s - t) * 0 + (s + t) * (s / (s + t) * 1 + t / (s + t) * x)
        field_simp [hstne]; ring
      · change 0 * s + y * t = (1 - s - t) * 0 + (s + t) * (s / (s + t) * 0 + t / (s + t) * y)
        field_simp [hstne]; ring
    rw [hEq]; exact h2
  have hf2_memQ : ∀ p ∈ f2 '' openSimplex, p ∈ Q := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have hst' : 0 < 1 - s - t := by linarith
    have hstne : s + t ≠ 0 := by linarith
    have h1 : (s / (s + t)) • (x, y) + (t / (s + t)) • ((0 : ℝ), (1 : ℝ)) ∈ Q :=
      hconv hxy h01 (div_nonneg hs.le (by linarith)) (div_nonneg ht.le (by linarith))
        (by field_simp [hstne])
    have h2 := hconv h00 h1 hst'.le (by linarith : 0 ≤ s + t) (by ring)
    have hEq : f2 (s, t) =
        (1 - s - t) • ((0 : ℝ), (0 : ℝ)) + (s + t) • ((s / (s + t)) • (x, y) +
          (t / (s + t)) • ((0 : ℝ), (1 : ℝ))) := by
      ext
      · change x * s + 0 * t = (1 - s - t) * 0 + (s + t) * (s / (s + t) * x + t / (s + t) * 0)
        field_simp [hstne]; ring
      · change y * s + 1 * t = (1 - s - t) * 0 + (s + t) * (s / (s + t) * y + t / (s + t) * 1)
        field_simp [hstne]; ring
    rw [hEq]; exact h2
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hsub : f2 '' openSimplex ⊆ Q ∩ {p | 0 < p.1 ∧ 0 < p.2} := by
        rintro p hp
        refine ⟨hf2_memQ p hp, ?_⟩
        obtain ⟨⟨s, t⟩, ⟨hs, ht, _⟩, rfl⟩ := hp
        exact ⟨by change 0 < x * s + 0 * t; nlinarith, by change 0 < 0 * s + 1 * t; linarith⟩
      calc ENNReal.ofReal ((x + 0) / 2) = volume (f2 '' openSimplex) := by rw [hf2_vol]; ring_nf
        _ ≤ volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) := measure_mono hsub
  · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    by_cases hx0 : x = 0
    · subst hx0
      have hsub : f1 '' openSimplex ⊆ Q ∩ {p | 0 < p.1 ∧ 0 < p.2} := by
        rintro p hp
        refine ⟨hf1_memQ p hp, ?_⟩
        obtain ⟨⟨s, t⟩, ⟨hs, ht, _⟩, rfl⟩ := hp
        exact ⟨by change 0 < 1 * s + 0 * t; linarith, by change 0 < 0 * s + y * t; nlinarith⟩
      calc ENNReal.ofReal ((0 + y) / 2) = volume (f1 '' openSimplex) := by rw [hf1_vol]; ring_nf
        _ ≤ volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) := measure_mono hsub
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hsub1 : f1 '' openSimplex ⊆ Q ∩ {p | 0 < p.1 ∧ 0 < p.2} := by
        rintro p hp
        refine ⟨hf1_memQ p hp, ?_⟩
        obtain ⟨⟨s, t⟩, ⟨hs, ht, _⟩, rfl⟩ := hp
        exact ⟨by change 0 < 1 * s + x * t; nlinarith, by change 0 < 0 * s + y * t; nlinarith⟩
      have hsub2 : f2 '' openSimplex ⊆ Q ∩ {p | 0 < p.1 ∧ 0 < p.2} := by
        rintro p hp
        refine ⟨hf2_memQ p hp, ?_⟩
        obtain ⟨⟨s, t⟩, ⟨hs, ht, _⟩, rfl⟩ := hp
        exact ⟨by change 0 < x * s + 0 * t; nlinarith, by change 0 < y * s + 1 * t; nlinarith⟩
      have hdisj : Disjoint (f1 '' openSimplex) (f2 '' openSimplex) := by
        rw [Set.disjoint_left]
        rintro p ⟨⟨s₁, t₁⟩, ⟨hs₁, ht₁, _⟩, rfl⟩ ⟨⟨s₂, t₂⟩, ⟨hs₂, ht₂, _⟩, hp2⟩
        have h1 : x * (f1 (s₁, t₁)).2 < y * (f1 (s₁, t₁)).1 := by
          change x * (0 * s₁ + y * t₁) < y * (1 * s₁ + x * t₁); nlinarith
        have h2 : y * (f2 (s₂, t₂)).1 < x * (f2 (s₂, t₂)).2 := by
          change y * (x * s₂ + 0 * t₂) < x * (y * s₂ + 1 * t₂); nlinarith
        rw [hp2] at h2
        linarith
      have hmeas2 : MeasurableSet (f2 '' openSimplex) := by
        have hopen : IsOpen openSimplex := by
          have hEq : openSimplex = {p : ℝ × ℝ | 0 < p.1} ∩ ({p | 0 < p.2} ∩ {p | p.1 + p.2 < 1}) := by
            ext p; simp [openSimplex]
          rw [hEq]
          exact (isOpen_lt continuous_const continuous_fst).inter
            ((isOpen_lt continuous_const continuous_snd).inter
              (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
        let f2e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
          (LinearEquiv.ofLinearMap f2 (linMap2 x⁻¹ 0 (-(y / x)) 1)
            (LinearMap.ext fun p => by
              ext
              · simp [f2, linMap2]; field_simp [hxpos.ne']
              · simp [f2, linMap2]; field_simp [hxpos.ne']; ring)
            (LinearMap.ext fun p => by
              ext
              · simp [f2, linMap2]; field_simp [hxpos.ne']
              · simp [f2, linMap2]; field_simp [hxpos.ne']; ring)).toContinuousLinearEquiv
        have hEq : f2 '' openSimplex = f2e '' openSimplex := rfl
        rw [hEq]
        exact (f2e.toHomeomorph.isOpenMap _ hopen).measurableSet
      have hsub_u : f1 '' openSimplex ∪ f2 '' openSimplex ⊆ Q ∩ {p | 0 < p.1 ∧ 0 < p.2} :=
        union_subset hsub1 hsub2
      calc ENNReal.ofReal ((x + y) / 2)
          = ENNReal.ofReal (y / 2) + ENNReal.ofReal (x / 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
        _ = volume (f1 '' openSimplex) + volume (f2 '' openSimplex) := by rw [hf1_vol, hf2_vol]
        _ = volume (f1 '' openSimplex ∪ f2 '' openSimplex) :=
              (measure_union hdisj hmeas2).symm
        _ ≤ volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) := measure_mono hsub_u

lemma volume_symm_quad_bound {Q : Set (ℝ × ℝ)} (hconv : Convex ℝ Q)
    (hsym : ∀ p ∈ Q, -p ∈ Q)
    (h10 : ((1 : ℝ), (0 : ℝ)) ∈ Q) (h01 : ((0 : ℝ), (1 : ℝ)) ∈ Q)
    {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁) (hp₁ : (x₁, y₁) ∈ Q)
    (hx₂ : x₂ ≤ 0) (hy₂ : 0 ≤ y₂) (hp₂ : (x₂, y₂) ∈ Q) :
    ENNReal.ofReal ((x₁ + y₁) + (-x₂ + y₂)) ≤ volume Q := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q := by
    have h := hconv h10 (hsym _ h10) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hEq : ((0 : ℝ), (0 : ℝ)) = (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • -((1 : ℝ), (0 : ℝ)) := by
      ext <;> simp
    rw [hEq]; exact h
  have hq1 : ENNReal.ofReal ((x₁ + y₁) / 2) ≤ volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) :=
    volume_quad_q1 hconv h00 h10 h01 hx₁ hy₁ hp₁
  -- Reflect x -> -x for Q2
  let reflX : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofLinearMap (linMap2 (-1) 0 0 1) (linMap2 (-1) 0 0 1)
      (LinearMap.ext fun p => by ext <;> simp [linMap2])
      (LinearMap.ext fun p => by ext <;> simp [linMap2])
  have hrefl_vol : ∀ A : Set (ℝ × ℝ), volume (reflX '' A) = volume A := by
    intro A
    change volume ((linMap2 (-1) 0 0 1) '' A) = volume A
    rw [Measure.addHaar_image_linearMap volume (linMap2 (-1) 0 0 1) A, det_linMap2]
    simp
  have hconvR : Convex ℝ (reflX '' Q) := hconv.linear_image reflX.toLinearMap
  have h00R : ((0 : ℝ), (0 : ℝ)) ∈ reflX '' Q := ⟨(0, 0), h00, by simp [reflX, linMap2]⟩
  have h10R : ((1 : ℝ), (0 : ℝ)) ∈ reflX '' Q := ⟨(-1, 0), by simpa using hsym _ h10, by simp [reflX, linMap2]⟩
  have h01R : ((0 : ℝ), (1 : ℝ)) ∈ reflX '' Q := ⟨(0, 1), h01, by simp [reflX, linMap2]⟩
  have hp2R : (-x₂, y₂) ∈ reflX '' Q := ⟨(x₂, y₂), hp₂, by simp [reflX, linMap2]⟩
  have hq2' := volume_quad_q1 hconvR h00R h10R h01R (by linarith) hy₂ hp2R
  have hq2_eq : (reflX '' Q) ∩ {p | 0 < p.1 ∧ 0 < p.2} = reflX '' (Q ∩ {p | p.1 < 0 ∧ 0 < p.2}) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab, heq⟩, hu, hv⟩
      simp only [reflX, LinearEquiv.coe_ofLinearMap, linMap2, LinearMap.coe_mk, AddHom.coe_mk,
        neg_mul, one_mul, zero_mul, add_zero, zero_add, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨(a, b), ⟨hab, by linarith, hv⟩, by simp [reflX, linMap2]⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, ha, hb⟩, heq⟩
      simp only [reflX, LinearEquiv.coe_ofLinearMap, linMap2, LinearMap.coe_mk, AddHom.coe_mk,
        neg_mul, one_mul, zero_mul, add_zero, zero_add, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨⟨(a, b), hab, by simp [reflX, linMap2]⟩, by linarith, hb⟩
  rw [hq2_eq, hrefl_vol] at hq2'
  -- Upper half U = Q ∩ {p | 0 < p.2} contains Q1 and Q2 disjointly
  have hupper : ENNReal.ofReal (((x₁ + y₁) + (-x₂ + y₂)) / 2) ≤ volume (Q ∩ {p | 0 < p.2}) := by
    have hsplit : volume (Q ∩ {p | 0 < p.2}) =
        volume ((Q ∩ {p | 0 < p.2}) ∩ {p | p.1 < 0}) +
        volume ((Q ∩ {p | 0 < p.2}) \ {p | p.1 < 0}) :=
      (measure_inter_add_sdiff _ (isOpen_lt continuous_fst continuous_const).measurableSet).symm
    have h1 : Q ∩ {p | p.1 < 0 ∧ 0 < p.2} ⊆ (Q ∩ {p | 0 < p.2}) ∩ {p | p.1 < 0} := by
      rintro p ⟨hp, h1, h2⟩; exact ⟨⟨hp, h2⟩, h1⟩
    have h2 : Q ∩ {p | 0 < p.1 ∧ 0 < p.2} ⊆ (Q ∩ {p | 0 < p.2}) \ {p | p.1 < 0} := by
      rintro p ⟨hp, h1, h2⟩; exact ⟨⟨hp, h2⟩, not_lt.mpr h1.le⟩
    calc ENNReal.ofReal (((x₁ + y₁) + (-x₂ + y₂)) / 2)
        = ENNReal.ofReal ((-x₂ + y₂) / 2) + ENNReal.ofReal ((x₁ + y₁) / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      _ ≤ volume (Q ∩ {p | p.1 < 0 ∧ 0 < p.2}) + volume (Q ∩ {p | 0 < p.1 ∧ 0 < p.2}) :=
            add_le_add hq2' hq1
      _ ≤ volume ((Q ∩ {p | 0 < p.2}) ∩ {p | p.1 < 0}) +
            volume ((Q ∩ {p | 0 < p.2}) \ {p | p.1 < 0}) :=
            add_le_add (measure_mono h1) (measure_mono h2)
      _ = volume (Q ∩ {p | 0 < p.2}) := hsplit.symm
  -- Lower half via negation -p
  have hneg_vol : volume (Q ∩ {p | p.2 < 0}) = volume (Q ∩ {p | 0 < p.2}) := by
    have hEq : Q ∩ {p | p.2 < 0} = (linMap2 (-1) 0 0 (-1)) '' (Q ∩ {p | 0 < p.2}) := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨huv, hv⟩
        change v < 0 at hv
        refine ⟨(-u, -v), ⟨by simpa using hsym (u, v) huv, show 0 < -v by linarith⟩, by simp [linMap2]⟩
      · rintro ⟨⟨a, b⟩, ⟨hab, hb⟩, heq⟩
        change 0 < b at hb
        simp only [linMap2, LinearMap.coe_mk, AddHom.coe_mk, neg_mul, one_mul, zero_mul, add_zero,
          zero_add, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨by simpa using hsym (a, b) hab, show -b < 0 by linarith⟩
    rw [hEq, Measure.addHaar_image_linearMap volume (linMap2 (-1) 0 0 (-1)), det_linMap2]
    simp
  have hsplit_all : volume Q = volume (Q ∩ {p | 0 < p.2}) + volume (Q \ {p | 0 < p.2}) :=
    (measure_inter_add_sdiff Q (isOpen_lt continuous_const continuous_snd).measurableSet).symm
  have hsub_neg : Q ∩ {p | p.2 < 0} ⊆ Q \ {p | 0 < p.2} := by
    rintro p ⟨hp, h2⟩
    change p.2 < 0 at h2
    exact ⟨hp, show ¬(0 < p.2) from not_lt.mpr h2.le⟩
  calc ENNReal.ofReal ((x₁ + y₁) + (-x₂ + y₂))
      = ENNReal.ofReal (((x₁ + y₁) + (-x₂ + y₂)) / 2) +
          ENNReal.ofReal (((x₁ + y₁) + (-x₂ + y₂)) / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
    _ ≤ volume (Q ∩ {p | 0 < p.2}) + volume (Q ∩ {p | p.2 < 0}) := by
          rw [hneg_vol]; exact add_le_add hupper hupper
    _ ≤ volume (Q ∩ {p | 0 < p.2}) + volume (Q \ {p | 0 < p.2}) :=
          add_le_add le_rfl (measure_mono hsub_neg)
    _ = volume Q := hsplit_all.symm

lemma mahler_2d_symm {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S) (hcomp : IsCompact S)
    (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : ℝ × ℝ) ∈ interior S) :
    8 ≤ (volume S).toReal * (volume (polar S)).toReal := by
  obtain ⟨hconvP, hcompP, hsymP, _⟩ := polar_props hcomp hsym h0
  -- Maximize |det(p, q)| on S × S
  have hneS : S.Nonempty := ⟨0, interior_subset h0⟩
  have hcomp_prod : IsCompact (S ×ˢ S) := hcomp.prod hcomp
  have hcont_det : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.1 * z.2.2 - z.1.2 * z.2.1|) := by
    fun_prop
  obtain ⟨⟨v₁, v₂⟩, ⟨hv₁, hv₂⟩, hmax_det⟩ :=
    hcomp_prod.exists_isMaxOn (hneS.prod hneS) hcont_det.continuousOn
  set d₀ : ℝ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  set D : ℝ := |d₀|
  have hD_pos : 0 < D := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
    have h1 : (δ / 2, (0 : ℝ)) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]; simp [abs_of_pos hδ]; linarith
    have h2 : ((0 : ℝ), δ / 2) ∈ S := by
      apply hball; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]; simp [abs_of_pos hδ]; linarith
    have hle := hmax_det (show ((δ / 2, (0 : ℝ)), ((0 : ℝ), δ / 2)) ∈ S ×ˢ S from ⟨h1, h2⟩)
    have hpos : 0 < |(δ / 2) * (δ / 2) - 0 * 0| := by
      rw [mul_zero, sub_zero, abs_of_pos (by positivity)]; positivity
    exact lt_of_lt_of_le hpos hle
  have hd₀_ne : d₀ ≠ 0 := abs_pos.mp hD_pos
  -- Linear equiv T(s, t) = s*v₁ + t*v₂
  let T : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    LinearEquiv.ofLinearMap (linMap2 v₁.1 v₂.1 v₁.2 v₂.2)
      (linMap2 (v₂.2 / d₀) (-v₂.1 / d₀) (-v₁.2 / d₀) (v₁.1 / d₀))
      (LinearMap.ext fun p => by ext <;> simp [linMap2] <;> field_simp [hd₀_ne] <;> dsimp only [d₀] <;> ring)
      (LinearMap.ext fun p => by ext <;> simp [linMap2] <;> field_simp [hd₀_ne] <;> dsimp only [d₀] <;> ring)
  let S' : Set (ℝ × ℝ) := T.symm '' S
  have hS_eq : S = (linMap2 v₁.1 v₂.1 v₁.2 v₂.2) '' S' := by
    ext x
    constructor
    · intro hx
      exact ⟨T.symm x, ⟨x, hx, rfl⟩, T.apply_symm_apply x⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      have h : (linMap2 v₁.1 v₂.1 v₁.2 v₂.2) (T.symm z) = z := T.apply_symm_apply z
      rwa [h]
  have hvolS : volume S = ENNReal.ofReal D * volume S' := by
    rw [hS_eq, Measure.addHaar_image_linearMap volume (linMap2 v₁.1 v₂.1 v₁.2 v₂.2) S',
      det_linMap2, mul_comm v₂.1 v₁.2]
  -- Transpose map Tᵀ(u₁, u₂) = (v₁·u, v₂·u) sends polar S onto polar S'
  have hpol_eq : polar S' = (linMap2 v₁.1 v₁.2 v₂.1 v₂.2) '' polar S := by
    let Tt : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      LinearEquiv.ofLinearMap (linMap2 v₁.1 v₁.2 v₂.1 v₂.2)
        (linMap2 (v₂.2 / d₀) (-v₁.2 / d₀) (-v₂.1 / d₀) (v₁.1 / d₀))
        (LinearMap.ext fun p => by ext <;> simp [linMap2] <;> field_simp [hd₀_ne] <;> dsimp only [d₀] <;> ring)
        (LinearMap.ext fun p => by ext <;> simp [linMap2] <;> field_simp [hd₀_ne] <;> dsimp only [d₀] <;> ring)
    have hdot : ∀ u y : ℝ × ℝ, (Tt u).1 * y.1 + (Tt u).2 * y.2 = u.1 * (T y).1 + u.2 * (T y).2 := by
      intro u y; simp [Tt, T, linMap2]; ring
    ext w
    constructor
    · intro hw
      refine ⟨Tt.symm w, fun x hx => ?_, Tt.apply_symm_apply w⟩
      have h1 := hw (T.symm x) ⟨x, hx, rfl⟩
      have h2 := hdot (Tt.symm w) (T.symm x)
      rw [Tt.apply_symm_apply, T.apply_symm_apply] at h2
      linarith
    · rintro ⟨u, hu, rfl⟩ y ⟨x, hx, rfl⟩
      have h2 := hdot u (T.symm x)
      rw [T.apply_symm_apply] at h2
      have h3 := hu x hx
      change (Tt u).1 * (T.symm x).1 + (Tt u).2 * (T.symm x).2 ≤ 1
      linarith
  have hvolP : volume (polar S') = ENNReal.ofReal D * volume (polar S) := by
    rw [hpol_eq, Measure.addHaar_image_linearMap volume (linMap2 v₁.1 v₁.2 v₂.1 v₂.2) (polar S),
      det_linMap2]
  -- Properties of S'
  have hconvS' : Convex ℝ S' := hconv.linear_image T.symm.toLinearMap
  have hcompS' : IsCompact S' := hcomp.image T.symm.toContinuousLinearEquiv.continuous
  have hsymS' : ∀ p ∈ S', -p ∈ S' := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨-x, hsym x hx, map_neg T.symm x⟩
  have h0S' : (0 : ℝ × ℝ) ∈ interior S' := by
    have heq := (T.symm.toContinuousLinearEquiv.toHomeomorph.image_interior S).symm
    change (0 : ℝ × ℝ) ∈ interior (T.symm.toContinuousLinearEquiv.toHomeomorph '' S)
    rw [heq]; exact ⟨0, h0, map_zero T.symm⟩
  obtain ⟨hconvP', hcompP', hsymP', _⟩ := polar_props hcompS' hsymS' h0S'
  have h10S' : ((1 : ℝ), (0 : ℝ)) ∈ S' := by
    refine ⟨v₁, hv₁, ?_⟩
    apply T.injective; rw [T.apply_symm_apply]; simp [T, linMap2]
  have h01S' : ((0 : ℝ), (1 : ℝ)) ∈ S' := by
    refine ⟨v₂, hv₂, ?_⟩
    apply T.injective; rw [T.apply_symm_apply]; simp [T, linMap2]
  have hboxS' : ∀ p ∈ S', |p.1| ≤ 1 ∧ |p.2| ≤ 1 := by
    rintro p ⟨x, hx, rfl⟩
    set a := (T.symm x).1
    set b := (T.symm x).2
    have hx_eq : x = (a * v₁.1 + b * v₂.1, a * v₁.2 + b * v₂.2) := by
      have hT : x = (v₁.1 * a + v₂.1 * b, v₁.2 * a + v₂.2 * b) := (T.apply_symm_apply x).symm
      rw [hT]; ext <;> ring
    have hdet1 : |x.1 * v₂.2 - x.2 * v₂.1| ≤ D :=
      hmax_det (show (x, v₂) ∈ S ×ˢ S from ⟨hx, hv₂⟩)
    have hdet2 : |v₁.1 * x.2 - v₁.2 * x.1| ≤ D :=
      hmax_det (show (v₁, x) ∈ S ×ˢ S from ⟨hv₁, hx⟩)
    have h1 : x.1 * v₂.2 - x.2 * v₂.1 = a * d₀ := by rw [hx_eq]; simp [d₀]; ring
    have h2 : v₁.1 * x.2 - v₁.2 * x.1 = b * d₀ := by rw [hx_eq]; simp [d₀]; ring
    rw [h1, abs_mul] at hdet1
    rw [h2, abs_mul] at hdet2
    exact ⟨le_of_mul_le_mul_right (by simpa [D] using hdet1) hD_pos,
      le_of_mul_le_mul_right (by simpa [D] using hdet2) hD_pos⟩
  have h10P' : ((1 : ℝ), (0 : ℝ)) ∈ polar S' := by
    intro p hp; simp only [one_mul, zero_mul, add_zero]; exact le_trans (le_abs_self _) (hboxS' p hp).1
  have h01P' : ((0 : ℝ), (1 : ℝ)) ∈ polar S' := by
    intro p hp; simp only [zero_mul, one_mul, zero_add]; exact le_trans (le_abs_self _) (hboxS' p hp).2
  -- Maximize x + y and -x + y on S'
  have hneS' : S'.Nonempty := ⟨(1, 0), h10S'⟩
  obtain ⟨p₁, hp₁S', hp₁_max⟩ :=
    hcompS'.exists_isMaxOn hneS' (continuous_fst.add continuous_snd).continuousOn
  obtain ⟨p₂, hp₂S', hp₂_max⟩ :=
    hcompS'.exists_isMaxOn hneS' (continuous_fst.neg.add continuous_snd).continuousOn
  set M₁ : ℝ := p₁.1 + p₁.2
  set M₂ : ℝ := -p₂.1 + p₂.2
  have hM₁_ge : 1 ≤ M₁ := by
    have := hp₁_max h10S'; simpa [M₁] using this
  have hM₂_ge : 1 ≤ M₂ := by
    have := hp₂_max h01S'; simpa [M₂] using this
  have hp₁_nn : 0 ≤ p₁.1 ∧ 0 ≤ p₁.2 := by
    have hb := hboxS' p₁ hp₁S'
    have hb1 := abs_le.mp hb.1
    have hb2 := abs_le.mp hb.2
    constructor <;> linarith [hb1.2, hb2.2, hM₁_ge]
  have hp₂_sign : p₂.1 ≤ 0 ∧ 0 ≤ p₂.2 := by
    have hb := hboxS' p₂ hp₂S'
    have hb1 := abs_le.mp hb.1
    have hb2 := abs_le.mp hb.2
    constructor <;> linarith [hb1.1, hb2.2, hM₂_ge]
  have hq₁P' : (1 / M₁, 1 / M₁) ∈ polar S' := by
    intro p hp
    have hle : p.1 + p.2 ≤ M₁ := hp₁_max hp
    have hEq : (1 / M₁) * p.1 + (1 / M₁) * p.2 = (p.1 + p.2) / M₁ := by ring
    rw [hEq, div_le_one (by linarith)]
    exact hle
  have hq₂P' : (-(1 / M₂), 1 / M₂) ∈ polar S' := by
    intro p hp
    have hle : -p.1 + p.2 ≤ M₂ := hp₂_max hp
    have hEq : (-(1 / M₂)) * p.1 + (1 / M₂) * p.2 = (-p.1 + p.2) / M₂ := by ring
    rw [hEq, div_le_one (by linarith)]
    exact hle
  have hvolS'_ge : ENNReal.ofReal (M₁ + M₂) ≤ volume S' :=
    volume_symm_quad_bound hconvS' hsymS' h10S' h01S' hp₁_nn.1 hp₁_nn.2 hp₁S' hp₂_sign.1 hp₂_sign.2 hp₂S'
  have hvolP'_ge : ENNReal.ofReal (2 / M₁ + 2 / M₂) ≤ volume (polar S') := by
    have h := volume_symm_quad_bound hconvP' hsymP' h10P' h01P'
      (by positivity : (0 : ℝ) ≤ 1 / M₁) (by positivity : (0 : ℝ) ≤ 1 / M₁) hq₁P'
      (by linarith [show (0 : ℝ) < 1 / M₂ by positivity]) (by positivity : (0 : ℝ) ≤ 1 / M₂) hq₂P'
    convert h using 2
    ring
  have hfinS' : volume S' ≠ ⊤ := hcompS'.measure_lt_top.ne
  have hfinP' : volume (polar S') ≠ ⊤ := hcompP'.measure_lt_top.ne
  have hS'_real : M₁ + M₂ ≤ (volume S').toReal := by
    have := ENNReal.toReal_mono hfinS' hvolS'_ge
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hP'_real : 2 / M₁ + 2 / M₂ ≤ (volume (polar S')).toReal := by
    have := ENNReal.toReal_mono hfinP' hvolP'_ge
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hprod_S' : 8 ≤ (volume S').toReal * (volume (polar S')).toReal := by
    have halg : 8 ≤ (M₁ + M₂) * (2 / M₁ + 2 / M₂) := by
      have hM1p : 0 < M₁ := by linarith
      have hM2p : 0 < M₂ := by linarith
      have hEq : (M₁ + M₂) * (2 / M₁ + 2 / M₂) - 8 = 2 * (M₁ - M₂) ^ 2 / (M₁ * M₂) := by
        field_simp [hM1p.ne', hM2p.ne']; ring
      have hnn : 0 ≤ 2 * (M₁ - M₂) ^ 2 / (M₁ * M₂) := by positivity
      linarith
    calc (8 : ℝ) ≤ (M₁ + M₂) * (2 / M₁ + 2 / M₂) := halg
      _ ≤ (volume S').toReal * (volume (polar S')).toReal :=
            mul_le_mul hS'_real hP'_real (by positivity) ENNReal.toReal_nonneg
  -- Cancel D between volume S and volume (polar S)
  have hvolS_r : (volume S).toReal = D * (volume S').toReal := by
    rw [hvolS, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD_pos.le]
  have hvolP_r : (volume (polar S')).toReal = D * (volume (polar S)).toReal := by
    rw [hvolP, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD_pos.le]
  have hcancel : (volume S).toReal * (volume (polar S)).toReal =
      (volume S').toReal * (volume (polar S')).toReal := by
    rw [hvolS_r, hvolP_r]
    ring
  linarith

/-! ### Section 5: Minkowski Lattice Bounds, Bezout SL_2(Z), and Assembly -/

def Z2Subgroup : AddSubgroup (ℝ × ℝ) where
  carrier := Z2
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro p q ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩
    exact ⟨⟨m₁ + m₂, by simp [hm₁, hm₂]⟩, ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩⟩
  neg_mem' := by
    rintro p ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨⟨-m, by simp [hm]⟩, ⟨-n, by simp [hn]⟩⟩

lemma countable_Z2Subgroup : Countable Z2Subgroup := by
  have hinj : Function.Injective (fun p : Z2Subgroup => (⌊p.1.1⌋, ⌊p.1.2⌋)) := by
    rintro ⟨p₁, ⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ ⟨p₂, ⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩ h
    simp only [hm₁, hn₁, hm₂, hn₂, Int.floor_intCast, Prod.mk.injEq] at h
    apply Subtype.ext
    exact Prod.ext (by rw [hm₁, hm₂, h.1]) (by rw [hn₁, hn₂, h.2])
  exact Function.Injective.countable hinj

lemma discreteTopology_Z2Subgroup : DiscreteTopology Z2Subgroup := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨p, ⟨m, hm⟩, ⟨n, hn⟩⟩
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball p (1 / 2), Metric.isOpen_ball, ?_⟩
  ext ⟨q, ⟨m', hm'⟩, ⟨n', hn'⟩⟩
  simp only [mem_preimage, Metric.mem_ball, mem_singleton_iff]
  constructor
  · intro h
    rw [dist_eq_norm, Prod.norm_def] at h
    have h1 : |q.1 - p.1| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt le_sup_left h
    have h2 : |q.2 - p.2| < 1 / 2 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt le_sup_right h
    have hm_eq : m' = m := by
      rw [hm', hm, ← Int.cast_sub, ← Int.cast_abs] at h1
      have h1' : (|m' - m| : ℤ) < 1 := by exact_mod_cast (by linarith : ((|m' - m| : ℤ) : ℝ) < 1)
      rw [abs_lt] at h1'
      omega
    have hn_eq : n' = n := by
      rw [hn', hn, ← Int.cast_sub, ← Int.cast_abs] at h2
      have h2' : (|n' - n| : ℤ) < 1 := by exact_mod_cast (by linarith : ((|n' - n| : ℤ) : ℝ) < 1)
      rw [abs_lt] at h2'
      omega
    apply Subtype.ext
    exact Prod.ext (by rw [hm', hm, hm_eq]) (by rw [hn', hn, hn_eq])
  · intro hq
    have hqp : q = p := congrArg Subtype.val hq
    rw [hqp]; simp

lemma fundamentalDomain_Z2 :
    IsAddFundamentalDomain Z2Subgroup (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) volume := by
  refine ⟨(measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, ?_, ?_⟩
  · filter_upwards with ⟨x, y⟩
    refine ⟨⟨(-(⌊x⌋ : ℝ), -(⌊y⌋ : ℝ)), ⟨⟨-⌊x⌋, by simp⟩, ⟨-⌊y⌋, by simp⟩⟩⟩, ?_⟩
    change (-(⌊x⌋ : ℝ) + x, -(⌊y⌋ : ℝ) + y) ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
    exact ⟨⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩,
      ⟨by linarith [Int.floor_le y], by linarith [Int.lt_floor_add_one y]⟩⟩
  · intro g₁ g₂ hne
    refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]
    rintro p ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
    apply hne
    obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := g₁.2
    obtain ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩ := g₂.2
    have hfst : (g₁ : ℝ × ℝ).1 + q₁.1 = (g₂ : ℝ × ℝ).1 + q₂.1 := congrArg Prod.fst hEq.symm
    have hsnd : (g₁ : ℝ × ℝ).2 + q₁.2 = (g₂ : ℝ × ℝ).2 + q₂.2 := congrArg Prod.snd hEq.symm
    have hm_eq : m₁ = m₂ := by
      have hlt : |(m₁ - m₂ : ℤ)| < (1 : ℝ) := by
        rw [Int.cast_abs, Int.cast_sub, ← hm₁, ← hm₂, abs_lt]
        constructor <;> linarith [hq₁.1.1, hq₁.1.2, hq₂.1.1, hq₂.1.2]
      have hlt' : |m₁ - m₂| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hlt'
      omega
    have hn_eq : n₁ = n₂ := by
      have hlt : |(n₁ - n₂ : ℤ)| < (1 : ℝ) := by
        rw [Int.cast_abs, Int.cast_sub, ← hn₁, ← hn₂, abs_lt]
        constructor <;> linarith [hq₁.2.1, hq₁.2.2, hq₂.2.1, hq₂.2.2]
      have hlt' : |n₁ - n₂| < 1 := by exact_mod_cast hlt
      rw [abs_lt] at hlt'
      omega
    apply Subtype.ext
    exact Prod.ext (by rw [hm₁, hm₂, hm_eq]) (by rw [hn₁, hn₂, hn_eq])

lemma volume_unitSquare : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  simp

lemma vol_symm_le_four {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S) (_hcomp : IsCompact S)
    (hsym : ∀ x ∈ S, -x ∈ S) (h0 : (0 : ℝ × ℝ) ∈ interior S)
    (hlatt : interior S ∩ Z2 = {0}) :
    (volume S).toReal ≤ 4 := by
  have : Countable Z2Subgroup := countable_Z2Subgroup
  have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hscale : ∀ t : ℝ, 0 < t → t < 1 → (volume (t • S)).toReal ≤ 4 := by
    intro t ht0 ht1
    have hsub_int : t • S ⊆ interior S := by
      rintro _ ⟨x, hx, rfl⟩
      have h := convex_interior_combo hconv hx h0 (by linarith : 0 < 1 - t) (by linarith)
      have hEq : (1 - (1 - t)) • x + (1 - t) • (0 : ℝ × ℝ) = t • x := by
        rw [smul_zero, add_zero]; congr 1; ring
      rwa [hEq] at h
    have hle : volume (t • S) ≤ 4 := by
      by_contra hgt
      push Not at hgt
      have hgt' : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) * 2 ^ Module.finrank ℝ (ℝ × ℝ) <
          volume (t • S) := by
        rw [volume_unitSquare, hrank, one_mul, show (2 : ENNReal) ^ 2 = 4 by norm_num]
        exact hgt
      have hsym_t : ∀ x ∈ t • S, -x ∈ t • S := by
        rintro _ ⟨y, hy, rfl⟩; exact ⟨-y, hsym y hy, smul_neg t y⟩
      obtain ⟨x, hx_ne, hx_mem⟩ :=
        exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
          fundamentalDomain_Z2 hsym_t (hconv.smul t) hgt'
      have hx0 : ((x : Z2Subgroup) : ℝ × ℝ) = 0 := by
        have : ((x : Z2Subgroup) : ℝ × ℝ) ∈ ({0} : Set (ℝ × ℝ)) :=
          hlatt ▸ ⟨hsub_int hx_mem, x.2⟩
        exact this
      exact hx_ne (Subtype.ext hx0)
    have hto := ENNReal.toReal_mono (by norm_num) hle
    simpa using hto
  by_contra hgt
  push Not at hgt
  have hVpos : 0 < (volume S).toReal := by linarith
  set t : ℝ := (1 + Real.sqrt (4 / (volume S).toReal)) / 2
  have hsqrt_lt : Real.sqrt (4 / (volume S).toReal) < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one hVpos]
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (4 / (volume S).toReal) := Real.sqrt_nonneg _
  have ht0 : 0 < t := by simp only [t]; linarith
  have ht1 : t < 1 := by simp only [t]; linarith
  have htsq_gt : 4 / (volume S).toReal < t ^ 2 := by
    have hlt : Real.sqrt (4 / (volume S).toReal) < t := by simp only [t]; linarith
    have hsq := mul_self_lt_mul_self hsqrt_nn hlt
    rw [Real.mul_self_sqrt (by positivity)] at hsq
    simpa [sq] using hsq
  have hvol_t : (volume (t • S)).toReal = t ^ 2 * (volume S).toReal := by
    rw [Measure.addHaar_smul_of_nonneg volume ht0.le S, hrank,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)]
  have hbad : 4 < (volume (t • S)).toReal := by
    rw [hvol_t]
    have := mul_lt_mul_of_pos_right htsq_gt hVpos
    rwa [div_mul_cancel₀ _ hVpos.ne'] at this
  linarith [hscale t ht0 ht1]

lemma exists_unimodular_short_width {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hlatt : interior K ∩ Z2 = {0}) (hcen : ∫ p in K, p = 0) :
    ∃ (p q w₁ w₂ : ℤ) (_ : (p : ℝ) * (w₂ : ℝ) - (q : ℝ) * (w₁ : ℝ) = 1),
      ∀ x ∈ K, ∀ y ∈ K,
        |((w₁ : ℝ) * x.1 + (w₂ : ℝ) * x.2) - ((w₁ : ℝ) * y.1 + (w₂ : ℝ) * y.2)| ≤ 3 * Real.sqrt 2 := by
  have : Countable Z2Subgroup := countable_Z2Subgroup
  have : DiscreteTopology Z2Subgroup := discreteTopology_Z2Subgroup
  let S : Set (ℝ × ℝ) := K ∩ (-K)
  have hconvS : Convex ℝ S := hconv.inter hconv.neg
  have hcompS : IsCompact S := hcomp.inter hcomp.neg
  have hsymS : ∀ x ∈ S, -x ∈ S := by
    rintro x ⟨hx1, hx2⟩; exact ⟨hx2, by simpa using hx1⟩
  have h0S : (0 : ℝ × ℝ) ∈ interior S := by
    rw [interior_inter]
    refine ⟨h0, ?_⟩
    have heq := (Homeomorph.neg (ℝ × ℝ)).image_interior K
    have h0neg : (0 : ℝ × ℝ) ∈ -interior K := by simpa using h0
    have hint_neg : interior (-K) = -interior K := by
      simpa [Set.image_neg_eq_neg] using heq.symm
    rwa [hint_neg]
  have hlattS : interior S ∩ Z2 = {0} := by
    ext x
    constructor
    · rintro ⟨hx, hxZ⟩
      exact hlatt ▸ ⟨(interior_mono inter_subset_left) hx, hxZ⟩
    · rintro rfl
      exact ⟨h0S, ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩⟩
  have hvolS_le : (volume S).toReal ≤ 4 := vol_symm_le_four hconvS hcompS hsymS h0S hlattS
  have hvolS_pos : 0 < (volume S).toReal := by
    have hne : (interior S).Nonempty := ⟨0, h0S⟩
    have hpos : 0 < volume S := lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset)
    exact ENNReal.toReal_pos hpos.ne' hcompS.measure_lt_top.ne
  have hmahler := mahler_2d_symm hconvS hcompS hsymS h0S
  have hvolP_ge : 2 ≤ (volume (polar S)).toReal := by nlinarith only [hmahler, hvolS_le, hvolS_pos]
  obtain ⟨hconvP, hcompP, hsymP, _⟩ := polar_props hcompS hsymS h0S
  have hrank : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  set P : Set (ℝ × ℝ) := Real.sqrt 2 • polar S
  have hvolP_big : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) * 2 ^ Module.finrank ℝ (ℝ × ℝ) ≤ volume P := by
    rw [volume_unitSquare, hrank, one_mul]
    rw [Measure.addHaar_smul_of_nonneg volume (Real.sqrt_nonneg 2) (polar S), hrank,
      Real.sq_sqrt (by norm_num)]
    have h2eq : ENNReal.ofReal 2 = 2 := by norm_num
    rw [h2eq]
    have h2 : (2 : ENNReal) ≤ volume (polar S) := by
      rw [← ENNReal.ofReal_toReal hcompP.measure_lt_top.ne]
      rw [← h2eq]
      exact ENNReal.ofReal_le_ofReal hvolP_ge
    calc (2 : ENNReal) ^ 2 = 2 * 2 := by ring
      _ ≤ 2 * volume (polar S) := by gcongr
  have hsymP' : ∀ x ∈ P, -x ∈ P := by
    rintro _ ⟨y, hy, rfl⟩; exact ⟨-y, hsymP y hy, smul_neg _ _⟩
  obtain ⟨u, hu_ne, hu_mem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      fundamentalDomain_Z2 hsymP' (hconvP.smul _) (hcompP.smul _) hvolP_big
  obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := u.2
  have hu_nz : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
    by_contra h
    push Not at h
    apply hu_ne
    apply Subtype.ext
    exact Prod.ext (by simp [hu₁, h.1]) (by simp [hu₂, h.2])
  set g : ℕ := Int.gcd u₁ u₂
  have hg_pos : 0 < g := by
    rcases hu_nz with h1 | h2
    · exact Int.gcd_pos_of_ne_zero_left u₂ h1
    · exact Int.gcd_pos_of_ne_zero_right u₁ h2
  set w₁ : ℤ := u₁ / (g : ℤ)
  set w₂ : ℤ := u₂ / (g : ℤ)
  have hg_dvd1 : (g : ℤ) ∣ u₁ := Int.gcd_dvd_left u₁ u₂
  have hg_dvd2 : (g : ℤ) ∣ u₂ := Int.gcd_dvd_right u₁ u₂
  have hu₁_eq : u₁ = (g : ℤ) * w₁ := (Int.mul_ediv_cancel' hg_dvd1).symm
  have hu₂_eq : u₂ = (g : ℤ) * w₂ := (Int.mul_ediv_cancel' hg_dvd2).symm
  have hgcd_one : Int.gcd w₁ w₂ = 1 := by
    have hmul : Int.gcd ((g : ℤ) * w₁) ((g : ℤ) * w₂) = g * Int.gcd w₁ w₂ := by
      rw [Int.gcd_mul_left]; simp
    have hEq : g * Int.gcd w₁ w₂ = g := by
      rw [← hmul, ← hu₁_eq, ← hu₂_eq]
    have hEq' : g * Int.gcd w₁ w₂ = g * 1 := by simpa using hEq
    exact Nat.eq_of_mul_eq_mul_left hg_pos hEq'
  have hbez := Int.gcd_eq_gcd_ab w₁ w₂
  rw [hgcd_one, Nat.cast_one] at hbez
  refine ⟨Int.gcdB w₁ w₂, -Int.gcdA w₁ w₂, w₁, w₂, ?_, ?_⟩
  · have hZ : Int.gcdB w₁ w₂ * w₂ - (-Int.gcdA w₁ w₂) * w₁ = 1 := by linarith
    exact_mod_cast hZ
  · obtain ⟨v, hvP, hvu⟩ := hu_mem
    have hu_bound : ∀ z ∈ S, |(u₁ : ℝ) * z.1 + (u₂ : ℝ) * z.2| ≤ Real.sqrt 2 := by
      intro z hz
      have h1 : v.1 * z.1 + v.2 * z.2 ≤ 1 := hvP z hz
      have h2 : v.1 * (-z).1 + v.2 * (-z).2 ≤ 1 := hvP (-z) (hsymS z hz)
      have hEq1 : (u₁ : ℝ) * z.1 + (u₂ : ℝ) * z.2 = Real.sqrt 2 * (v.1 * z.1 + v.2 * z.2) := by
        have hfst : Real.sqrt 2 * v.1 = (u₁ : ℝ) := by
          have := congrArg Prod.fst hvu; simpa [hu₁] using this
        have hsnd : Real.sqrt 2 * v.2 = (u₂ : ℝ) := by
          have := congrArg Prod.snd hvu; simpa [hu₂] using this
        rw [← hfst, ← hsnd]; ring
      rw [hEq1, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have habs : |v.1 * z.1 + v.2 * z.2| ≤ 1 := by
        rw [abs_le]; constructor <;> (simp only [Prod.fst_neg, Prod.snd_neg] at h2; linarith)
      nlinarith [Real.sqrt_nonneg 2]
    have hw_bound : ∀ z ∈ S, |(w₁ : ℝ) * z.1 + (w₂ : ℝ) * z.2| ≤ Real.sqrt 2 := by
      intro z hz
      have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
      have hEq : (u₁ : ℝ) * z.1 + (u₂ : ℝ) * z.2 = (g : ℝ) * ((w₁ : ℝ) * z.1 + (w₂ : ℝ) * z.2) := by
        have h1 : (u₁ : ℝ) = (g : ℝ) * (w₁ : ℝ) := by exact_mod_cast hu₁_eq
        have h2 : (u₂ : ℝ) = (g : ℝ) * (w₂ : ℝ) := by exact_mod_cast hu₂_eq
        rw [h1, h2]; ring
      have h := hu_bound z hz
      rw [hEq, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < g)] at h
      nlinarith [abs_nonneg ((w₁ : ℝ) * z.1 + (w₂ : ℝ) * z.2)]
    intro x hx y hy
    have hz : (3⁻¹ : ℝ) • (x - y) ∈ S := third_sub_mem_symm hconv hcomp h0 hcen hx hy
    have h := hw_bound _ hz
    have hEq : (w₁ : ℝ) * ((3⁻¹ : ℝ) • (x - y)).1 + (w₂ : ℝ) * ((3⁻¹ : ℝ) • (x - y)).2 =
        (3⁻¹ : ℝ) * (((w₁ : ℝ) * x.1 + (w₂ : ℝ) * x.2) - ((w₁ : ℝ) * y.1 + (w₂ : ℝ) * y.2)) := by
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3⁻¹)] at h
    linarith

lemma linEquiv2_int_preserves_Z2 (p q w₁ w₂ : ℤ)
    (hdet : (p : ℝ) * (w₂ : ℝ) - (q : ℝ) * (w₁ : ℝ) = 1) :
    (linEquiv2 (p : ℝ) (q : ℝ) (w₁ : ℝ) (w₂ : ℝ) hdet) '' Z2 = Z2 := by
  let e := linEquiv2 (p : ℝ) (q : ℝ) (w₁ : ℝ) (w₂ : ℝ) hdet
  ext z
  constructor
  · rintro ⟨x, ⟨⟨m, hm⟩, ⟨n, hn⟩⟩, rfl⟩
    refine ⟨⟨p * m + q * n, ?_⟩, ⟨w₁ * m + w₂ * n, ?_⟩⟩
    · simp [linEquiv2, hm, hn]
    · simp [linEquiv2, hm, hn]
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    refine ⟨⟨w₂ * m - q * n, ?_⟩, ⟨-w₁ * m + p * n, ?_⟩⟩
    · simp [e, linEquiv2, hm, hn]
    · simp [e, linEquiv2, hm, hn]

lemma ehrhart_2d_prod {K : Set (ℝ × ℝ)} (hconv : Convex ℝ K) (hcomp : IsCompact K)
    (h0 : (0 : ℝ × ℝ) ∈ interior K) (hlatt : interior K ∩ Z2 = {0}) (hcen : ∫ p in K, p = 0) :
    volume K ≤ ENNReal.ofReal ((9 : ℝ) / 2) := by
  obtain ⟨p, q, w₁, w₂, hdet, hwidth⟩ := exists_unimodular_short_width hconv hcomp h0 hlatt hcen
  let e₁ := linEquiv2 (p : ℝ) (q : ℝ) (w₁ : ℝ) (w₂ : ℝ) hdet
  obtain ⟨hconv1, hcomp1, h01, hcen1, hvol1⟩ :=
    linEquiv2_preserves_body (p : ℝ) (q : ℝ) (w₁ : ℝ) (w₂ : ℝ) hdet hconv hcomp h0 hcen
  have hlatt1 : interior (e₁ '' K) ∩ Z2 = {0} := by
    have hint : interior (e₁ '' K) = e₁ '' interior K := by
      simpa using (e₁.toContinuousLinearEquiv.toHomeomorph.image_interior K).symm
    rw [hint, ← linEquiv2_int_preserves_Z2 p q w₁ w₂ hdet, ← Set.image_inter e₁.injective, hlatt]
    simp
  have hwidth1 : ∀ x ∈ e₁ '' K, ∀ y ∈ e₁ '' K, |x.2 - y.2| ≤ 3 * Real.sqrt 2 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hwidth x hx y hy
  -- Ensure a <= b by possibly applying negation (-1, 0; 0, -1)
  have hfinal_of_le : ∀ {M : Set (ℝ × ℝ)}, Convex ℝ M → IsCompact M → (0 : ℝ × ℝ) ∈ interior M →
      interior M ∩ Z2 = {0} → ∫ p in M, p = 0 →
      (∀ x ∈ M, ∀ y ∈ M, |x.2 - y.2| ≤ 3 * Real.sqrt 2) →
      -sInf (Prod.snd '' M) ≤ sSup (Prod.snd '' M) →
      volume M ≤ ENNReal.ofReal ((9 : ℝ) / 2) := by
    intro M hconvM hcompM h0M hlattM hcenM hwM hab
    set a := -sInf (Prod.snd '' M)
    set b := sSup (Prod.snd '' M)
    obtain ⟨ha, hb, _, _, hL0, hconc⟩ := slice_props hconvM hcompM h0M
    obtain ⟨hint, hvol_eq, hcen_y⟩ := sliceLen_fubini hconvM hcompM h0M
    have hcen_snd : ∫ p in M, p.2 = 0 := by
      have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact (μ := volume) hcompM)
      simpa [hcenM] using h
    rw [hcen_snd] at hcen_y
    have hb2a : b ≤ 2 * a := hammer_1d ha hb hconc (fun y _ => ENNReal.toReal_nonneg) hL0 hint hcen_y.symm
    have hsum : a + b ≤ 9 / 2 := by
      have hcomp_snd : IsCompact (Prod.snd '' M) := hcompM.image continuous_snd
      have hne_snd : (Prod.snd '' M).Nonempty := ⟨0, ⟨0, interior_subset h0M, rfl⟩⟩
      obtain ⟨x_lo, hx_lo, hxlo_y⟩ := hcomp_snd.sInf_mem hne_snd
      obtain ⟨x_hi, hx_hi, hxhi_y⟩ := hcomp_snd.sSup_mem hne_snd
      have h1 := hwM x_hi hx_hi x_lo hx_lo
      rw [hxhi_y, hxlo_y] at h1
      have h2 : a + b ≤ 3 * Real.sqrt 2 := by
        have := le_trans (le_abs_self _) h1
        simp only [a, b]; linarith
      have h3 : 3 * Real.sqrt 2 ≤ 9 / 2 := by
        have hsq : (3 * Real.sqrt 2) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    have hL0_le : sliceLen M 0 ≤ 2 := sliceLen_zero_le_two hconvM h0M hlattM
    have hLm1 : 1 < a → sliceLen M (-1) ≤ 1 := fun ha1 => by
      have h := sliceLen_int_le_one hconvM hcompM h0M hlattM (k := -1) (by decide)
        (by simp only [Int.cast_neg, Int.cast_one]; linarith)
        (by simp only [Int.cast_neg, Int.cast_one]; linarith)
      simpa using h
    have hLp1 : 1 < b → sliceLen M 1 ≤ 1 := fun hb1 => by
      have h := sliceLen_int_le_one hconvM hcompM h0M hlattM (k := 1) (by decide)
        (by simp only [Int.cast_one]; linarith)
        (by simp only [Int.cast_one]; linarith)
      simpa using h
    have hint_le : ∫ y in (-a)..b, sliceLen M y ≤ 9 / 2 :=
      concave_integral_le_nine_halves ha hab hb2a hsum hconc
        (fun y _ => ENNReal.toReal_nonneg) hint hcen_y.symm hL0_le hLm1 hLp1
    rw [← hvol_eq] at hint_le
    rw [← ENNReal.ofReal_toReal hcompM.measure_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hint_le
  by_cases hab : -sInf (Prod.snd '' (e₁ '' K)) ≤ sSup (Prod.snd '' (e₁ '' K))
  · rw [← hvol1]
    exact hfinal_of_le hconv1 hcomp1 h01 hlatt1 hcen1 hwidth1 hab
  · push Not at hab
    let e₂ := linEquiv2 ((-1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) (by norm_num)
    obtain ⟨hconv2, hcomp2, h02, hcen2, hvol2⟩ :=
      linEquiv2_preserves_body ((-1 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((-1 : ℤ) : ℝ) (by norm_num)
        hconv1 hcomp1 h01 hcen1
    have hlatt2 : interior (e₂ '' (e₁ '' K)) ∩ Z2 = {0} := by
      have hint : interior (e₂ '' (e₁ '' K)) = e₂ '' interior (e₁ '' K) := by
        simpa using (e₂.toContinuousLinearEquiv.toHomeomorph.image_interior (e₁ '' K)).symm
      rw [hint, ← linEquiv2_int_preserves_Z2 (-1) 0 0 (-1) (by norm_num),
        ← Set.image_inter e₂.injective, hlatt1]
      simp
    have hwidth2 : ∀ x ∈ e₂ '' (e₁ '' K), ∀ y ∈ e₂ '' (e₁ '' K), |x.2 - y.2| ≤ 3 * Real.sqrt 2 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h := hwidth1 x hx y hy
      have hEq : (e₂ x).2 - (e₂ y).2 = -(x.2 - y.2) := by simp [e₂, linEquiv2]; ring
      rw [hEq, abs_neg]; exact h
    have hab2 : -sInf (Prod.snd '' (e₂ '' (e₁ '' K))) ≤ sSup (Prod.snd '' (e₂ '' (e₁ '' K))) := by
      have hImg : Prod.snd '' (e₂ '' (e₁ '' K)) = -(Prod.snd '' (e₁ '' K)) := by
        ext t
        rw [Set.mem_neg]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, by simp [e₂, linEquiv2]⟩
        · rintro ⟨x, hx, hx2⟩
          exact ⟨e₂ x, ⟨x, hx, rfl⟩, by simp [e₂, linEquiv2, hx2]⟩
      rw [hImg, Real.sInf_neg, Real.sSup_neg]
      linarith
    rw [← hvol1, ← hvol2]
    exact hfinal_of_le hconv2 hcomp2 h02 hlatt2 hcen2 hwidth2 hab2

end OMA.Ehrhart2D

theorem OMA.solution : OMA.R_wp_ehrhart_s_volume_conjecture_R1.H1 := by
  intro K hconv hcomp hne hlatt hcom
  open OMA.S_wp_ehrhart_s_volume_conjecture MeasureTheory Set OMA.Ehrhart2D in
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let K' : Set (ℝ × ℝ) := e '' K
  have hconv' : Convex ℝ K' := hconv.linear_image e.toLinearMap
  have hcomp' : IsCompact K' := hcomp.image e.continuous
  have hint_eq : interior K' = e '' interior K := by
    simpa [K'] using (e.toHomeomorph.image_interior K).symm
  have h0K : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K := by
    have : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior K ∩ integerLattice 2 := by rw [hlatt]; rfl
    exact this.1
  have h0' : (0 : ℝ × ℝ) ∈ interior K' := by
    rw [hint_eq]; exact ⟨0, h0K, map_zero e⟩
  have hlat_img : e '' integerLattice 2 = Z2 := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨v, hv, heq⟩
      obtain ⟨m, hm⟩ := hv 0
      obtain ⟨n, hn⟩ := hv 1
      have h1 : v 0 = x := congrArg Prod.fst heq
      have h2 : v 1 = y := congrArg Prod.snd heq
      exact ⟨⟨m, h1 ▸ hm⟩, ⟨n, h2 ▸ hn⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      refine ⟨e.symm (x, y), fun i => ?_, e.apply_symm_apply (x, y)⟩
      fin_cases i
      · exact ⟨m, by simpa [e] using hm⟩
      · exact ⟨n, by simpa [e] using hn⟩
  have hlatt' : interior K' ∩ Z2 = {0} := by
    rw [hint_eq, ← hlat_img, ← Set.image_inter e.injective, hlatt]
    simp
  have hvol_pos : 0 < volume K :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hne) (measure_mono interior_subset)
  have hvol_toReal_pos : 0 < (volume K).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hcomp.measure_lt_top.ne
  have hint_K_zero : ∫ x in K, x = 0 := by
    unfold centerOfMass at hcom
    have hinv_ne : (volume K).toReal⁻¹ ≠ 0 := inv_ne_zero hvol_toReal_pos.ne'
    exact (smul_eq_zero.mp hcom).resolve_left hinv_ne
  have hcen' : ∫ p in K', p = 0 := by
    rw [hmp.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    have hcomp_int : ∫ x in K, e x = e (∫ x in K, x) :=
      e.toContinuousLinearMap.integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact (μ := volume) hcomp)
    simpa [hint_K_zero] using hcomp_int
  have hvol_eq : volume K' = volume K := by
    have hpre : e ⁻¹' K' = K := Set.preimage_image_eq K e.injective
    have hmeas : MeasurableSet K' := hcomp'.measurableSet
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]
  rw [← hvol_eq]
  exact ehrhart_2d_prod hconv' hcomp' h0' hlatt' hcen'
