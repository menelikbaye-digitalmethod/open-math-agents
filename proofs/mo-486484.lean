import OMAStatements.S_mo_486484

open Filter MeasureTheory OMA.S_mo_486484
open scoped Topology

section Helpers

private noncomputable def bump (s : ℝ) : ℝ :=
  if 1 < s ∧ s < 2 then 64 * (s - 1) ^ 3 * (2 - s) ^ 3 else 0

private noncomputable def bump1 (s : ℝ) : ℝ :=
  if 1 < s ∧ s < 2 then 192 * (s - 1) ^ 2 * (2 - s) ^ 2 * (3 - 2 * s) else 0

private noncomputable def bump2 (s : ℝ) : ℝ :=
  if 1 < s ∧ s < 2 then
    384 * (s - 1) * (2 - s) * ((3 - 2 * s) ^ 2 - (s - 1) * (2 - s))
  else 0

private lemma bump_nonneg (s : ℝ) : 0 ≤ bump s := by
  unfold bump
  split_ifs with h
  · have h1 : 0 ≤ s - 1 := by linarith
    have h2 : 0 ≤ 2 - s := by linarith
    positivity
  · exact le_rfl

private lemma bump_le_one (s : ℝ) : bump s ≤ 1 := by
  unfold bump
  split_ifs with h
  · have hprod : 4 * ((s - 1) * (2 - s)) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 3)]
    have hnonneg : 0 ≤ (s - 1) * (2 - s) := by nlinarith
    have hle : (s - 1) * (2 - s) ≤ 1 / 4 := by linarith
    have hpow : ((s - 1) * (2 - s)) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hnonneg hle 3
    have heq : 64 * (s - 1) ^ 3 * (2 - s) ^ 3 = 64 * ((s - 1) * (2 - s)) ^ 3 := by ring
    rw [heq]
    nlinarith
  · norm_num

private lemma bump_three_halves : bump (3 / 2) = 1 := by
  unfold bump
  have h : (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 := by norm_num
  rw [if_pos h]
  norm_num

private lemma abs_bump1_le (s : ℝ) : |bump1 s| ≤ 192 := by
  unfold bump1
  split_ifs with h
  · rw [abs_le]
    have h1 : (s - 1) ^ 2 ≤ 1 := by nlinarith
    have h2 : (2 - s) ^ 2 ≤ 1 := by nlinarith
    have h12 : (s - 1) ^ 2 * (2 - s) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s - 1), sq_nonneg (2 - s)]
    have h12_nn : 0 ≤ (s - 1) ^ 2 * (2 - s) ^ 2 := by positivity
    constructor <;> nlinarith
  · norm_num

private lemma abs_bump2_le (s : ℝ) : |bump2 s| ≤ 768 := by
  unfold bump2
  split_ifs with h
  · rw [abs_le]
    have h1 : 0 ≤ (s - 1) * (2 - s) := by nlinarith
    have h2 : (s - 1) * (2 - s) ≤ 1 := by nlinarith
    have h3 : (3 - 2 * s) ^ 2 ≤ 1 := by nlinarith
    have h4 : -2 ≤ (3 - 2 * s) ^ 2 - (s - 1) * (2 - s) := by nlinarith [sq_nonneg (3 - 2 * s)]
    have h5 : (3 - 2 * s) ^ 2 - (s - 1) * (2 - s) ≤ 2 := by nlinarith
    constructor <;> nlinarith
  · norm_num

private lemma abs_bump_le_left (t : ℝ) : |bump t| ≤ 64 * |t - 1| ^ 2 := by
  unfold bump
  split_ifs with h
  · have ht1 : 0 ≤ t - 1 := by linarith
    have ht2 : 0 ≤ 2 - t := by linarith
    have h0 : 0 ≤ 64 * (t - 1) ^ 3 * (2 - t) ^ 3 := by positivity
    rw [abs_of_nonneg h0, abs_of_pos (by linarith : 0 < t - 1)]
    have h1 : (t - 1) ^ 3 ≤ (t - 1) ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have h2 : (2 - t) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (2 - t)]
    have h3 : 0 ≤ (t - 1) ^ 3 := by nlinarith [sq_nonneg (t - 1)]
    nlinarith
  · rw [abs_zero]; positivity

private lemma abs_bump_le_right (t : ℝ) : |bump t| ≤ 64 * |t - 2| ^ 2 := by
  unfold bump
  split_ifs with h
  · have ht1 : 0 ≤ t - 1 := by linarith
    have ht2 : 0 ≤ 2 - t := by linarith
    have h0 : 0 ≤ 64 * (t - 1) ^ 3 * (2 - t) ^ 3 := by positivity
    rw [abs_of_nonneg h0, abs_of_neg (by linarith : t - 2 < 0)]
    have h1 : (t - 1) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (t - 1)]
    have h2 : (2 - t) ^ 3 ≤ (2 - t) ^ 2 := by nlinarith [sq_nonneg (2 - t)]
    have h3 : 0 ≤ (2 - t) ^ 3 := by nlinarith [sq_nonneg (2 - t)]
    have h4 : (-(t - 2)) ^ 2 = (2 - t) ^ 2 := by ring
    rw [h4]
    nlinarith
  · rw [abs_zero]; positivity

private lemma abs_bump1_le_left (t : ℝ) : |bump1 t| ≤ 192 * |t - 1| ^ 2 := by
  unfold bump1
  split_ifs with h
  · rw [abs_of_pos (by linarith : 0 < t - 1), abs_le]
    have h1 : (2 - t) ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ (2 - t) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
    have h4 : (t - 1) ^ 2 * (2 - t) ^ 2 ≤ (t - 1) ^ 2 := by nlinarith
    have hnn : 0 ≤ (t - 1) ^ 2 * (2 - t) ^ 2 := by positivity
    constructor <;> nlinarith
  · rw [abs_zero]; positivity

private lemma abs_bump1_le_right (t : ℝ) : |bump1 t| ≤ 192 * |t - 2| ^ 2 := by
  unfold bump1
  split_ifs with h
  · rw [abs_of_neg (by linarith : t - 2 < 0), abs_le]
    have h1 : (t - 1) ^ 2 ≤ 1 := by nlinarith
    have h2 : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (2 - t) ^ 2 := sq_nonneg _
    have h4 : (t - 1) ^ 2 * (2 - t) ^ 2 ≤ (2 - t) ^ 2 := by nlinarith
    have hnn : 0 ≤ (t - 1) ^ 2 * (2 - t) ^ 2 := by positivity
    have h5 : (-(t - 2)) ^ 2 = (2 - t) ^ 2 := by ring
    rw [h5]
    constructor <;> nlinarith
  · rw [abs_zero]; positivity

private lemma abs_bump2_le_left (t : ℝ) : |bump2 t| ≤ 768 * |t - 1| := by
  unfold bump2
  split_ifs with h
  · rw [abs_of_pos (by linarith : 0 < t - 1), abs_le]
    have h1 : 0 ≤ (t - 1) * (2 - t) := by nlinarith
    have h2 : (t - 1) * (2 - t) ≤ t - 1 := by nlinarith
    have h3 : (3 - 2 * t) ^ 2 ≤ 1 := by nlinarith
    have h4 : -2 ≤ (3 - 2 * t) ^ 2 - (t - 1) * (2 - t) := by nlinarith [sq_nonneg (3 - 2 * t)]
    have h5 : (3 - 2 * t) ^ 2 - (t - 1) * (2 - t) ≤ 2 := by nlinarith
    constructor <;> nlinarith
  · rw [abs_zero]; positivity

private lemma abs_bump2_le_right (t : ℝ) : |bump2 t| ≤ 768 * |t - 2| := by
  unfold bump2
  split_ifs with h
  · rw [abs_of_neg (by linarith : t - 2 < 0), abs_le]
    have h1 : 0 ≤ (t - 1) * (2 - t) := by nlinarith
    have h2 : (t - 1) * (2 - t) ≤ 2 - t := by nlinarith
    have h3 : (3 - 2 * t) ^ 2 ≤ 1 := by nlinarith
    have h4 : -2 ≤ (3 - 2 * t) ^ 2 - (t - 1) * (2 - t) := by nlinarith [sq_nonneg (3 - 2 * t)]
    have h5 : (3 - 2 * t) ^ 2 - (t - 1) * (2 - t) ≤ 2 := by nlinarith
    constructor <;> nlinarith
  · rw [abs_zero]; positivity

private lemma hasDerivAt_zero_of_sq_bound {f : ℝ → ℝ} {a C : ℝ}
    (hfa : f a = 0) (hbound : ∀ t : ℝ, |f t| ≤ C * |t - a| ^ 2) :
    HasDerivAt f 0 a := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * |t - a|) (𝓝[≠] a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C * |t - a|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    have h0 : Tendsto (fun t : ℝ => C * |t - a|) (𝓝 a) (𝓝 0) := by
      simpa using (hc.continuousAt (x := a)).tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ a)
  have hsub : |t - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ht)
  rw [slope_def_field, hfa, sub_zero, Real.norm_eq_abs, abs_div]
  calc
    |f t| / |t - a| ≤ (C * |t - a| ^ 2) / |t - a| :=
      div_le_div_of_nonneg_right (hbound t) (abs_nonneg _)
    _ = C * |t - a| := by field_simp [hsub]

private lemma continuousAt_zero_of_lin_bound {f : ℝ → ℝ} {a C : ℝ}
    (hfa : f a = 0) (hbound : ∀ t : ℝ, |f t| ≤ C * |t - a|) :
    ContinuousAt f a := by
  rw [ContinuousAt, hfa, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * |t - a|) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => C * |t - a|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa using (hc.continuousAt (x := a)).tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _) (fun t => by simpa [Real.norm_eq_abs] using hbound t)

private lemma hasDerivAt_bump (s : ℝ) : HasDerivAt bump (bump1 s) s := by
  by_cases h1 : s < 1
  · have hev : bump =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with t (ht : t < 1)
      unfold bump; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    have hb1 : bump1 s = 0 := by unfold bump1; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    rw [hb1]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : s = 1
    · subst h2
      have hb : bump 1 = 0 := by unfold bump; simp
      have hb1 : bump1 1 = 0 := by unfold bump1; simp
      rw [hb1]
      exact hasDerivAt_zero_of_sq_bound hb abs_bump_le_left
    · by_cases h3 : s < 2
      · have hs : 1 < s ∧ s < 2 := ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), h3⟩
        have hev : bump =ᶠ[𝓝 s] fun t => 64 * (t - 1) ^ 3 * (2 - t) ^ 3 := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          unfold bump; rw [if_pos (Set.mem_Ioo.mp ht)]
        have hd1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 3) (3 * (s - 1) ^ 2 * 1) s :=
          ((hasDerivAt_id s).sub_const 1).pow 3
        have hd2 : HasDerivAt (fun t : ℝ => (2 - t) ^ 3) (3 * (2 - s) ^ 2 * (-1)) s :=
          (((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).pow 3).congr_deriv
            (by simp only [Pi.sub_apply, id_eq]; ring)
        have hdp := (hd1.const_mul 64).mul hd2
        have hval : (64 * (3 * (s - 1) ^ 2 * 1)) * (2 - s) ^ 3 +
            (64 * (s - 1) ^ 3) * (3 * (2 - s) ^ 2 * (-1)) = bump1 s := by
          unfold bump1; rw [if_pos hs]; ring
        exact (hdp.congr_deriv hval).congr_of_eventuallyEq hev
      · by_cases h4 : s = 2
        · subst h4
          have hb : bump 2 = 0 := by unfold bump; simp
          have hb1 : bump1 2 = 0 := by unfold bump1; simp
          rw [hb1]
          exact hasDerivAt_zero_of_sq_bound hb abs_bump_le_right
        · have hs : 2 < s := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hev : bump =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 2 < t)
            unfold bump; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
          have hb1 : bump1 s = 0 := by unfold bump1; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
          rw [hb1]
          exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump1 (s : ℝ) : HasDerivAt bump1 (bump2 s) s := by
  by_cases h1 : s < 1
  · have hev : bump1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with t (ht : t < 1)
      unfold bump1; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    have hb2 : bump2 s = 0 := by unfold bump2; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    rw [hb2]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases h2 : s = 1
    · subst h2
      have hb1 : bump1 1 = 0 := by unfold bump1; simp
      have hb2 : bump2 1 = 0 := by unfold bump2; simp
      rw [hb2]
      exact hasDerivAt_zero_of_sq_bound hb1 abs_bump1_le_left
    · by_cases h3 : s < 2
      · have hs : 1 < s ∧ s < 2 := ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), h3⟩
        have hev : bump1 =ᶠ[𝓝 s] fun t => 192 * (t - 1) ^ 2 * (2 - t) ^ 2 * (3 - 2 * t) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          unfold bump1; rw [if_pos (Set.mem_Ioo.mp ht)]
        have hd1 : HasDerivAt (fun t : ℝ => (t - 1) ^ 2) (2 * (s - 1) * 1) s :=
          (((hasDerivAt_id s).sub_const 1).pow 2).congr_deriv (by simp only [id_eq]; ring)
        have hd2 : HasDerivAt (fun t : ℝ => (2 - t) ^ 2) (2 * (2 - s) * (-1)) s :=
          (((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).pow 2).congr_deriv
            (by simp only [Pi.sub_apply, id_eq]; ring)
        have hd3 : HasDerivAt (fun t : ℝ => 3 - 2 * t) (-2) s :=
          ((hasDerivAt_const s (3 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)
        have hdp := ((hd1.const_mul 192).mul hd2).mul hd3
        have hval : ((192 * (2 * (s - 1) * 1)) * (2 - s) ^ 2 +
              (192 * (s - 1) ^ 2) * (2 * (2 - s) * (-1))) * (3 - 2 * s) +
            (192 * (s - 1) ^ 2 * (2 - s) ^ 2) * (-2) = bump2 s := by
          unfold bump2; rw [if_pos hs]; ring
        exact (hdp.congr_deriv (by simpa only [Pi.mul_apply] using hval)).congr_of_eventuallyEq hev
      · by_cases h4 : s = 2
        · subst h4
          have hb1 : bump1 2 = 0 := by unfold bump1; simp
          have hb2 : bump2 2 = 0 := by unfold bump2; simp
          rw [hb2]
          exact hasDerivAt_zero_of_sq_bound hb1 abs_bump1_le_right
        · have hs : 2 < s := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hev : bump1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 2 < t)
            unfold bump1; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
          have hb2 : bump2 s = 0 := by unfold bump2; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
          rw [hb2]
          exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bump2 : Continuous bump2 := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases h1 : s < 1
  · have hev : bump2 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with t (ht : t < 1)
      unfold bump2; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    exact continuousAt_const.congr hev.symm
  · by_cases h2 : s = 1
    · subst h2
      exact continuousAt_zero_of_lin_bound (by unfold bump2; simp) abs_bump2_le_left
    · by_cases h3 : s < 2
      · have hs : 1 < s ∧ s < 2 := ⟨lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), h3⟩
        have hev : bump2 =ᶠ[𝓝 s]
            fun t => 384 * (t - 1) * (2 - t) * ((3 - 2 * t) ^ 2 - (t - 1) * (2 - t)) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          unfold bump2; rw [if_pos (Set.mem_Ioo.mp ht)]
        have hc : Continuous
            (fun t : ℝ => 384 * (t - 1) * (2 - t) * ((3 - 2 * t) ^ 2 - (t - 1) * (2 - t))) := by
          fun_prop
        exact hc.continuousAt.congr hev.symm
      · by_cases h4 : s = 2
        · subst h4
          exact continuousAt_zero_of_lin_bound (by unfold bump2; simp) abs_bump2_le_right
        · have hs : 2 < s := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          have hev : bump2 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Ioi.mem_nhds hs] with t (ht : 2 < t)
            unfold bump2; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
          exact continuousAt_const.congr hev.symm

private lemma contDiff_bump : ContDiff ℝ 2 bump := by
  change ContDiff ℝ ((1 : ℕ) + 1 : WithTop ℕ∞) bump
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun s => (hasDerivAt_bump s).differentiableAt, ?_, ?_⟩
  · simp
  · have hder1 : deriv bump = bump1 := funext fun s => (hasDerivAt_bump s).deriv
    rw [hder1]
    change ContDiff ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) bump1
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_bump1 s).differentiableAt, ?_, ?_⟩
    · simp
    · have hder2 : deriv bump1 = bump2 := funext fun s => (hasDerivAt_bump1 s).deriv
      rw [hder2]
      simpa using (contDiff_zero (𝕜 := ℝ)).mpr continuous_bump2

private noncomputable def weyl (ω R : ℝ) (x : ℝ) : ℂ :=
  if x ≤ 0 then 0
  else (bump (Real.log x / Real.log R) : ℂ) *
    Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ))

private noncomputable def weyl1 (ω R : ℝ) (x : ℝ) : ℂ :=
  (((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) -
    Complex.I * (ω : ℂ) * (bump (Real.log x / Real.log R) : ℂ)) *
    ((x⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ))

private noncomputable def weyl2 (ω R : ℝ) (x : ℝ) : ℂ :=
  ((((bump2 (Real.log x / Real.log R) / (Real.log R) ^ 2 : ℝ) : ℂ) -
      Complex.I * (ω : ℂ) * ((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ)) -
    (1 + Complex.I * (ω : ℂ)) *
      (((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) -
        Complex.I * (ω : ℂ) * (bump (Real.log x / Real.log R) : ℂ))) *
    (((x ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ))

private lemma norm_exp_phase (ω t : ℝ) :
    ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (t : ℂ))‖ = 1 := by
  have heq : -(Complex.I * (ω : ℂ)) * (t : ℂ) = (((-(ω * t) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma weyl_eq_zero_of_le {ω R x : ℝ} (hR : Real.exp 1 < R) (hx : x ≤ R) :
    weyl ω R x = 0 := by
  unfold weyl
  split_ifs with hx0
  · rfl
  · have hx_pos : 0 < x := not_le.mp hx0
    have hlogR : 1 < Real.log R := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hR
      rwa [Real.log_exp] at h1
    have hlogx : Real.log x ≤ Real.log R := Real.log_le_log hx_pos hx
    have hdiv : Real.log x / Real.log R ≤ 1 := (div_le_one (by linarith)).mpr hlogx
    have hb : bump (Real.log x / Real.log R) = 0 := by
      unfold bump; rw [if_neg (fun ⟨h, _⟩ => by linarith)]
    simp [hb]

private lemma weyl_eq_zero_of_ge {ω R x : ℝ} (hR : Real.exp 1 < R) (hx : R ^ 2 ≤ x) :
    weyl ω R x = 0 := by
  have hR_pos : 0 < R := lt_trans (Real.exp_pos 1) hR
  have hlogR : 1 < Real.log R := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hR
    rwa [Real.log_exp] at h1
  have hx_pos : 0 < x := lt_of_lt_of_le (sq_pos_of_pos hR_pos) hx
  unfold weyl
  rw [if_neg (not_le.mpr hx_pos)]
  have hlogx : 2 * Real.log R ≤ Real.log x := by
    have h1 := Real.log_le_log (sq_pos_of_pos hR_pos) hx
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hdiv : 2 ≤ Real.log x / Real.log R := (le_div_iff₀ (by linarith)).mpr hlogx
  have hb : bump (Real.log x / Real.log R) = 0 := by
    unfold bump; rw [if_neg (fun ⟨_, h⟩ => by linarith)]
  simp [hb]

private lemma hasCompactSupport_weyl {ω R : ℝ} (hR : Real.exp 1 < R) :
    HasCompactSupport (weyl ω R) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Set.Icc R (R ^ 2)) isCompact_Icc
    fun x hx => ?_
  by_contra hnot
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · exact hx (weyl_eq_zero_of_le hR (le_of_lt h1))
  · exact hx (weyl_eq_zero_of_ge hR (le_of_lt h2))

private lemma hasDerivAt_weyl_pos {ω R x : ℝ} (hx : 0 < x) :
    HasDerivAt (weyl ω R) (weyl1 ω R x) x := by
  have hev : weyl ω R =ᶠ[𝓝 x] fun t =>
      (bump (Real.log t / Real.log R) : ℂ) *
        Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log t : ℂ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 0 < t)
    unfold weyl; rw [if_neg (not_le.mpr ht)]
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hdiv : HasDerivAt (fun t : ℝ => Real.log t / Real.log R) (x⁻¹ / Real.log R) x :=
    hlog.div_const (Real.log R)
  have hbump_r : HasDerivAt (fun t : ℝ => bump (Real.log t / Real.log R))
      (bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R)) x := by
    simpa [Function.comp_def] using (hasDerivAt_bump (Real.log x / Real.log R)).comp x hdiv
  have hbump_c : HasDerivAt (fun t : ℝ => (bump (Real.log t / Real.log R) : ℂ))
      ((bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) : ℝ) : ℂ) x :=
    hbump_r.ofReal_comp
  have hlog_c : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    hlog.ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log t : ℂ)))
      (Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) *
        (-(Complex.I * (ω : ℂ)) * ((x⁻¹ : ℝ) : ℂ))) x :=
    (hlog_c.const_mul (-(Complex.I * (ω : ℂ)))).cexp
  have hprod := hbump_c.mul hexp
  have hval : ((bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) +
      (bump (Real.log x / Real.log R) : ℂ) *
        (Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) *
          (-(Complex.I * (ω : ℂ)) * ((x⁻¹ : ℝ) : ℂ))) = weyl1 ω R x := by
    unfold weyl1
    push_cast
    ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq hev

private lemma hasDerivAt_weyl1_pos {ω R x : ℝ} (hx : 0 < x) :
    HasDerivAt (weyl1 ω R) (weyl2 ω R x) x := by
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hdiv : HasDerivAt (fun t : ℝ => Real.log t / Real.log R) (x⁻¹ / Real.log R) x :=
    hlog.div_const (Real.log R)
  have hb0_r : HasDerivAt (fun t : ℝ => bump (Real.log t / Real.log R))
      (bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R)) x := by
    simpa [Function.comp_def] using (hasDerivAt_bump (Real.log x / Real.log R)).comp x hdiv
  have hb0 : HasDerivAt (fun t : ℝ => (bump (Real.log t / Real.log R) : ℂ))
      ((bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) : ℝ) : ℂ) x :=
    hb0_r.ofReal_comp
  have hb1_r : HasDerivAt (fun t : ℝ => bump1 (Real.log t / Real.log R))
      (bump2 (Real.log x / Real.log R) * (x⁻¹ / Real.log R)) x := by
    simpa [Function.comp_def] using (hasDerivAt_bump1 (Real.log x / Real.log R)).comp x hdiv
  have hb1 : HasDerivAt (fun t : ℝ => ((bump1 (Real.log t / Real.log R) / Real.log R : ℝ) : ℂ))
      ((bump2 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) / Real.log R : ℝ) : ℂ) x :=
    (hb1_r.div_const (Real.log R)).ofReal_comp
  have hA : HasDerivAt
      (fun t : ℝ => ((bump1 (Real.log t / Real.log R) / Real.log R : ℝ) : ℂ) -
        Complex.I * (ω : ℂ) * (bump (Real.log t / Real.log R) : ℂ))
      (((bump2 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) / Real.log R : ℝ) : ℂ) -
        Complex.I * (ω : ℂ) * ((bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) : ℝ) : ℂ)) x :=
    hb1.sub (hb0.const_mul (Complex.I * (ω : ℂ)))
  have hinv : HasDerivAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) ((-(x ^ 2)⁻¹ : ℝ) : ℂ) x :=
    (hasDerivAt_inv hx.ne').ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log t : ℂ)))
      (Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) *
        (-(Complex.I * (ω : ℂ)) * ((x⁻¹ : ℝ) : ℂ))) x :=
    ((hlog.ofReal_comp).const_mul (-(Complex.I * (ω : ℂ)))).cexp
  have hprod := (hA.mul hinv).mul hexp
  have hval :
      ((((bump2 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) / Real.log R : ℝ) : ℂ) -
            Complex.I * (ω : ℂ) * ((bump1 (Real.log x / Real.log R) * (x⁻¹ / Real.log R) : ℝ) : ℂ)) *
          ((x⁻¹ : ℝ) : ℂ) +
        (((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) -
            Complex.I * (ω : ℂ) * (bump (Real.log x / Real.log R) : ℂ)) *
          ((-(x ^ 2)⁻¹ : ℝ) : ℂ)) *
        Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) +
      (((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) -
          Complex.I * (ω : ℂ) * (bump (Real.log x / Real.log R) : ℂ)) *
        ((x⁻¹ : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) *
          (-(Complex.I * (ω : ℂ)) * ((x⁻¹ : ℝ) : ℂ))) = weyl2 ω R x := by
    unfold weyl2
    have hsq : ((x : ℂ) ^ 2)⁻¹ = (x : ℂ)⁻¹ * (x : ℂ)⁻¹ := by
      rw [sq, mul_inv]
    push_cast
    rw [hsq]
    ring
  exact hprod.congr_deriv (by simpa only [Pi.mul_apply] using hval)

private lemma contDiff_weyl {ω R : ℝ} (hR : Real.exp 1 < R) :
    ContDiff ℝ 2 (weyl ω R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hR_pos : 0 < R := lt_trans (Real.exp_pos 1) hR
  by_cases hx : x < R
  · have hev : weyl ω R =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t (ht : t < R)
      exact weyl_eq_zero_of_le hR (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx_pos : 0 < x := lt_of_lt_of_le hR_pos (not_lt.mp hx)
    have hev : weyl ω R =ᶠ[𝓝 x] fun t =>
        (bump (Real.log t / Real.log R) : ℂ) *
          Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log t : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t (ht : 0 < t)
      unfold weyl; rw [if_neg (not_le.mpr ht)]
    have hlog : ContDiffAt ℝ 2 Real.log x := Real.contDiffAt_log.mpr hx_pos.ne'
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ => (bump (Real.log t / Real.log R) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (contDiff_bump.contDiffAt.comp x (hlog.div_const (Real.log R)))
    have h2 : ContDiffAt ℝ 2
        (fun t : ℝ => Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log t : ℂ))) x :=
      Complex.contDiff_exp.contDiffAt.comp x
        (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hlog))
    exact (h1.mul h2).congr_of_eventuallyEq hev

private lemma norm_weyl_le_one (ω R x : ℝ) : ‖weyl ω R x‖ ≤ 1 := by
  unfold weyl
  split_ifs
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg _), norm_exp_phase, mul_one]
    exact bump_le_one _

private lemma norm_weyl_peak {ω R : ℝ} (hR : Real.exp 1 < R) :
    ‖weyl ω R (Real.exp ((3 / 2 : ℝ) * Real.log R))‖ = 1 := by
  have hlogR : 1 < Real.log R := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hR
    rwa [Real.log_exp] at h1
  have hlogR_ne : Real.log R ≠ 0 := by linarith
  unfold weyl
  rw [if_neg (not_le.mpr (Real.exp_pos _)), Real.log_exp]
  have hdiv : (3 / 2 : ℝ) * Real.log R / Real.log R = 3 / 2 := by
    field_simp [hlogR_ne]
  rw [hdiv, bump_three_halves, Complex.ofReal_one, one_mul, norm_exp_phase]

private lemma eLpNorm_weyl_eq_one {ω R : ℝ} (hR : Real.exp 1 < R) :
    eLpNorm (weyl ω R) ⊤ (volume : Measure ℝ) = 1 := by
  apply le_antisymm
  · have h := eLpNorm_le_of_ae_bound (μ := (volume : Measure ℝ)) (p := ⊤) (C := 1)
      (ae_of_all _ (norm_weyl_le_one ω R))
    simpa using h
  · by_contra hge
    have hlt : eLpNorm (weyl ω R) ⊤ (volume : Measure ℝ) < 1 := lt_of_not_ge hge
    let x₀ : ℝ := Real.exp ((3 / 2 : ℝ) * Real.log R)
    let U : Set ℝ := {x : ℝ | eLpNorm (weyl ω R) ⊤ (volume : Measure ℝ) < ‖weyl ω R x‖ₑ}
    have hcont : Continuous (fun x : ℝ => ‖weyl ω R x‖ₑ) :=
      continuous_enorm.comp (contDiff_weyl hR).continuous
    have hopen : IsOpen U := isOpen_Ioi.preimage hcont
    have hx₀ : x₀ ∈ U := by
      show eLpNorm (weyl ω R) ⊤ (volume : Measure ℝ) < ‖weyl ω R x₀‖ₑ
      have he : ‖weyl ω R x₀‖ₑ = 1 := by
        rw [← ofReal_norm, norm_weyl_peak hR, ENNReal.ofReal_one]
      rwa [he]
    have hpos : 0 < (volume : Measure ℝ) U := hopen.measure_pos volume ⟨x₀, hx₀⟩
    have hae : ∀ᵐ x : ℝ ∂(volume : Measure ℝ),
        ‖weyl ω R x‖ₑ ≤ eLpNorm (weyl ω R) ⊤ (volume : Measure ℝ) := by
      simpa [eLpNorm_exponent_top] using ae_le_eLpNormEssSup (f := weyl ω R) (μ := (volume : Measure ℝ))
    have hzero : (volume : Measure ℝ) U = 0 := by
      rw [ae_iff] at hae
      refine measure_mono_null (fun x hx => ?_) hae
      exact not_le.mpr hx
    exact hpos.ne' hzero

private lemma norm_ou_sub_weyl_le {ω R : ℝ} (hR : Real.exp 1 < R) (x : ℝ) :
    ‖ornsteinUhlenbeck (weyl ω R) x - (Complex.I * (ω : ℂ)) * weyl ω R x‖ ≤
      192 / Real.log R + (768 + |ω| * 192 + (1 + |ω|) * (192 + |ω|)) / R ^ 2 := by
  have hR_pos : 0 < R := lt_trans (Real.exp_pos 1) hR
  have hlogR : 1 < Real.log R := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hR
    rwa [Real.log_exp] at h1
  have hC_nn : 0 ≤ 768 + |ω| * 192 + (1 + |ω|) * (192 + |ω|) := by positivity
  by_cases hxR : x < R
  · have hev : weyl ω R =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [isOpen_Iio.mem_nhds hxR] with t (ht : t < R)
      exact weyl_eq_zero_of_le hR (le_of_lt ht)
    have h0 : weyl ω R x = 0 := weyl_eq_zero_of_le hR (le_of_lt hxR)
    have hd1 : deriv (weyl ω R) x = 0 := by
      rw [hev.deriv_eq, deriv_const]
    have hd2 : iteratedDeriv 2 (weyl ω R) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hev1 : deriv (weyl ω R) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_Iio.mem_nhds hxR] with t (ht : t < R)
        have hevt : weyl ω R =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
          filter_upwards [isOpen_Iio.mem_nhds ht] with y (hy : y < R)
          exact weyl_eq_zero_of_le hR (le_of_lt hy)
        rw [hevt.deriv_eq, deriv_const]
      rw [hev1.deriv_eq, deriv_const]
    rw [ornsteinUhlenbeck, h0, hd1, hd2]
    simp only [mul_zero, sub_zero, norm_zero]
    positivity
  · have hx_ge : R ≤ x := not_lt.mp hxR
    have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx_ge
    have hd1 : deriv (weyl ω R) x = weyl1 ω R x := (hasDerivAt_weyl_pos hx_pos).deriv
    have hev1 : deriv (weyl ω R) =ᶠ[𝓝 x] weyl1 ω R := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t (ht : 0 < t)
      exact (hasDerivAt_weyl_pos ht).deriv
    have hd2 : iteratedDeriv 2 (weyl ω R) x = weyl2 ω R x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq]
      exact (hasDerivAt_weyl1_pos hx_pos).deriv
    rw [ornsteinUhlenbeck, hd1, hd2]
    have hfirst : -((x : ℂ) * weyl1 ω R x) - (Complex.I * (ω : ℂ)) * weyl ω R x =
        -((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) := by
      unfold weyl weyl1
      rw [if_neg (not_le.mpr hx_pos)]
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      push_cast
      field_simp [hx_ne]
      ring
    have hrewrite : weyl2 ω R x - (x : ℂ) * weyl1 ω R x - (Complex.I * (ω : ℂ)) * weyl ω R x =
        -((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ)) + weyl2 ω R x := by
      calc
        weyl2 ω R x - (x : ℂ) * weyl1 ω R x - (Complex.I * (ω : ℂ)) * weyl ω R x
            = (-((x : ℂ) * weyl1 ω R x) - (Complex.I * (ω : ℂ)) * weyl ω R x) + weyl2 ω R x := by ring
        _ = _ := by rw [hfirst]
    rw [hrewrite]
    have hnorm1 : ‖-((bump1 (Real.log x / Real.log R) / Real.log R : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (ω : ℂ)) * (Real.log x : ℂ))‖ ≤ 192 / Real.log R := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (by linarith : 0 < Real.log R), norm_exp_phase, mul_one]
      exact div_le_div_of_nonneg_right (abs_bump1_le _) (by linarith)
    have hnorm2 : ‖weyl2 ω R x‖ ≤ (768 + |ω| * 192 + (1 + |ω|) * (192 + |ω|)) / R ^ 2 := by
      unfold weyl2
      set s : ℝ := Real.log x / Real.log R
      set L : ℝ := Real.log R
      have hL1 : 1 < L := hlogR
      have hL_pos : 0 < L := by linarith
      have hb0 : ‖(bump s : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (bump_nonneg s)]
        exact bump_le_one s
      have hb1 : ‖((bump1 s / L : ℝ) : ℂ)‖ ≤ 192 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hL_pos]
        calc
          |bump1 s| / L ≤ 192 / L := div_le_div_of_nonneg_right (abs_bump1_le s) hL_pos.le
          _ ≤ 192 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hL1.le
          _ = 192 := div_one _
      have hb2 : ‖((bump2 s / L ^ 2 : ℝ) : ℂ)‖ ≤ 768 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hL_pos)]
        have hL2 : 1 ≤ L ^ 2 := by nlinarith
        calc
          |bump2 s| / L ^ 2 ≤ 768 / L ^ 2 :=
            div_le_div_of_nonneg_right (abs_bump2_le s) (sq_nonneg L)
          _ ≤ 768 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hL2
          _ = 768 := div_one _
      have hIω : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1Iω : ‖(1 : ℂ) + Complex.I * (ω : ℂ)‖ ≤ 1 + |ω| := by
        calc
          ‖(1 : ℂ) + Complex.I * (ω : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (ω : ℂ)‖ := norm_add_le _ _
          _ = 1 + |ω| := by rw [norm_one, hIω]
      have hA : ‖((bump1 s / L : ℝ) : ℂ) - Complex.I * (ω : ℂ) * (bump s : ℂ)‖ ≤ 192 + |ω| := by
        calc
          ‖((bump1 s / L : ℝ) : ℂ) - Complex.I * (ω : ℂ) * (bump s : ℂ)‖
              ≤ ‖((bump1 s / L : ℝ) : ℂ)‖ + ‖Complex.I * (ω : ℂ) * (bump s : ℂ)‖ := norm_sub_le _ _
          _ = ‖((bump1 s / L : ℝ) : ℂ)‖ + |ω| * ‖(bump s : ℂ)‖ := by rw [norm_mul, hIω]
          _ ≤ 192 + |ω| * 1 := add_le_add hb1 (mul_le_mul_of_nonneg_left hb0 (abs_nonneg ω))
          _ = 192 + |ω| := by rw [mul_one]
      have hnum : ‖(((bump2 s / L ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ) * ((bump1 s / L : ℝ) : ℂ)) -
            (1 + Complex.I * (ω : ℂ)) * (((bump1 s / L : ℝ) : ℂ) - Complex.I * (ω : ℂ) * (bump s : ℂ))‖ ≤
          768 + |ω| * 192 + (1 + |ω|) * (192 + |ω|) := by
        have ht1 : ‖((bump2 s / L ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ) * ((bump1 s / L : ℝ) : ℂ)‖ ≤
            768 + |ω| * 192 := by
          calc
            ‖((bump2 s / L ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ) * ((bump1 s / L : ℝ) : ℂ)‖
                ≤ ‖((bump2 s / L ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * (ω : ℂ) * ((bump1 s / L : ℝ) : ℂ)‖ :=
                  norm_sub_le _ _
            _ = ‖((bump2 s / L ^ 2 : ℝ) : ℂ)‖ + |ω| * ‖((bump1 s / L : ℝ) : ℂ)‖ := by rw [norm_mul, hIω]
            _ ≤ 768 + |ω| * 192 := add_le_add hb2 (mul_le_mul_of_nonneg_left hb1 (abs_nonneg ω))
        have ht2 : ‖(1 + Complex.I * (ω : ℂ)) *
              (((bump1 s / L : ℝ) : ℂ) - Complex.I * (ω : ℂ) * (bump s : ℂ))‖ ≤
            (1 + |ω|) * (192 + |ω|) := by
          rw [norm_mul]
          exact mul_le_mul h1Iω hA (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
      have hx2 : ‖(((x ^ 2)⁻¹ : ℝ) : ℂ)‖ ≤ (R ^ 2)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_anti₀ (sq_pos_of_pos hR_pos) (pow_le_pow_left₀ hR_pos.le hx_ge 2)
      rw [norm_mul, norm_mul, norm_exp_phase, mul_one, div_eq_mul_inv]
      exact mul_le_mul hnum hx2 (norm_nonneg _) hC_nn
    exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)

private lemma imaginary_in_approx_point_spectrum (ω : ℝ) :
    inApproxPointSpectrum (Complex.I * (ω : ℂ)) := by
  intro ε hε
  let C : ℝ := 768 + |ω| * 192 + (1 + |ω|) * (192 + |ω|)
  have hC_pos : 0 < C := by positivity
  let R : ℝ := max (Real.exp (384 / ε + 2)) (Real.sqrt (2 * C / ε) + 2)
  have hR_exp : Real.exp (384 / ε + 2) ≤ R := le_max_left _ _
  have hR_sqrt : Real.sqrt (2 * C / ε) + 2 ≤ R := le_max_right _ _
  have hR : Real.exp 1 < R := by
    refine lt_of_lt_of_le ?_ hR_exp
    have hpos : 0 < 384 / ε := by positivity
    exact Real.exp_lt_exp.mpr (by linarith)
  have hlogR_gt : 384 / ε < Real.log R := by
    have h1 := Real.log_le_log (Real.exp_pos _) hR_exp
    rw [Real.log_exp] at h1
    linarith
  have hR_gt_sqrt : Real.sqrt (2 * C / ε) < R := by linarith
  have hR2_gt : 2 * C / ε < R ^ 2 := by
    have hsq : Real.sqrt (2 * C / ε) ^ 2 < R ^ 2 :=
      pow_lt_pow_left₀ hR_gt_sqrt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hterm1 : 192 / Real.log R < ε / 2 := by
    have hlog_pos : 0 < Real.log R := lt_trans (by positivity) hlogR_gt
    rw [div_lt_iff₀ hlog_pos]
    have hmul : 384 < Real.log R * ε := (div_lt_iff₀ hε).mp hlogR_gt
    linarith
  have hterm2 : C / R ^ 2 < ε / 2 := by
    have hR2_pos : 0 < R ^ 2 := lt_trans (by positivity) hR2_gt
    rw [div_lt_iff₀ hR2_pos]
    have hmul : 2 * C < R ^ 2 * ε := (div_lt_iff₀ hε).mp hR2_gt
    linarith
  let B : ℝ := 192 / Real.log R + C / R ^ 2
  have hB_lt : B < ε := by dsimp [B]; linarith
  refine ⟨weyl ω R, contDiff_weyl hR, hasCompactSupport_weyl hR, eLpNorm_weyl_eq_one hR, ?_⟩
  have hle : eLpNorm (fun x : ℝ => ornsteinUhlenbeck (weyl ω R) x - (Complex.I * (ω : ℂ)) * weyl ω R x)
      ⊤ (volume : Measure ℝ) ≤ ENNReal.ofReal B := by
    simpa [B, C] using eLpNorm_le_of_ae_bound (μ := (volume : Measure ℝ)) (p := ⊤)
      (ae_of_all _ (norm_ou_sub_weyl_le (ω := ω) hR))
  exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hB_lt)

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486484.main := by
  refine ⟨?_, imaginary_in_approx_point_spectrum, ?_⟩
  · intro x
    unfold ornsteinUhlenbeck
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun _ : ℝ => (1 : ℂ)) = fun _ => 0 := funext fun _ => deriv_const _ _
    rw [h1, deriv_const]
    simp
  · intro δ hδ
    refine ⟨Complex.I * ((δ / 2 : ℝ) : ℂ), ?_, ?_, imaginary_in_approx_point_spectrum (δ / 2)⟩
    · refine mul_ne_zero Complex.I_ne_zero ?_
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
