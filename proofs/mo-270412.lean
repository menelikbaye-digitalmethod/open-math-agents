import OMAStatements.S_mo_270412

open OMA.S_mo_270412 Filter Set
open scoped Topology

private lemma sinc_zero' : sinc 0 = 1 := by simp [sinc, dslope_same]

private lemma sinc_entire : Differentiable ℂ sinc := by
  apply differentiableOn_univ.mp
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_sin.differentiableOn

private lemma sin_cos_bounds (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| ∧ ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h₁ : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    simpa [Complex.norm_exp] using Real.exp_le_exp.mpr (neg_le_abs z.im)
  have h₂ : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    simpa [Complex.norm_exp] using Real.exp_le_exp.mpr (le_abs_self z.im)
  rw [neg_mul] at h₂
  constructor
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
    norm_num
    linarith [norm_sub_le (Complex.exp (-(z * Complex.I))) (Complex.exp (z * Complex.I))]
  · rw [Complex.cos, norm_div]
    norm_num
    linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-(z * Complex.I)))]

private lemma sinc_bounds (z : ℂ) :
    ‖sinc z‖ ≤ Real.exp |z.im| ∧ ‖sinc z‖ * |z.re| ≤ Real.exp |z.im| := by
  by_cases hz : z = 0
  · simp [hz, sinc_zero']
  have h : z * sinc z = Complex.sin z := by simpa [sinc] using sub_smul_dslope Complex.sin 0 z
  have hquot : Complex.sin z / z = sinc z := by rw [← h]; field_simp
  have hi : (∫ t : ℝ in 0..1, Complex.cos (z * t)) = sinc z := by
    simpa [hquot] using integral_cos_mul_complex hz 0 1
  constructor
  · rw [← hi]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |z.im|) ?_).trans_eq
    · simp
    · intro t ht
      have ht' : 0 < t ∧ t ≤ 1 := by simpa using ht
      apply (sin_cos_bounds _).2.trans
      apply Real.exp_le_exp.mpr
      simpa [Complex.mul_im, abs_mul, abs_of_pos ht'.1] using
        mul_le_of_le_one_right (abs_nonneg z.im) ht'.2
  · calc
      ‖sinc z‖ * |z.re| ≤ ‖sinc z‖ * ‖z‖ := by gcongr; exact Complex.abs_re_le_norm z
      _ = ‖Complex.sin z‖ := by rw [← h, norm_mul, mul_comm]
      _ ≤ _ := (sin_cos_bounds z).1

private noncomputable abbrev weight (k : ℕ) : ℝ := (1/2 : ℝ)^k
private noncomputable def factor (k : ℕ) (z : ℂ) := sinc ((weight k : ℂ) * z)
private lemma factor_entire (k : ℕ) : Differentiable ℂ (factor k) :=
  sinc_entire.comp (by fun_prop)

private lemma local_product (R : ℝ) (hR : 0 < R) :
    HasProdLocallyUniformlyOn factor F (Metric.ball 0 R) := by
  obtain ⟨D, hD, hbound⟩ := (sinc_entire 0).isBigO_sub.exists_pos
  have hb : ∀ᶠ z : ℂ in 𝓝 0, ‖sinc z - 1‖ ≤ D * ‖z‖ := by simpa [sinc_zero'] using hbound.bound
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hb
  have hlim : Tendsto (fun k : ℕ => weight k * R) atTop (𝓝 0) := by
    simpa only [weight, zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const R
  have hsum : Summable (fun k : ℕ => D * (weight k * R)) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right R).mul_left D
  have hu : ∀ᶠ k : ℕ in atTop, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖factor k z - 1‖ ≤ D * (weight k * R) := by
    filter_upwards [hlim.eventually_lt_const hδ] with k hk z hz
    have hw : 0 ≤ weight k := by dsimp [weight]; positivity
    have he : ‖(weight k : ℂ) * z‖ ≤ weight k * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      have hz' : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
      exact mul_le_mul_of_nonneg_left hz'.le hw
    have hm : (weight k : ℂ) * z ∈ Metric.ball (0 : ℂ) δ := by simpa [Metric.mem_ball] using he.trans_lt hk
    exact (hball hm).trans (mul_le_mul_of_nonneg_left he hD.le)
  have reduce (w : ℂ) : 1 + (w - 1) = w := by ring
  have hp :=
    (Summable.hasProdLocallyUniformlyOn_nat_one_add (f := fun k z => factor k z - 1)
      Metric.isOpen_ball hsum hu (fun k => ((factor_entire k).continuous.sub continuous_const).continuousOn))
  simp only [reduce] at hp
  convert! hp using 1

private lemma has_product (z : ℂ) : HasProd (fun k => factor k z) (F z) :=
  (local_product (‖z‖ + 1) (by positivity)).hasProd (by simp)

private lemma growth (z : ℂ) : ‖F z‖ ≤ Real.exp (2 * |z.im|) := by
  apply le_of_tendsto ((has_product z).norm) (Filter.Eventually.of_forall ?_)
  intro s
  calc
    _ ≤ ∏ k ∈ s, Real.exp (weight k * |z.im|) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => ?_)
      simpa only [factor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add, add_zero, abs_mul, abs_of_nonneg (show 0 ≤ weight k by dsimp [weight]; positivity)]
        using (sinc_bounds ((weight k : ℂ) * z)).1
    _ = Real.exp ((∑ k ∈ s, weight k) * |z.im|) := by rw [Finset.sum_mul, Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      gcongr
      have hs : HasSum weight 2 := by
        convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1 <;> norm_num
      rw [← hs.tsum_eq]
      exact hs.summable.sum_le_tsum s (fun k _ => by dsimp [weight]; positivity)

private lemma recur (z : ℂ) : F z = sinc z * F ((1/2 : ℂ) * z) := by
  have ht : (fun k : ℕ => factor (k+1) z) = (fun k => factor k ((1/2 : ℂ) * z)) := by
    funext k
    apply congrArg sinc
    change ((↑((1/2 : ℝ)^(k+1)) : ℂ) * z) = (↑((1/2 : ℝ)^k) : ℂ) * ((1/2 : ℂ) * z)
    push_cast
    ring
  have hm : Multipliable (fun k : ℕ => factor (k+1) z) := by
    rw [ht]
    exact (has_product ((1/2 : ℂ) * z)).multipliable
  change (∏' k, factor k z) = _
  calc
    _ = factor 0 z * ∏' k : ℕ, factor (k+1) z := tprod_eq_zero_mul' (f := fun k : ℕ => factor k z) hm
    _ = _ := ?_
  rw [ht]
  have hz : factor 0 z = sinc z := by simp [factor, weight]
  rw [hz]
  rfl

private lemma rapid (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ,
    ‖F z‖ * |z.re| ^ n ≤ C * Real.exp (2 * |z.im|) := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun z => by simpa using growth z⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨2^n * C, by positivity, fun z => ?_⟩
    let w : ℂ := (1 / 2 : ℂ) * z
    have hre : |z.re| = 2 * |w.re| := by simp [w, Complex.mul_re, abs_mul]
    have him : 2 * |w.im| = |z.im| := by simp [w, Complex.mul_im, abs_mul]
    calc
      ‖F z‖ * |z.re| ^ (n+1) =
          (‖sinc z‖ * |z.re|) * (2^n * (‖F w‖ * |w.re|^n)) := by
            rw [recur, norm_mul, pow_succ]
            nth_rw 1 [hre]
            rw [mul_pow]; ring
      _ ≤ Real.exp |z.im| * (2^n * (C * Real.exp (2 * |w.im|))) := by
            exact mul_le_mul (sinc_bounds z).2 (mul_le_mul_of_nonneg_left (h w) (by positivity))
              (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [him, two_mul, Real.exp_add]; ring

theorem OMA.solution : type_of% @OMA.S_mo_270412.main := by
  refine ⟨by simp [F, sinc_zero'], ?_, 2, by norm_num, ?_⟩
  · intro z
    let R := ‖z‖ + 1
    have hz : z ∈ Metric.ball (0 : ℂ) R := by simp [R]
    apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds hz)
    apply (local_product R (by dsimp [R]; positivity)).differentiableOn _ Metric.isOpen_ball
    exact .of_forall fun s => by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (s := Metric.ball (0 : ℂ) R) (u := s) (fun k _ => (factor_entire k).differentiableOn)
  · intro n
    obtain ⟨C, hC, h⟩ := rapid n
    refine ⟨1 + C, by positivity, fun z => ?_⟩
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [growth z, h z]
