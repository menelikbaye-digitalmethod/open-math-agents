import OMAStatements.S_mo_208083

open OMA.S_mo_208083

private lemma periodic_deriv {f : ℝ → ℝ} {a : ℝ} (hper : Function.Periodic f a) :
    Function.Periodic (deriv f) a := by
  intro x
  rw [← deriv_comp_add_const f a x]
  simp only [show (fun y => f (y + a)) = f from funext hper]

private lemma periodic_zsmul_sub {f : ℝ → ℝ} {a : ℝ} (hper : Function.Periodic f a)
    (k : ℤ) (x : ℝ) : f (x - k * a) = f x := by
  simpa [sub_eq_add_neg, neg_mul] using hper.int_mul (-k) x

private lemma exists_mem_Ico_ne_zero {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hper : Function.Periodic f a) (hex : ∃ x, f x ≠ 0) :
    ∃ y ∈ Set.Ico 0 a, f y ≠ 0 := by
  obtain ⟨x, hx⟩ := hex
  let k : ℤ := ⌊x / a⌋
  refine ⟨x - k * a, ⟨?_, ?_⟩, ?_⟩
  · have hk : (k : ℝ) * a ≤ x := (le_div_iff₀ ha).mp (Int.floor_le (x / a))
    linarith
  · have hk : x < ((k : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x / a))
    linarith
  · rw [periodic_zsmul_sub hper k x]
    exact hx

private lemma integral_sq_pos {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Continuous f) (hper : Function.Periodic f a) (hex : ∃ x, f x ≠ 0) :
    0 < ∫ x in (0 : ℝ)..a, f x ^ 2 := by
  obtain ⟨y, hy, hy_ne⟩ := exists_mem_Ico_ne_zero ha hper hex
  exact intervalIntegral.integral_pos ha (hf.pow 2).continuousOn
    (fun x _ => sq_nonneg (f x)) ⟨y, Set.Ico_subset_Icc_self hy, sq_pos_iff.mpr hy_ne⟩

private lemma integral_abs_sq_le {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Continuous f) :
    (∫ t in (0 : ℝ)..a, |f t|) ^ 2 ≤ a * ∫ t in (0 : ℝ)..a, f t ^ 2 := by
  let I : ℝ := ∫ t in (0 : ℝ)..a, |f t|
  let c : ℝ := I / a
  have hcont1 : Continuous (fun t => |f t|) := hf.abs
  have hcont2 : Continuous (fun t => f t ^ 2) := hf.pow 2
  have hcont_sq : Continuous (fun t => (|f t| - c) ^ 2) := (hcont1.sub continuous_const).pow 2
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..a, (|f t| - c) ^ 2 :=
    intervalIntegral.integral_nonneg ha.le (fun t _ => sq_nonneg _)
  have hexp : (fun t => (|f t| - c) ^ 2) =
      (fun t => f t ^ 2 - 2 * c * |f t| + c ^ 2) := by
    ext t
    rw [sub_sq, sq_abs]
    ring
  rw [hexp] at hnonneg
  have hi1 : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume 0 a :=
    hcont2.intervalIntegrable 0 a
  have hi2 : IntervalIntegrable (fun t => 2 * c * |f t|) MeasureTheory.volume 0 a :=
    (continuous_const.mul hcont1).intervalIntegrable 0 a
  have hi3 : IntervalIntegrable (fun _ => c ^ 2) MeasureTheory.volume 0 a :=
    continuous_const.intervalIntegrable 0 a
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnonneg
  change 0 ≤ (∫ t in (0 : ℝ)..a, f t ^ 2) - 2 * c * I + a * c ^ 2 at hnonneg
  have hc_mul : a * c = I := mul_div_cancel₀ I ha.ne'
  nlinarith [sq_nonneg c]

private lemma energy_identity {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {W : ℝ → ℝ} (hW_diff : ContDiff ℝ 1 W) (hW_per : Function.Periodic W a)
    {E : ℝ} {ψ : ℝ → ℝ} (hψ : IsPeriodicEigenpair a σ W E ψ) :
    ∫ t in (0 : ℝ)..a, (deriv ψ t - σ * W t * ψ t) ^ 2 =
      E * ∫ t in (0 : ℝ)..a, ψ t ^ 2 := by
  rcases hψ with ⟨hψ_diff, hψ_per, _, h_eq⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hW_d : Differentiable ℝ W := hW_diff.differentiable one_ne_zero
  have hW'_cont : Continuous (deriv W) := hW_diff.continuous_deriv le_rfl
  have hψ_d : Differentiable ℝ ψ := hψ_diff.differentiable (by norm_num)
  have hψ'_diff : ContDiff ℝ 1 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp hψ_diff).2.2
  have hψ'_d : Differentiable ℝ (deriv ψ) := hψ'_diff.differentiable one_ne_zero
  have hψ''_cont : Continuous (deriv (deriv ψ)) := hψ'_diff.continuous_deriv le_rfl
  let g : ℝ → ℝ := fun t => deriv ψ t - σ * W t * ψ t
  have hg_per : Function.Periodic g a := by
    intro x
    simp only [g, periodic_deriv hψ_per x, hW_per x, hψ_per x]
  have hderiv : ∀ t, HasDerivAt (fun x => g x * ψ x) (g t ^ 2 - E * ψ t ^ 2) t := by
    intro t
    have hg_d : HasDerivAt g
        (deriv (deriv ψ) t - σ * (deriv W t * ψ t + W t * deriv ψ t)) t := by
      have h1 := (hψ'_d t).hasDerivAt
      have h2 := (hasDerivAt_const t σ).fun_mul ((hW_d t).hasDerivAt.fun_mul (hψ_d t).hasDerivAt)
      have hsub : HasDerivAt (fun i => deriv ψ i - σ * W i * ψ i)
          (deriv (deriv ψ) t - (0 * (W t * ψ t) + σ * (deriv W t * ψ t + W t * deriv ψ t))) t := by
        simpa only [mul_assoc] using h1.fun_sub h2
      exact hsub.congr_deriv (by ring)
    have hmul := hg_d.fun_mul (hψ_d t).hasDerivAt
    refine hmul.congr_deriv ?_
    have ht := h_eq t
    have hdd : deriv (deriv ψ) t = (W t ^ 2 + σ * deriv W t - E) * ψ t := by linarith
    rw [hdd]
    rcases hσ with rfl | rfl <;> · dsimp only [g]; ring
  have hcont : Continuous (fun t => g t ^ 2 - E * ψ t ^ 2) :=
    ((hψ'_diff.continuous.sub ((continuous_const.mul hW_diff.continuous).mul
      (hψ_diff.continuous))).pow 2).sub (continuous_const.mul (hψ_diff.continuous.pow 2))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (hcont.intervalIntegrable 0 a)
  have hper_gp : g a * ψ a - g 0 * ψ 0 = 0 := by
    have h1 := hg_per 0
    have h2 := hψ_per 0
    simp only [zero_add] at h1 h2
    rw [h1, h2, sub_self]
  rw [hper_gp] at hint
  have hi_g : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume 0 a :=
    ((hψ'_diff.continuous.sub ((continuous_const.mul hW_diff.continuous).mul
      (hψ_diff.continuous))).pow 2).intervalIntegrable 0 a
  have hi_p : IntervalIntegrable (fun t => E * ψ t ^ 2) MeasureTheory.volume 0 a :=
    (continuous_const.mul (hψ_diff.continuous.pow 2)).intervalIntegrable 0 a
  rw [intervalIntegral.integral_sub hi_g hi_p, intervalIntegral.integral_const_mul] at hint
  linarith

private lemma antideriv_hasDerivAt {W : ℝ → ℝ} (hW_cont : Continuous W) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, W s) (W t) t :=
  intervalIntegral.integral_hasDerivAt_right (hW_cont.intervalIntegrable 0 t)
    (hW_cont.stronglyMeasurableAtFilter _ _) hW_cont.continuousAt

private lemma integrating_factor_hasDerivAt {σ : ℝ} {W ψ : ℝ → ℝ}
    (hW_cont : Continuous W) (hψ_d : Differentiable ℝ ψ) (t : ℝ) :
    HasDerivAt (fun x => ψ x * Real.exp (-σ * ∫ s in (0 : ℝ)..x, W s))
      ((deriv ψ t - σ * W t * ψ t) * Real.exp (-σ * ∫ s in (0 : ℝ)..t, W s)) t := by
  have hF := antideriv_hasDerivAt hW_cont t
  have hexp := ((hasDerivAt_const t (-σ)).fun_mul hF).exp
  have hmul := (hψ_d t).hasDerivAt.fun_mul hexp
  refine hmul.congr_deriv ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_208083.main := by
  intro a σ ha hσ W hW_diff hW_per
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hW_cont : Continuous W := hW_diff.continuous
  have hW_d : Differentiable ℝ W := hW_diff.differentiable one_ne_zero
  let μ : ℝ := ∫ x in (0 : ℝ)..a, W x
  have hF_period : ∀ x, ∫ s in (0 : ℝ)..(x + a), W s = (∫ s in (0 : ℝ)..x, W s) + μ := by
    intro x
    have hadd : (∫ s in (0 : ℝ)..x, W s) + ∫ s in x..(x + a), W s =
        ∫ s in (0 : ℝ)..(x + a), W s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hW_cont.intervalIntegrable 0 x) (hW_cont.intervalIntegrable x (x + a))
    have hper_int : ∫ s in x..(x + a), W s = μ := by
      simpa [μ] using hW_per.intervalIntegral_add_eq x 0
    linarith
  have hchar : (¬ ∃ ψ, IsPeriodicEigenpair a σ W 0 ψ) ↔ μ ≠ 0 := by
    rw [not_iff_not]
    constructor
    · rintro ⟨ψ, hψ⟩
      have henergy := energy_identity hσ hW_diff hW_per hψ
      rcases hψ with ⟨hψ_diff, hψ_per, hex, _⟩
      have hψ_d : Differentiable ℝ ψ := hψ_diff.differentiable (by norm_num)
      have hψ'_diff : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ_diff).2.2
      let g : ℝ → ℝ := fun t => deriv ψ t - σ * W t * ψ t
      have hg_cont : Continuous g :=
        hψ'_diff.continuous.sub ((continuous_const.mul hW_cont).mul hψ_diff.continuous)
      simp only [zero_mul] at henergy
      have hg_zero_Icc : ∀ t ∈ Set.Icc 0 a, g t = 0 := by
        intro t ht
        by_contra hne
        have hpos : 0 < ∫ s in (0 : ℝ)..a, g s ^ 2 :=
          intervalIntegral.integral_pos ha (hg_cont.pow 2).continuousOn
            (fun s _ => sq_nonneg (g s)) ⟨t, ht, sq_pos_iff.mpr hne⟩
        linarith
      let u : ℝ → ℝ := fun x => ψ x * Real.exp (-σ * ∫ s in (0 : ℝ)..x, W s)
      have hu_const_on : ∀ b ∈ Set.Icc 0 a, u b = u 0 := by
        intro b hb
        have hu_int : Continuous (fun t => g t * Real.exp (-σ * ∫ s in (0 : ℝ)..t, W s)) := by
          refine hg_cont.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
          exact continuous_iff_continuousAt.mpr fun t =>
            (antideriv_hasDerivAt hW_cont t).continuousAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => integrating_factor_hasDerivAt hW_cont hψ_d t)
          (hu_int.intervalIntegrable 0 b)
        have hzero : ∫ t in (0 : ℝ)..b, g t * Real.exp (-σ * ∫ s in (0 : ℝ)..t, W s) = 0 := by
          have hcongr : ∫ t in (0 : ℝ)..b, g t * Real.exp (-σ * ∫ s in (0 : ℝ)..t, W s) =
              ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun t ht => ?_
            rw [Set.uIcc_of_le hb.1] at ht
            have ht_Icc : t ∈ Set.Icc 0 a := ⟨ht.1, ht.2.trans hb.2⟩
            simp [hg_zero_Icc t ht_Icc]
          rw [hcongr, intervalIntegral.integral_zero]
        linarith
      obtain ⟨y, hy, hy_ne⟩ := exists_mem_Ico_ne_zero ha hψ_per hex
      have hu0_ne : u 0 ≠ 0 := by
        rw [← hu_const_on y (Set.Ico_subset_Icc_self hy)]
        exact mul_ne_zero hy_ne (Real.exp_ne_zero _)
      have hψ0_ne : ψ 0 ≠ 0 := by
        simpa [u] using hu0_ne
      have hua : u a = u 0 := hu_const_on a ⟨ha.le, le_rfl⟩
      have hψa : ψ a = ψ 0 := by simpa using hψ_per 0
      simp only [u, hψa, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hua
      have hexp1 : Real.exp (-σ * μ) = 1 := mul_left_cancel₀ hψ0_ne (by simpa [μ, mul_one] using hua)
      have hprod0 : -σ * μ = 0 := Real.exp_injective (by simpa using hexp1)
      exact (mul_eq_zero.mp hprod0).resolve_left (neg_ne_zero.mpr hσ_ne)
    · intro hμ
      let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, W s
      let ψ : ℝ → ℝ := fun x => Real.exp (σ * F x)
      refine ⟨ψ, ?_, ?_, ⟨0, Real.exp_ne_zero _⟩, ?_⟩
      · have hF_c2 : ContDiff ℝ 2 F := by
          rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
          refine ⟨fun x => (antideriv_hasDerivAt hW_cont x).differentiableAt, ?_, ?_⟩
          · norm_num
          · have hder : deriv F = W := funext fun x => (antideriv_hasDerivAt hW_cont x).deriv
            rw [hder]
            exact hW_diff
        exact Real.contDiff_exp.comp (contDiff_const.mul hF_c2)
      · intro x
        simp only [ψ, F, hF_period x, hμ, add_zero]
      · intro x
        have hF_x : HasDerivAt F (W x) x := antideriv_hasDerivAt hW_cont x
        have hψ_deriv : deriv ψ = fun t => σ * W t * ψ t := by
          ext t
          have ht := ((hasDerivAt_const t σ).fun_mul (antideriv_hasDerivAt hW_cont t)).exp
          simpa [ψ, F, mul_comm, mul_left_comm, mul_assoc] using ht.deriv
        have h2 : HasDerivAt (fun t => σ * W t * ψ t)
            (σ * deriv W x * ψ x + σ * W x * (σ * W x * ψ x)) x := by
          have hψ_x : HasDerivAt ψ (σ * W x * ψ x) x := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using
              ((hasDerivAt_const x σ).fun_mul hF_x).exp
          have hmul := ((hasDerivAt_const x σ).fun_mul (hW_d x).hasDerivAt).fun_mul hψ_x
          exact hmul.congr_deriv (by ring)
        rw [hψ_deriv, h2.deriv]
        rcases hσ with rfl | rfl <;> ring
  refine ⟨hchar, fun h0 E ψ hψ => ?_⟩
  have hμ_ne : μ ≠ 0 := hchar.mp h0
  let M : ℝ := ∫ x in (0 : ℝ)..a, |W x|
  have hden_pos : 0 < a ^ 2 * Real.exp (2 * M) :=
    mul_pos (sq_pos_of_pos ha) (Real.exp_pos _)
  have hnum_pos : 0 < (Real.exp (σ * μ) - 1) ^ 2 := by
    refine sq_pos_of_ne_zero (sub_ne_zero.mpr ?_)
    intro h1
    exact absurd ((mul_eq_zero.mp (Real.exp_injective (by simpa using h1))).resolve_left hσ_ne) hμ_ne
  refine ⟨div_pos hnum_pos hden_pos, ?_⟩
  have henergy := energy_identity hσ hW_diff hW_per hψ
  rcases hψ with ⟨hψ_diff, hψ_per, hex, _⟩
  have hψ_d : Differentiable ℝ ψ := hψ_diff.differentiable (by norm_num)
  have hψ'_diff : ContDiff ℝ 1 (deriv ψ) := (contDiff_succ_iff_deriv.mp hψ_diff).2.2
  let g : ℝ → ℝ := fun t => deriv ψ t - σ * W t * ψ t
  have hg_cont : Continuous g :=
    hψ'_diff.continuous.sub ((continuous_const.mul hW_cont).mul hψ_diff.continuous)
  have hg_per : Function.Periodic g a := by
    intro x
    simp only [g, periodic_deriv hψ_per x, hW_per x, hψ_per x]
  have hψ_sq_pos : 0 < ∫ t in (0 : ℝ)..a, ψ t ^ 2 :=
    integral_sq_pos ha hψ_diff.continuous hψ_per hex
  have hg_sq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..a, g t ^ 2 :=
    intervalIntegral.integral_nonneg ha.le fun t _ => sq_nonneg (g t)
  have hE_nonneg : 0 ≤ E := by nlinarith
  rw [abs_of_nonneg hE_nonneg]
  have hpt : ∀ x, |Real.exp (σ * μ) - 1| * |ψ x| ≤ Real.exp M * ∫ t in (0 : ℝ)..a, |g t| := by
    intro x
    let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, W s
    let u : ℝ → ℝ := fun t => ψ t * Real.exp (-σ * F t)
    have hu_cont : Continuous (fun t => g t * Real.exp (-σ * F t)) := by
      refine hg_cont.mul (Real.continuous_exp.comp (continuous_const.mul ?_))
      exact continuous_iff_continuousAt.mpr fun t =>
        (antideriv_hasDerivAt hW_cont t).continuousAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => integrating_factor_hasDerivAt hW_cont hψ_d t)
      (hu_cont.intervalIntegrable x (x + a))
    have hlhs : (u (x + a) - u x) * Real.exp (σ * F (x + a)) =
        ψ x * (1 - Real.exp (σ * μ)) := by
      have hFa : F (x + a) = F x + μ := hF_period x
      have hψa : ψ (x + a) = ψ x := hψ_per x
      simp only [u, hψa, sub_mul, mul_assoc, ← Real.exp_add]
      rw [hFa]
      have h0 : -(σ * (F x + μ)) + σ * (F x + μ) = 0 := by ring
      have h1 : -(σ * F x) + σ * (F x + μ) = σ * μ := by ring
      simp only [neg_mul]
      rw [h0, h1, Real.exp_zero, mul_one]
      ring
    have hrhs : (∫ t in x..(x + a), g t * Real.exp (-σ * F t)) * Real.exp (σ * F (x + a)) =
        ∫ t in x..(x + a), g t * Real.exp (σ * (F (x + a) - F t)) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have heq_int : ψ x * (1 - Real.exp (σ * μ)) =
        ∫ t in x..(x + a), g t * Real.exp (σ * (F (x + a) - F t)) := by
      rw [← hlhs, ← hftc, hrhs]
    have hle_x : x ≤ x + a := by linarith
    have hbound : ∀ t ∈ Set.Icc x (x + a),
        ‖g t * Real.exp (σ * (F (x + a) - F t))‖ ≤ |g t| * Real.exp M := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      have hdiff : F (x + a) - F t = ∫ s in t..(x + a), W s := by
        have hadd : (∫ s in (0 : ℝ)..t, W s) + ∫ s in t..(x + a), W s =
            ∫ s in (0 : ℝ)..(x + a), W s :=
          intervalIntegral.integral_add_adjacent_intervals
            (hW_cont.intervalIntegrable 0 t) (hW_cont.intervalIntegrable t (x + a))
        dsimp only [F]
        linarith
      rw [hdiff]
      have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have h1 : σ * ∫ s in t..(x + a), W s ≤ |∫ s in t..(x + a), W s| := by
        calc σ * ∫ s in t..(x + a), W s
            ≤ |σ * ∫ s in t..(x + a), W s| := le_abs_self _
          _ = |σ| * |∫ s in t..(x + a), W s| := abs_mul _ _
          _ = |∫ s in t..(x + a), W s| := by rw [hσ_abs, one_mul]
      have h2 : |∫ s in t..(x + a), W s| ≤ ∫ s in t..(x + a), |W s| :=
        intervalIntegral.abs_integral_le_integral_abs ht.2
      have h3 : ∫ s in t..(x + a), |W s| ≤ ∫ s in x..(x + a), |W s| := by
        have hadd : (∫ s in x..t, |W s|) + ∫ s in t..(x + a), |W s| =
            ∫ s in x..(x + a), |W s| :=
          intervalIntegral.integral_add_adjacent_intervals
            (hW_cont.abs.intervalIntegrable x t) (hW_cont.abs.intervalIntegrable t (x + a))
        have hnonneg : 0 ≤ ∫ s in x..t, |W s| :=
          intervalIntegral.integral_nonneg ht.1 fun s _ => abs_nonneg _
        linarith
      have h4 : ∫ s in x..(x + a), |W s| = M := by
        have hper_abs : Function.Periodic (fun s => |W s|) a := fun s => by
          simp [hW_per s]
        simpa [M] using hper_abs.intervalIntegral_add_eq x 0
      linarith
    have hnorm : ‖∫ t in x..(x + a), g t * Real.exp (σ * (F (x + a) - F t))‖ ≤
        ∫ t in x..(x + a), |g t| * Real.exp M :=
      intervalIntegral.norm_integral_le_of_norm_le hle_x
        (Filter.Eventually.of_forall fun t ht =>
          hbound t (Set.Ioc_subset_Icc_self (by simpa [hle_x] using ht)))
        ((hg_cont.abs.mul continuous_const).intervalIntegrable x (x + a))
    rw [← heq_int, Real.norm_eq_abs, abs_mul, abs_sub_comm 1] at hnorm
    have hg_abs_per : Function.Periodic (fun t => |g t|) a := fun t => by
      simp [hg_per t]
    have hconst : ∫ t in x..(x + a), |g t| * Real.exp M =
        Real.exp M * ∫ t in (0 : ℝ)..a, |g t| := by
      rw [intervalIntegral.integral_mul_const, mul_comm, hg_abs_per.intervalIntegral_add_eq x 0]
      simp
    rw [hconst] at hnorm
    linarith
  have hsq : ∀ x, (Real.exp (σ * μ) - 1) ^ 2 * ψ x ^ 2 ≤
      Real.exp (2 * M) * (a * ∫ t in (0 : ℝ)..a, g t ^ 2) := by
    intro x
    have hpx := hpt x
    have hsq_le : (|Real.exp (σ * μ) - 1| * |ψ x|) ^ 2 ≤
        (Real.exp M * ∫ t in (0 : ℝ)..a, |g t|) ^ 2 := by
      have hl : 0 ≤ |Real.exp (σ * μ) - 1| * |ψ x| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      exact sq_le_sq' (by linarith) hpx
    have hcs := integral_abs_sq_le ha hg_cont
    calc (Real.exp (σ * μ) - 1) ^ 2 * ψ x ^ 2
        = (|Real.exp (σ * μ) - 1| * |ψ x|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      _ ≤ (Real.exp M * ∫ t in (0 : ℝ)..a, |g t|) ^ 2 := hsq_le
      _ = Real.exp (2 * M) * (∫ t in (0 : ℝ)..a, |g t|) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (2 * M) * (a * ∫ t in (0 : ℝ)..a, g t ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
  have hint_sq :
      ∫ x in (0 : ℝ)..a, (Real.exp (σ * μ) - 1) ^ 2 * ψ x ^ 2 ≤
      ∫ _ in (0 : ℝ)..a, Real.exp (2 * M) * (a * ∫ t in (0 : ℝ)..a, g t ^ 2) :=
    intervalIntegral.integral_mono_on ha.le
      ((continuous_const.mul (hψ_diff.continuous.pow 2)).intervalIntegrable 0 a)
      (continuous_const.intervalIntegrable 0 a)
      (fun x _ => hsq x)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hint_sq
  have hfinal : (Real.exp (σ * μ) - 1) ^ 2 * (∫ x in (0 : ℝ)..a, ψ x ^ 2) ≤
      (a ^ 2 * Real.exp (2 * M) * E) * (∫ x in (0 : ℝ)..a, ψ x ^ 2) := by
    calc (Real.exp (σ * μ) - 1) ^ 2 * (∫ x in (0 : ℝ)..a, ψ x ^ 2)
        ≤ a * (Real.exp (2 * M) * (a * ∫ t in (0 : ℝ)..a, g t ^ 2)) := hint_sq
      _ = (a ^ 2 * Real.exp (2 * M) * E) * (∫ x in (0 : ℝ)..a, ψ x ^ 2) := by
          rw [henergy]; ring
  have hmul : (Real.exp (σ * μ) - 1) ^ 2 ≤ a ^ 2 * Real.exp (2 * M) * E :=
    le_of_mul_le_mul_right hfinal hψ_sq_pos
  exact (div_le_iff₀' hden_pos).mpr hmul
