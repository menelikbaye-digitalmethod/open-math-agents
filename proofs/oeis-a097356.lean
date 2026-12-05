import OMAStatements.S_oeis_a097356

open Filter Topology MeasureTheory Finset
open scoped BigOperators Nat

namespace A097356Proof

/-! ### Section 1: Smooth auxiliary function h, saddle parameter v, and exact integrals -/

noncomputable def h (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-s * t)

noncomputable def h1 (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (-s) * Real.exp (-s * t)

noncomputable def h2 (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (-s) ^ 2 * Real.exp (-s * t)

noncomputable def psi (t : ℝ) : ℝ :=
  Real.exp (-t) / h t

noncomputable def gLog (t : ℝ) : ℝ :=
  Real.log (h t)

noncomputable def f2 (t : ℝ) : ℝ :=
  Real.exp (-t) / (h t) ^ 2

lemma h_zero : h 0 = 1 := by
  simp [h]

lemma hasDerivAt_integral_neg_pow_exp (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..1, (-s) ^ k * Real.exp (-s * t))
      (∫ s in (0 : ℝ)..1, (-s) ^ (k + 1) * Real.exp (-s * t₀)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t s => (-s) ^ k * Real.exp (-s * t)
  let F' : ℝ → ℝ → ℝ := fun t s => (-s) ^ (k + 1) * Real.exp (-s * t)
  have hcontF : ∀ x : ℝ, Continuous (F x) := fun x =>
    ((continuous_id.neg).pow k).mul (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const))
  have hcontF' : ∀ x : ℝ, Continuous (F' x) := fun x =>
    ((continuous_id.neg).pow (k + 1)).mul (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1)
    (bound := fun _ => Real.exp (|t₀| + 1))
    (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    ((hcontF t₀).intervalIntegrable 0 1)
    ((hcontF' t₀).aestronglyMeasurable)
    ?_
    intervalIntegrable_const
    ?_).2
  · refine ae_of_all _ fun s hs x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have hball : |x - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hxabs : |x| ≤ |t₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x t₀
      linarith
    have hpow : |(-s) ^ (k + 1)| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg hs0]
      exact pow_le_one₀ hs0 hs1
    have hexp : Real.exp (-s * x) ≤ Real.exp (|t₀| + 1) := by
      apply Real.exp_le_exp.mpr
      have h1 : -s * x ≤ |-s * x| := le_abs_self _
      have h2 : |-s * x| = s * |x| := by rw [abs_mul, abs_neg, abs_of_nonneg hs0]
      have h3 : s * |x| ≤ 1 * (|t₀| + 1) := mul_le_mul hs1 hxabs (abs_nonneg x) zero_le_one
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(-s) ^ (k + 1)| * Real.exp (-s * x)
        ≤ 1 * Real.exp (|t₀| + 1) := mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
      _ = Real.exp (|t₀| + 1) := one_mul _
  · refine ae_of_all _ fun s _ x _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => -s * t) (-s) x := by
      simpa using (hasDerivAt_id x).const_mul (-s)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-s * t)) (Real.exp (-s * x) * (-s)) x :=
      (Real.hasDerivAt_exp _).comp x h1
    have h3 := h2.const_mul ((-s) ^ k)
    refine h3.congr_deriv ?_
    simp only [F', pow_succ]
    ring

lemma hasDerivAt_h (t : ℝ) : HasDerivAt h (h1 t) t := by
  have h0 := hasDerivAt_integral_neg_pow_exp 0 t
  have hfn : (fun x : ℝ => ∫ s in (0 : ℝ)..1, (-s) ^ 0 * Real.exp (-s * x)) = h := by
    ext x; simp [h]
  have hd : (∫ s in (0 : ℝ)..1, (-s) ^ (0 + 1) * Real.exp (-s * t)) = h1 t := by
    simp [h1]
  rwa [hfn, hd] at h0

lemma hasDerivAt_h1 (t : ℝ) : HasDerivAt h1 (h2 t) t := by
  have h0 := hasDerivAt_integral_neg_pow_exp 1 t
  have hfn : (fun x : ℝ => ∫ s in (0 : ℝ)..1, (-s) ^ 1 * Real.exp (-s * x)) = h1 := by
    ext x; simp [h1]
  have hd : (∫ s in (0 : ℝ)..1, (-s) ^ (1 + 1) * Real.exp (-s * t)) = h2 t := by
    simp [h2]
  rwa [hfn, hd] at h0

lemma continuous_h : Continuous h :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_h t).continuousAt

lemma continuous_h1 : Continuous h1 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_h1 t).continuousAt

lemma continuous_h2 : Continuous h2 :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_integral_neg_pow_exp 2 t).continuousAt

lemma h_pos (t : ℝ) : 0 < h t := by
  have hle : Real.exp (-|t|) ≤ h t := by
    calc Real.exp (-|t|) = ∫ _ in (0 : ℝ)..1, Real.exp (-|t|) := by simp
      _ ≤ ∫ s in (0 : ℝ)..1, Real.exp (-s * t) := by
          refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const ?_ ?_
          · exact (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).intervalIntegrable 0 1
          · intro s hs
            apply Real.exp_le_exp.mpr
            have h1 : s * t ≤ |s * t| := le_abs_self _
            have h2 : |s * t| = s * |t| := by rw [abs_mul, abs_of_nonneg hs.1]
            have h3 : s * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg t)
            linarith
  exact lt_of_lt_of_le (Real.exp_pos _) hle

lemma mul_h_eq (t : ℝ) : t * h t = 1 - Real.exp (-t) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -Real.exp (-u * t) / t) (Real.exp (-s * t)) s := by
      intro s _
      have hd1 : HasDerivAt (fun u : ℝ => -u * t) (-t) s := by
        simpa using ((hasDerivAt_id s).neg).mul_const t
      have hd2 : HasDerivAt (fun u : ℝ => -Real.exp (-u * t) / t) (-(Real.exp (-s * t) * (-t)) / t) s :=
        ((Real.hasDerivAt_exp _).comp s hd1).neg.div_const t
      refine hd2.congr_deriv ?_
      field_simp [ht]
    have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-s * t)) volume 0 1 :=
      (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).intervalIntegrable 0 1
    have hval : h t = (-Real.exp (-1 * t) / t) - (-Real.exp (-0 * t) / t) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hval]
    simp only [neg_mul, one_mul, zero_mul, neg_zero, Real.exp_zero]
    field_simp [ht]
    ring

lemma h_eq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : h t = (1 - Real.exp (-t)) / t := by
  rw [eq_div_iff ht, mul_comm, mul_h_eq]

lemma mul_h1_eq (t : ℝ) : t * h1 t = Real.exp (-t) - h t := by
  have h1_eq : t * h1 t = ∫ s in (0 : ℝ)..1, s * ((-t) * Real.exp (-s * t)) := by
    rw [h1, ← intervalIntegral.integral_const_mul]
    congr 1; ext s; ring
  rw [h1_eq]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (u := fun s => s) (u' := fun _ => 1)
    (v := fun s => Real.exp (-s * t)) (v' := fun s => (-t) * Real.exp (-s * t))
    continuous_id.continuousOn
    (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).continuousOn
    (fun s _ => hasDerivAt_id s)
    (fun s _ => by
      have hd1 : HasDerivAt (fun u : ℝ => -u * t) (-t) s := by
        simpa using ((hasDerivAt_id s).neg).mul_const t
      have hd2 : HasDerivAt (fun u : ℝ => Real.exp (-u * t)) (Real.exp (-s * t) * (-t)) s :=
        (Real.hasDerivAt_exp _).comp s hd1
      exact hd2.congr_deriv (by ring))
    intervalIntegrable_const
    (continuous_const.mul (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)) |>.intervalIntegrable 0 1)
  rw [hibp]
  simp only [one_mul, zero_mul, sub_zero, neg_mul, h]

lemma psi_zero : psi 0 = 1 := by
  simp [psi, h_zero]

lemma psi_eq_of_ne_zero {t : ℝ} (ht : t ≠ 0) : psi t = t / (Real.exp t - 1) := by
  rw [psi, h_eq_of_ne_zero ht]
  have hexp_ne : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have hsub_ne : Real.exp t - 1 ≠ 0 := by
    intro h0
    have h1 : Real.exp t = 1 := sub_eq_zero.mp h0
    have h2 : Real.log (Real.exp t) = Real.log 1 := congrArg Real.log h1
    rw [Real.log_exp, Real.log_one] at h2
    exact ht h2
  have hneg_ne : 1 - Real.exp (-t) ≠ 0 := by
    intro h0
    have h1 : Real.exp (-t) = 1 := (sub_eq_zero.mp h0).symm
    have h2 : Real.log (Real.exp (-t)) = Real.log 1 := congrArg Real.log h1
    rw [Real.log_exp, Real.log_one] at h2
    exact ht (neg_eq_zero.mp h2)
  rw [div_div_eq_mul_div, Real.exp_neg]
  field_simp [hexp_ne, hsub_ne, hneg_ne]

lemma continuous_psi : Continuous psi :=
  (Real.continuous_exp.comp continuous_neg).div continuous_h fun t => (h_pos t).ne'

lemma integral_raw_eq_integral_psi (x : ℝ) :
    (∫ t in (0 : ℝ)..x, t / (Real.exp t - 1)) = ∫ t in (0 : ℝ)..x, psi t := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ (t : ℝ) ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton 0
  filter_upwards [hae] with t ht _
  exact (psi_eq_of_ne_zero ht).symm

lemma one_sub_le_psi {t : ℝ} (ht : 0 ≤ t) : 1 - t ≤ psi t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [psi_zero]
  · rw [psi_eq_of_ne_zero hpos.ne']
    have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h2 : Real.exp (-t) ≤ t / (Real.exp t - 1) := by
      rw [le_div_iff₀ hden_pos]
      have hmul : Real.exp (-t) * (Real.exp t - 1) = 1 - Real.exp (-t) := by
        rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [hmul]
      linarith
    exact h1.trans h2

lemma psi_le_one_sub_div_three {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : psi t ≤ 1 - t / 3 := by
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [psi_zero]
  · rw [psi_eq_of_ne_zero hpos.ne']
    have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    rw [div_le_iff₀ hden_pos]
    have hsum := Real.sum_le_exp_of_nonneg ht0 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have h1 : t * (1 + t / 2) ≤ Real.exp t - 1 := by linarith
    nlinarith

lemma psi_le_one {t : ℝ} (ht : 0 ≤ t) : psi t ≤ 1 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [psi_zero]
  · rw [psi_eq_of_ne_zero hpos.ne']
    have hden_pos : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
    rw [div_le_one hden_pos]
    linarith [Real.add_one_le_exp t]

lemma psi_pos (t : ℝ) : 0 < psi t :=
  div_pos (Real.exp_pos _) (h_pos t)

lemma exists_saddle_v :
    ∃ v : ℝ, (1 / 2 : ℝ) ≤ v ∧ v ≤ 1 ∧ v ^ 2 = ∫ t in (0 : ℝ)..v, t / (Real.exp t - 1) := by
  let F : ℝ → ℝ := fun x => x ^ 2 - ∫ t in (0 : ℝ)..x, psi t
  have hF_cont : Continuous F := by
    refine (continuous_pow 2).sub ?_
    exact intervalIntegral.continuous_primitive (fun a b => continuous_psi.intervalIntegrable a b) 0
  have hF_half : F (1 / 2) ≤ 0 := by
    show (1 / 2 : ℝ) ^ 2 - ∫ t in (0 : ℝ)..(1 / 2 : ℝ), psi t ≤ 0
    have hint : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), psi t := by
      refine intervalIntegral.integral_mono_on (by norm_num) ?_ (continuous_psi.intervalIntegrable _ _) ?_
      · exact (continuous_const.sub continuous_id).intervalIntegrable _ _
      · intro t ht; exact one_sub_le_psi ht.1
    have hval : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) = 3 / 8 := by
      have hsub : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) =
          (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ)) - ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t :=
        intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)
      rw [hsub, intervalIntegral.integral_const, integral_id]
      norm_num
    linarith
  have hF_one : 0 ≤ F 1 := by
    show 0 ≤ (1 : ℝ) ^ 2 - ∫ t in (0 : ℝ)..(1 : ℝ), psi t
    have hint : ∫ t in (0 : ℝ)..(1 : ℝ), psi t ≤ ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t / 3) := by
      refine intervalIntegral.integral_mono_on (by norm_num) (continuous_psi.intervalIntegrable _ _) ?_ ?_
      · exact (continuous_const.sub (continuous_id.div_const 3)).intervalIntegrable _ _
      · intro t ht; exact psi_le_one_sub_div_three ht.1 ht.2
    have hval : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t / 3) = 5 / 6 := by
      have h3 : IntervalIntegrable (fun t : ℝ => t / 3) volume 0 1 :=
        (continuous_id.div_const 3).intervalIntegrable 0 1
      have hsub : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - t / 3) =
          (∫ _ in (0 : ℝ)..(1 : ℝ), (1 : ℝ)) - (∫ t in (0 : ℝ)..(1 : ℝ), t) / 3 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const h3, intervalIntegral.integral_div]
      rw [hsub, intervalIntegral.integral_const, integral_id]
      norm_num
    linarith
  obtain ⟨v, hv, hFv⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hF_cont.continuousOn ⟨hF_half, hF_one⟩
  refine ⟨v, hv.1, hv.2, ?_⟩
  rw [integral_raw_eq_integral_psi]
  exact sub_eq_zero.mp hFv

lemma two_sub_three_exp_neg_pos {v : ℝ} (hv : (1 / 2 : ℝ) ≤ v) :
    0 < 2 - 3 * Real.exp (-v) := by
  have hv0 : 0 ≤ v := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hv0 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hexp : (3 / 2 : ℝ) < Real.exp v := by nlinarith
  have hneg : Real.exp (-v) < 2 / 3 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos v) (by norm_num)]
    linarith
  linarith

lemma hasDerivAt_gLog (t : ℝ) : HasDerivAt gLog (h1 t / h t) t :=
  (hasDerivAt_h t).log (h_pos t).ne'

lemma hasDerivAt_gLog_deriv (t : ℝ) :
    HasDerivAt (fun x => h1 x / h x) ((h2 t * h t - h1 t ^ 2) / (h t) ^ 2) t := by
  have hd : HasDerivAt (fun x => h1 x / h x) ((h2 t * h t - h1 t * h1 t) / (h t) ^ 2) t :=
    (hasDerivAt_h1 t).div (hasDerivAt_h t) (h_pos t).ne'
  exact hd.congr_deriv (by ring)

lemma continuous_gLog : Continuous gLog :=
  continuous_h.log fun t => (h_pos t).ne'

lemma continuous_gLog_deriv2 : Continuous (fun t => (h2 t * h t - h1 t ^ 2) / (h t) ^ 2) :=
  ((continuous_h2.mul continuous_h).sub (continuous_h1.pow 2)).div (continuous_h.pow 2)
    fun t => pow_ne_zero 2 (h_pos t).ne'

lemma hasDerivAt_psi (t : ℝ) :
    HasDerivAt psi ((-Real.exp (-t) * h t - Real.exp (-t) * h1 t) / (h t) ^ 2) t := by
  have hnum : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    exact hd.congr_deriv (by ring)
  exact hnum.div (hasDerivAt_h t) (h_pos t).ne'

lemma continuous_psi_deriv :
    Continuous (fun t => (-Real.exp (-t) * h t - Real.exp (-t) * h1 t) / (h t) ^ 2) :=
  ((((Real.continuous_exp.comp continuous_neg).neg).mul continuous_h).sub
    ((Real.continuous_exp.comp continuous_neg).mul continuous_h1)).div (continuous_h.pow 2)
    fun t => pow_ne_zero 2 (h_pos t).ne'

lemma hasDerivAt_f2 (t : ℝ) :
    HasDerivAt f2 ((-Real.exp (-t) * (h t) ^ 2 - Real.exp (-t) * (2 * h t * h1 t)) / (h t) ^ 4) t := by
  have hnum : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    exact hd.congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (h x) ^ 2) (2 * h t * h1 t) t := by
    have hd : HasDerivAt (fun x : ℝ => (h x) ^ 2) (2 * (h t) ^ (2 - 1) * h1 t) t :=
      (hasDerivAt_h t).pow 2
    exact hd.congr_deriv (by ring)
  have hq : HasDerivAt f2
      ((-Real.exp (-t) * (h t) ^ 2 - Real.exp (-t) * (2 * h t * h1 t)) / ((h t) ^ 2) ^ 2) t :=
    hnum.div hden (pow_ne_zero 2 (h_pos t).ne')
  exact hq.congr_deriv (by ring)

lemma continuous_f2 : Continuous f2 :=
  (Real.continuous_exp.comp continuous_neg).div (continuous_h.pow 2)
    fun t => pow_ne_zero 2 (h_pos t).ne'

lemma continuous_f2_deriv :
    Continuous (fun t => (-Real.exp (-t) * (h t) ^ 2 - Real.exp (-t) * (2 * h t * h1 t)) / (h t) ^ 4) :=
  ((((Real.continuous_exp.comp continuous_neg).neg).mul (continuous_h.pow 2)).sub
    ((Real.continuous_exp.comp continuous_neg).mul ((continuous_const.mul continuous_h).mul continuous_h1))).div
    (continuous_h.pow 4) fun t => pow_ne_zero 4 (h_pos t).ne'

lemma integral_gLog_eq {v : ℝ} (hv0 : 0 < v) (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    (∫ t in (0 : ℝ)..v, gLog t) = v * Real.log ((1 - Real.exp (-v)) / v) + v - v ^ 2 := by
  let G : ℝ → ℝ := fun t => t * gLog t + t
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) v, HasDerivAt G (gLog t + psi t) t := by
    intro t _
    have hd : HasDerivAt G ((1 * gLog t + t * (h1 t / h t)) + 1) t :=
      ((hasDerivAt_id t).mul (hasDerivAt_gLog t)).add (hasDerivAt_id t)
    refine hd.congr_deriv ?_
    have hht : h t ≠ 0 := (h_pos t).ne'
    have hmul : t * h1 t = Real.exp (-t) - h t := mul_h1_eq t
    simp only [one_mul, psi]
    field_simp [hht]
    linarith
  have hint : IntervalIntegrable (fun t => gLog t + psi t) volume 0 v :=
    (continuous_gLog.add continuous_psi).intervalIntegrable 0 v
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [intervalIntegral.integral_add (continuous_gLog.intervalIntegrable 0 v)
      (continuous_psi.intervalIntegrable 0 v), ← hvsad] at hftc
  have hG0 : G 0 = 0 := by simp [G]
  have hGv : G v = v * Real.log ((1 - Real.exp (-v)) / v) + v := by
    simp [G, gLog, h_eq_of_ne_zero hv0.ne']
  rw [hGv, hG0, sub_zero] at hftc
  linarith

lemma integral_f2_eq {v : ℝ} (hv0 : 0 < v) (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    (∫ t in (0 : ℝ)..v, f2 t) = v ^ 2 * (2 - 3 * Real.exp (-v)) / (1 - Real.exp (-v)) := by
  let H : ℝ → ℝ := fun t => -t * psi t
  have hH : ∀ t ∈ Set.uIcc (0 : ℝ) v, HasDerivAt H (f2 t - 2 * psi t) t := by
    intro t _
    have hd : HasDerivAt H ((-1) * psi t + (-t) * ((-Real.exp (-t) * h t - Real.exp (-t) * h1 t) / (h t) ^ 2)) t :=
      ((hasDerivAt_id t).neg).mul (hasDerivAt_psi t)
    refine hd.congr_deriv ?_
    have hht : h t ≠ 0 := (h_pos t).ne'
    have hm1 : t * h t = 1 - Real.exp (-t) := mul_h_eq t
    have hm2 : t * h1 t = Real.exp (-t) - h t := mul_h1_eq t
    simp only [psi, f2]
    field_simp [hht]
    nlinarith
  have h2psi : IntervalIntegrable (fun t : ℝ => 2 * psi t) volume 0 v :=
    (continuous_psi.intervalIntegrable 0 v).const_mul 2
  have hint : IntervalIntegrable (fun t => f2 t - 2 * psi t) volume 0 v :=
    (continuous_f2.intervalIntegrable 0 v).sub h2psi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint
  rw [intervalIntegral.integral_sub (continuous_f2.intervalIntegrable 0 v) h2psi,
      intervalIntegral.integral_const_mul, ← hvsad] at hftc
  have hH0 : H 0 = 0 := by simp [H]
  have hb_ne : 1 - Real.exp (-v) ≠ 0 := by
    have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv0)
    linarith
  have hHv : H v = -v ^ 2 * Real.exp (-v) / (1 - Real.exp (-v)) := by
    simp only [H, psi, h_eq_of_ne_zero hv0.ne']
    field_simp [hv0.ne', hb_ne]
  rw [hHv, hH0, sub_zero] at hftc
  have hneg_eq : -v ^ 2 * Real.exp (-v) / (1 - Real.exp (-v)) =
      -(v ^ 2 * Real.exp (-v) / (1 - Real.exp (-v))) := by ring
  rw [hneg_eq] at hftc
  have hval : ∫ t in (0 : ℝ)..v, f2 t = 2 * v ^ 2 - v ^ 2 * Real.exp (-v) / (1 - Real.exp (-v)) := by
    linarith
  rw [hval]
  field_simp [hb_ne]
  ring

/-! ### Section 2: Restricted partition counts, generating function, and Fourier inversion -/

noncomputable def P (m n : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Nat.Partition n => ∀ k ∈ p.parts, k ≤ m)).card

lemma count_eq_P (n : ℕ) : OMA.S_oeis_a097356.count n = P (Nat.sqrt n) n := by
  unfold OMA.S_oeis_a097356.count P
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h k hk
    exact Nat.le_sqrt.mpr (h k hk)
  · intro h k hk
    exact Nat.le_sqrt.mp (h k hk)

lemma P_zero (n : ℕ) : P 0 n = if n = 0 then 1 else 0 := by
  unfold P
  cases n with
  | zero =>
    have h1 : (Finset.univ.filter (fun p : Nat.Partition 0 => ∀ k ∈ p.parts, k ≤ 0)) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro k hk
      have := Nat.Partition.le_of_mem_parts hk
      omega
    rw [h1]
    simp only [↓reduceIte]
    have : Unique (Nat.Partition 0) :=
      { default := ⟨0, by simp, by simp⟩
        uniq := fun p => by
          apply Nat.Partition.ext
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro k hk
          have h1 := p.parts_pos hk
          have h2 := Nat.Partition.le_of_mem_parts hk
          omega }
    exact Fintype.card_unique
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h
    have hne : p.parts ≠ 0 := by
      intro h0
      have := p.parts_sum
      rw [h0] at this
      simp at this
    obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
    have h1 := p.parts_pos hk
    have h2 := h k hk
    omega

lemma P_succ (m n : ℕ) :
    P (m + 1) n = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, P m x.1 * (if (m + 1) ∣ x.2 then 1 else 0) := by
  classical
  let S (k r : ℕ) : Finset (Nat.Partition r) :=
    Finset.univ.filter (fun p : Nat.Partition r => ∀ i ∈ p.parts, i ≤ k)
  change (S (m + 1) n).card = _
  let f : Nat.Partition n → ℕ × ℕ :=
    fun p => ((p.parts.filter (· ≠ m + 1)).sum, (p.parts.filter (· = m + 1)).sum)
  have hmaps : ∀ p ∈ S (m + 1) n, f p ∈ Finset.HasAntidiagonal.antidiagonal n := by
    intro p _
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, f]
    have hsplit : p.parts.filter (· ≠ m + 1) + p.parts.filter (· = m + 1) = p.parts := by
      simpa [add_comm] using Multiset.filter_add_not (· = m + 1) p.parts
    rw [← Multiset.sum_add, hsplit, p.parts_sum]
  have hfilt : (S (m + 1) n).filter (fun p => f p ∈ Finset.HasAntidiagonal.antidiagonal n) = S (m + 1) n :=
    Finset.filter_true_of_mem hmaps
  rw [← hfilt]
  rw [← Finset.sum_card_fiberwise_eq_card_filter (s := S (m + 1) n) (t := Finset.HasAntidiagonal.antidiagonal n) (g := f)]
  clear hfilt
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hrep : ∀ p : Nat.Partition n,
      p.parts.filter (· = m + 1) = Multiset.replicate (Multiset.count (m + 1) p.parts) (m + 1) := by
    intro p; ext a
    by_cases ha : a = m + 1
    · subst ha; simp
    · rw [Multiset.count_filter, if_neg ha, Multiset.count_replicate, if_neg (Ne.symm ha)]
  by_cases hdiv : (m + 1) ∣ x.2
  · simp only [hdiv, ↓reduceIte, mul_one]
    obtain ⟨c, hc⟩ := hdiv
    change ((S (m + 1) n).filter (fun p => f p = x)).card = (S m x.1).card
    refine Finset.card_bij
      (fun p hp =>
        have hfx : f p = x := (Finset.mem_filter.mp hp).2
        have hsum1 : (p.parts.filter (· ≠ m + 1)).sum = x.1 := congrArg Prod.fst hfx
        ⟨p.parts.filter (· ≠ m + 1),
          fun hk => p.parts_pos (Multiset.mem_of_mem_filter hk), hsum1⟩)
      ?_ ?_ ?_
    · intro p hp
      have hpS : p ∈ S (m + 1) n := (Finset.mem_filter.mp hp).1
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hpS ⊢
      intro k hk
      have hk1 := Multiset.mem_of_mem_filter hk
      have hk2 := Multiset.of_mem_filter hk
      have hk3 := hpS k hk1
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.parts.filter (· ≠ m + 1) = p₂.parts.filter (· ≠ m + 1) :=
        congrArg Nat.Partition.parts heq
      have hfx1 : (p₁.parts.filter (· = m + 1)).sum = x.2 :=
        congrArg Prod.snd (Finset.mem_filter.mp hp₁).2
      have hfx2 : (p₂.parts.filter (· = m + 1)).sum = x.2 :=
        congrArg Prod.snd (Finset.mem_filter.mp hp₂).2
      have hcnt : Multiset.count (m + 1) p₁.parts = Multiset.count (m + 1) p₂.parts := by
        have hsum_eq : (p₁.parts.filter (· = m + 1)).sum = (p₂.parts.filter (· = m + 1)).sum :=
          hfx1.trans hfx2.symm
        rw [hrep p₁, hrep p₂, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum_eq
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hsum_eq
      have h2 : p₁.parts.filter (· = m + 1) = p₂.parts.filter (· = m + 1) := by
        rw [hrep p₁, hrep p₂, hcnt]
      ext
      have hs1 : p₁.parts.filter (· ≠ m + 1) + p₁.parts.filter (· = m + 1) = p₁.parts := by
        simpa [add_comm] using Multiset.filter_add_not (· = m + 1) p₁.parts
      have hs2 : p₂.parts.filter (· ≠ m + 1) + p₂.parts.filter (· = m + 1) = p₂.parts := by
        simpa [add_comm] using Multiset.filter_add_not (· = m + 1) p₂.parts
      rw [← hs1, ← hs2, h1, h2]
    · intro q hq
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let parts := q.parts + Multiset.replicate c (m + 1)
      have hpos : ∀ {i}, i ∈ parts → 0 < i := by
        intro i hi
        rcases Multiset.mem_add.mp hi with hi | hi
        · exact q.parts_pos hi
        · rw [Multiset.eq_of_mem_replicate hi]; exact Nat.succ_pos m
      have hsum : parts.sum = n := by
        simp only [parts, Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
        linarith
      let p : Nat.Partition n := ⟨parts, hpos, hsum⟩
      have hf1 : p.parts.filter (· ≠ m + 1) = q.parts := by
        simp only [p, parts, Multiset.filter_add]
        have hq' : q.parts.filter (· ≠ m + 1) = q.parts := by
          rw [Multiset.filter_eq_self]
          intro k hk; have := hq k hk; omega
        have hr' : (Multiset.replicate c (m + 1)).filter (· ≠ m + 1) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro k hk; rw [Multiset.eq_of_mem_replicate hk]; exact not_not.mpr rfl
        rw [hq', hr', add_zero]
      have hf2 : p.parts.filter (· = m + 1) = Multiset.replicate c (m + 1) := by
        simp only [p, parts, Multiset.filter_add]
        have hq' : q.parts.filter (· = m + 1) = 0 := by
          rw [Multiset.filter_eq_nil]
          intro k hk; have := hq k hk; omega
        have hr' : (Multiset.replicate c (m + 1)).filter (· = m + 1) = Multiset.replicate c (m + 1) := by
          rw [Multiset.filter_eq_self]
          intro k hk; exact Multiset.eq_of_mem_replicate hk
        rw [hq', hr', zero_add]
      refine ⟨p, ?_, ?_⟩
      · simp only [Finset.mem_filter, S, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro k hk
          rcases Multiset.mem_add.mp hk with hk | hk
          · exact (hq k hk).trans (Nat.le_succ m)
          · rw [Multiset.eq_of_mem_replicate hk]
        · ext
          · simp only [f, hf1, q.parts_sum]
          · simp only [f, hf2, Multiset.sum_replicate, smul_eq_mul, hc, mul_comm]
      · apply Nat.Partition.ext; exact hf1
  · simp only [hdiv, ↓reduceIte, mul_zero]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hfx
    apply hdiv
    have h2 : (p.parts.filter (· = m + 1)).sum = x.2 := congrArg Prod.snd hfx
    rw [← h2, hrep p, Multiset.sum_replicate, smul_eq_mul]
    exact dvd_mul_left _ _

lemma hasSum_indicator_dvd_pow {R : Type*} [NormedField R] [CompleteSpace R]
    {k : ℕ} (hk : 0 < k) {z : R} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (if k ∣ n then (1 : R) else 0) * z ^ n) (1 - z ^ k)⁻¹ := by
  have hzk : ‖z ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hk.ne'
  have hgeom : HasSum (fun j : ℕ => (z ^ k) ^ j) (1 - z ^ k)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hzk
  have hinj : Function.Injective (fun j : ℕ => k * j) := mul_right_injective₀ hk.ne'
  have hrange : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ => k * j) →
      (if k ∣ n then (1 : R) else 0) * z ^ n = 0 := by
    intro n hn
    have hndvd : ¬ k ∣ n := by
      rintro ⟨j, rfl⟩
      exact hn ⟨j, rfl⟩
    simp [hndvd]
  rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun j : ℕ => k * j))]
  · refine ((Equiv.ofInjective (fun j : ℕ => k * j) hinj).hasSum_iff
      (f := (fun n : ℕ => (if k ∣ n then (1 : R) else 0) * z ^ n) ∘ Subtype.val)
      (a := (1 - z ^ k)⁻¹)).mp ?_
    refine hgeom.congr_fun fun j => ?_
    simp [Equiv.ofInjective_apply, pow_mul]
  · intro n hn
    by_contra hnot
    exact hn (hrange n hnot)

lemma hasSum_P_real (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (P m n : ℝ) * r ^ n) (∏ j ∈ Finset.Icc 1 m, (1 - r ^ j)⁻¹) := by
  induction m with
  | zero =>
    have h0 : (fun n : ℕ => (P 0 n : ℝ) * r ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; rw [P_zero]; split_ifs <;> simp [*]
    rw [h0]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | succ m ih =>
    have hrn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
    have h2 : HasSum (fun n : ℕ => (if (m + 1) ∣ n then (1 : ℝ) else 0) * r ^ n) (1 - r ^ (m + 1))⁻¹ :=
      hasSum_indicator_dvd_pow (Nat.succ_pos m) hrn
    have hs1 : Summable (fun n : ℕ => ‖(P m n : ℝ) * r ^ n‖) := by
      refine ih.summable.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs2 : Summable (fun n : ℕ => ‖(if (m + 1) ∣ n then (1 : ℝ) else 0) * r ^ n‖) := by
      refine h2.summable.congr fun n => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
    have hsum_anti : Summable (fun n : ℕ => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((P m x.1 : ℝ) * r ^ x.1) * ((if (m + 1) ∣ x.2 then (1 : ℝ) else 0) * r ^ x.2)) :=
      Summable.of_norm (summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun k : ℕ => (P m k : ℝ) * r ^ k)
        (g := fun k : ℕ => (if (m + 1) ∣ k then (1 : ℝ) else 0) * r ^ k) hs1 hs2)
    have hterm : ∀ n : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((P m x.1 : ℝ) * r ^ x.1) * ((if (m + 1) ∣ x.2 then (1 : ℝ) else 0) * r ^ x.2) =
        (P (m + 1) n : ℝ) * r ^ n := by
      intro n
      rw [P_succ, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Nat.cast_mul]
      have hite : ((if m + 1 ∣ x.2 then 1 else 0 : ℕ) : ℝ) = if m + 1 ∣ x.2 then 1 else 0 := by
        split_ifs <;> simp
      rw [hite, ← hx, pow_add]
      ring
    have htsum : (∑' n, (P (m + 1) n : ℝ) * r ^ n) = ∏ j ∈ Finset.Icc 1 (m + 1), (1 - r ^ j)⁻¹ := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih.tsum_eq, ← h2.tsum_eq, hprod]
      exact tsum_congr fun n => (hterm n).symm
    rw [← htsum]
    exact (hsum_anti.congr hterm).hasSum

lemma hasSum_P_complex (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (P m n : ℂ) * z ^ n) (∏ j ∈ Finset.Icc 1 m, (1 - z ^ j)⁻¹) := by
  induction m with
  | zero =>
    have h0 : (fun n : ℕ => (P 0 n : ℂ) * z ^ n) = fun n => if n = 0 then (1 : ℂ) else 0 := by
      ext n; rw [P_zero]; split_ifs <;> simp [*]
    rw [h0]
    simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
  | succ m ih =>
    have h2 : HasSum (fun n : ℕ => (if (m + 1) ∣ n then (1 : ℂ) else 0) * z ^ n) (1 - z ^ (m + 1))⁻¹ :=
      hasSum_indicator_dvd_pow (Nat.succ_pos m) hz
    have hs1 : Summable (fun n : ℕ => ‖(P m n : ℂ) * z ^ n‖) := by
      have hr := (hasSum_P_real m (norm_nonneg z) hz).summable
      refine hr.congr fun n => ?_
      simp [norm_pow]
    have hs2 : Summable (fun n : ℕ => ‖(if (m + 1) ∣ n then (1 : ℂ) else 0) * z ^ n‖) := by
      have hr := (hasSum_indicator_dvd_pow (R := ℝ) (Nat.succ_pos m)
        (by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)])).summable
      refine hr.congr fun n => ?_
      split_ifs <;> simp [norm_pow]
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
    have hterm : ∀ n : ℕ, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        ((P m x.1 : ℂ) * z ^ x.1) * ((if (m + 1) ∣ x.2 then (1 : ℂ) else 0) * z ^ x.2) =
        (P (m + 1) n : ℂ) * z ^ n := by
      intro n
      rw [P_succ, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [Nat.cast_mul]
      have hite : ((if m + 1 ∣ x.2 then 1 else 0 : ℕ) : ℂ) = if m + 1 ∣ x.2 then 1 else 0 := by
        split_ifs <;> simp
      rw [hite, ← hx, pow_add]
      ring
    have hsum_P : Summable (fun n : ℕ => (P (m + 1) n : ℂ) * z ^ n) := by
      have hr := (hasSum_P_real (m + 1) (norm_nonneg z) hz).summable
      refine Summable.of_norm ?_
      refine hr.congr fun n => ?_
      simp [norm_pow]
    have htsum : (∑' n, (P (m + 1) n : ℂ) * z ^ n) = ∏ j ∈ Finset.Icc 1 (m + 1), (1 - z ^ j)⁻¹ := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ← ih.tsum_eq, ← h2.tsum_eq, hprod]
      exact tsum_congr fun n => (hterm n).symm
    rw [← htsum]
    exact hsum_P.hasSum

lemma integral_cexp_int_mul_I (k : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hk, ↓reduceIte]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) / (Complex.I * (k : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (k : ℂ))
      have h2 := (Complex.hasDerivAt_exp _).comp θ h1
      have h3 := h2.div_const (Complex.I * (k : ℂ))
      simpa [F, mul_div_cancel_right₀ _ hne] using h3
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        volume (-Real.pi) Real.pi := by
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    rw [sub_eq_zero]
    congr 1
    have hper : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
        Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma P_eq_fourier_integral (m n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (P m n : ℝ) * r ^ n =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            ∏ j ∈ Finset.Icc 1 m, (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹).re := by
  let F : ℕ → ℝ → ℂ := fun k θ =>
    (P m k : ℂ) * (r : ℂ) ^ k * Complex.exp (Complex.I * ((k : ℤ) - (n : ℤ) : ℤ) * (θ : ℂ))
  let g : ℝ → ℂ := fun θ =>
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
      ∏ j ∈ Finset.Icc 1 m, (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹
  have hsum_F : ∀ θ : ℝ, HasSum (fun k => F k θ) (g θ) := by
    intro θ
    let z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hz : ‖z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
        show Complex.I * (θ : ℂ) = ((θ : ℂ) * Complex.I) by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr1
    have hP := (hasSum_P_complex m hz).mul_left (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
    have hprod : (∏ j ∈ Finset.Icc 1 m, (1 - z ^ j)⁻¹) =
        ∏ j ∈ Finset.Icc 1 m, (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 2
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      ring
    rw [hprod] at hP
    refine hP.congr_fun fun k => ?_
    simp only [F, z, mul_pow, ← Complex.exp_nat_mul]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have hexp : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Complex.exp ((k : ℂ) * (Complex.I * (θ : ℂ))) =
        Complex.exp (Complex.I * ((k : ℂ) - (n : ℂ)) * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    symm
    calc Complex.exp (-Complex.I * ↑n * ↑θ) * (↑(P m k) * (↑r ^ k * Complex.exp (↑k * (Complex.I * ↑θ))))
        = ↑(P m k) * ↑r ^ k * (Complex.exp (-Complex.I * ↑n * ↑θ) * Complex.exp (↑k * (Complex.I * ↑θ))) := by ring
      _ = ↑(P m k) * ↑r ^ k * Complex.exp (Complex.I * (↑k - ↑n) * ↑θ) := by rw [hexp]
  have hbound_sum : Summable (fun k : ℕ => (P m k : ℝ) * r ^ k) :=
    (hasSum_P_real m hr0.le hr1).summable
  have hdom : HasSum (fun k => ∫ θ in (-Real.pi)..Real.pi, F k θ) (∫ θ in (-Real.pi)..Real.pi, g θ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (P m k : ℝ) * r ^ k) ?_ ?_ ?_ ?_ ?_
    · intro k
      have hc : Continuous (F k) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact hc.aestronglyMeasurable
    · intro k
      refine ae_of_all _ fun θ _ => ?_
      simp only [F, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0]
      have h1 : ‖Complex.exp (Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
        have : Complex.I * (((k : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
            ((((k : ℤ) - (n : ℤ) : ℤ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, mul_one]
    · exact ae_of_all _ fun _ _ => hbound_sum
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun θ _ => hsum_F θ
  have hint_F : ∀ k : ℕ, (∫ θ in (-Real.pi)..Real.pi, F k θ) =
      if k = n then (P m n : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ) else 0 := by
    intro k
    simp only [F, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
    by_cases hkn : k = n
    · subst hkn; simp
    · have hne : (k : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp [hkn, hne]
  have hsingle : HasSum (fun k => ∫ θ in (-Real.pi)..Real.pi, F k θ)
      ((P m n : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ)) := by
    rw [show (fun k => ∫ θ in (-Real.pi)..Real.pi, F k θ) =
        fun k => if k = n then (P m n : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ) else 0 from funext hint_F]
    exact hasSum_ite_eq n _
  have heq_c : (∫ θ in (-Real.pi)..Real.pi, g θ) = (P m n : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ) :=
    hdom.unique hsingle
  have heq_re := congrArg Complex.re heq_c
  have hint_g : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    have hcont : Continuous g := by
      refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul ?_
      refine continuous_finsetProd _ fun j hj => ?_
      refine Continuous.inv₀ ?_ ?_
      · exact continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)))
      · intro θ hsub
        have heq1 : (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) = 1 :=
          (sub_eq_zero.mp hsub).symm
        have hnorm := congrArg norm heq1
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0,
          norm_one] at hnorm
        have h1 : ‖Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ = 1 := by
          have : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [h1, mul_one] at hnorm
        have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
        have hlt : r ^ j < 1 := pow_lt_one₀ hr0.le hr1 hjpos.ne'
        linarith
    exact hcont.intervalIntegrable _ _
  have hre_int : (∫ θ in (-Real.pi)..Real.pi, g θ).re = ∫ θ in (-Real.pi)..Real.pi, (g θ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint_g).symm
  rw [hre_int] at heq_re
  have hrhs_re : ((P m n : ℂ) * (r : ℂ) ^ n * (2 * Real.pi : ℂ)).re =
      (P m n : ℝ) * r ^ n * (2 * Real.pi) := by
    norm_cast
  rw [hrhs_re] at heq_re
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [heq_re, inv_mul_eq_div, mul_div_cancel_right₀ _ hpi]

/-! ### Section 3: Trapezoid rule, Riemann sum bounds, and saddle-point generating function asymptotic -/

lemma trapezoid_error_le {f f' f'' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ContinuousOn f'' (Set.Icc a b))
    (hM : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |(b - a) * (f a + f b) / 2 - ∫ x in a..b, f x| ≤ M * (b - a) ^ 3 / 12 := by
  let q : ℝ → ℝ := fun x => (x - a) * (x - b) / 2
  let q' : ℝ → ℝ := fun x => x - (a + b) / 2
  have huicc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hfc : ContinuousOn f (Set.Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Set.Icc a b) := fun x hx => (hf' x hx).continuousAt.continuousWithinAt
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (q' x) x := by
    intro x
    have h1 : HasDerivAt q ((1 * (x - b) + (x - a) * 1) / 2) x :=
      (((hasDerivAt_id x).sub_const a).mul ((hasDerivAt_id x).sub_const b)).div_const 2
    exact h1.congr_deriv (by dsimp only [q']; ring)
  have hq'_deriv : ∀ x : ℝ, HasDerivAt q' 1 x := by
    intro x
    exact (hasDerivAt_id x).sub_const ((a + b) / 2)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := q) (u' := q') (v := f') (v' := f'')
    (continuous_iff_continuousAt.mpr fun x => (hq_deriv x).continuousAt).continuousOn
    (by rwa [huicc])
    (fun x _ => hq_deriv x)
    (fun x hx => hf' x ⟨(min_eq_left hab ▸ hx.1).le, (max_eq_right hab ▸ hx.2).le⟩)
    ((continuous_id.sub continuous_const).intervalIntegrable a b)
    (hf''.intervalIntegrable_of_Icc hab)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := q') (u' := fun _ => 1) (v := f) (v' := f')
    (continuous_id.sub continuous_const).continuousOn
    (by rwa [huicc])
    (fun x _ => hq'_deriv x)
    (fun x hx => hf x ⟨(min_eq_left hab ▸ hx.1).le, (max_eq_right hab ▸ hx.2).le⟩)
    intervalIntegrable_const
    (hf'c.intervalIntegrable_of_Icc hab)
  have hqa : q a = 0 := by simp [q]
  have hqb : q b = 0 := by simp [q]
  have hq'a : q' a = -(b - a) / 2 := by simp [q']; ring
  have hq'b : q' b = (b - a) / 2 := by simp [q']; ring
  have hid : (b - a) * (f a + f b) / 2 - ∫ x in a..b, f x = -∫ x in a..b, q x * f'' x := by
    simp only [hqa, hqb, zero_mul, sub_zero, zero_sub] at hibp1
    simp only [hq'a, hq'b, one_mul] at hibp2
    linarith
  rw [hid, abs_neg]
  have hint_qf : IntervalIntegrable (fun x => q x * f'' x) volume a b := by
    have hqc : ContinuousOn q (Set.Icc a b) :=
      (((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).div_const 2).continuousOn
    exact (hqc.mul hf'').intervalIntegrable_of_Icc hab
  have hint_bound : IntervalIntegrable (fun x => M * (-q x)) volume a b :=
    (continuous_const.mul (((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).div_const 2).neg).intervalIntegrable a b
  have hle_int : |∫ x in a..b, q x * f'' x| ≤ ∫ x in a..b, M * (-q x) := by
    calc |∫ x in a..b, q x * f'' x|
        ≤ ∫ x in a..b, |q x * f'' x| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ x in a..b, M * (-q x) := by
          refine intervalIntegral.integral_mono_on hab hint_qf.abs hint_bound ?_
          intro x hx
          have hq_nonpos : q x ≤ 0 := by
            simp only [q]
            have h1 : 0 ≤ x - a := by linarith [hx.1]
            have h2 : x - b ≤ 0 := by linarith [hx.2]
            nlinarith
          rw [abs_mul, abs_of_nonpos hq_nonpos, mul_comm]
          exact mul_le_mul_of_nonneg_right (hM x hx) (neg_nonneg.mpr hq_nonpos)
  have hQ_val : ∫ x in a..b, (-q x) = (b - a) ^ 3 / 12 := by
    let Q : ℝ → ℝ := fun x => (x - a) ^ 2 * (3 * b - a - 2 * x) / 12
    have hQd : ∀ x ∈ Set.uIcc a b, HasDerivAt Q (-q x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (x - a)) x := by
        have h1 : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (x - a) ^ (2 - 1) * 1) x :=
          ((hasDerivAt_id x).sub_const a).pow 2
        exact h1.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun t : ℝ => 3 * b - a - 2 * t) (-2) x := by
        have h2 : HasDerivAt (fun t : ℝ => 3 * b - a - 2 * t) (-(2 * 1)) x :=
          ((hasDerivAt_id x).const_mul 2).const_sub (3 * b - a)
        exact h2.congr_deriv (by ring)
      have hd3 : HasDerivAt Q ((2 * (x - a) * (3 * b - a - 2 * x) + (x - a) ^ 2 * (-2)) / 12) x :=
        (hd1.mul hd2).div_const 12
      exact hd3.congr_deriv (by dsimp only [q]; ring)
    have hint_nq : IntervalIntegrable (fun x => -q x) volume a b :=
      ((((continuous_id.sub continuous_const).mul
        (continuous_id.sub continuous_const)).div_const 2).neg).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQd hint_nq]
    simp only [Q]; ring
  rw [intervalIntegral.integral_const_mul, hQ_val] at hle_int
  linarith

lemma composite_trapezoid_gLog {v : ℝ} (hv0 : 0 < v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 0 < m →
      |(∑ j ∈ Finset.Icc 1 m, gLog ((j : ℝ) * v / m)) -
        ((m : ℝ) / v) * (∫ t in (0 : ℝ)..v, gLog t) - gLog v / 2| ≤ C / m := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) v) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn continuous_gLog_deriv2.continuousOn
  have hM' : ∀ t ∈ Set.Icc (0 : ℝ) v, |(h2 t * h t - h1 t ^ 2) / (h t) ^ 2| ≤ max M 0 := by
    intro t ht
    have h1 := hM t ht
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left M 0)
  let M0 := max M 0
  have hM0_nonneg : 0 ≤ M0 := le_max_right M 0
  refine ⟨M0 * v ^ 2 / 12, by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let x : ℕ → ℝ := fun j => (j : ℝ) * v / m
  have hx_step : ∀ j : ℕ, x (j + 1) - x j = v / m := by
    intro j; simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hsum_int : ∑ j ∈ Finset.range m, ∫ t in x j..x (j + 1), gLog t = ∫ t in (0 : ℝ)..v, gLog t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := gLog) (a := x) (n := m)
      (fun k _ => continuous_gLog.intervalIntegrable _ _)
    have hx0 : x 0 = 0 := by simp [x]
    have hxm : x m = v := by simp [x, hm_pos.ne']
    rwa [hx0, hxm] at h1
  have hsum_trap : ∑ j ∈ Finset.range m, ((v / m) * (gLog (x j) + gLog (x (j + 1))) / 2) =
      (v / m) * ((∑ j ∈ Finset.Icc 1 m, gLog (x j)) - gLog v / 2) := by
    have hfac : ∑ j ∈ Finset.range m, ((v / m) * (gLog (x j) + gLog (x (j + 1))) / 2) =
        (v / m) / 2 * ((∑ j ∈ Finset.range m, gLog (x j)) + ∑ j ∈ Finset.range m, gLog (x (j + 1))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac]
    have hs1 : ∑ j ∈ Finset.range m, gLog (x (j + 1)) = ∑ j ∈ Finset.Icc 1 m, gLog (x j) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j1 _ j2 _ heq; omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    have hs0 : (∑ j ∈ Finset.range m, gLog (x j)) + gLog (x m) =
        gLog (x 0) + ∑ j ∈ Finset.range m, gLog (x (j + 1)) := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
    have hg0 : gLog (x 0) = 0 := by simp [x, gLog, h_zero]
    have hgm : gLog (x m) = gLog v := by simp [x, hm_pos.ne']
    rw [hs1, hg0, hgm, zero_add] at hs0
    rw [hs1]
    have : ∑ j ∈ Finset.range m, gLog (x j) = (∑ j ∈ Finset.Icc 1 m, gLog (x j)) - gLog v := by linarith
    rw [this]; ring
  have hstep_err : ∀ j ∈ Finset.range m,
      |(v / m) * (gLog (x j) + gLog (x (j + 1))) / 2 - ∫ t in x j..x (j + 1), gLog t| ≤
        M0 * (v / m) ^ 3 / 12 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle : x j ≤ x (j + 1) := by
      rw [← sub_nonneg, hx_step]; positivity
    have hsub : Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc 0 v := by
      intro t ht
      refine ⟨le_trans (by simp only [x]; positivity) ht.1, ht.2.trans ?_⟩
      simp only [x]
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hj)
      calc ((j + 1 : ℕ) : ℝ) * v / m ≤ m * v / m := by gcongr
        _ = v := by field_simp [hm_pos.ne']
    have herr := trapezoid_error_le hle
      (fun t _ => hasDerivAt_gLog t)
      (fun t _ => hasDerivAt_gLog_deriv t)
      continuous_gLog_deriv2.continuousOn
      (fun t ht => hM' t (hsub ht))
    rwa [hx_step j] at herr
  have htot : |(v / m) * ((∑ j ∈ Finset.Icc 1 m, gLog (x j)) - gLog v / 2) -
      ∫ t in (0 : ℝ)..v, gLog t| ≤ M0 * v ^ 3 / (12 * (m : ℝ) ^ 2) := by
    rw [← hsum_trap, ← hsum_int, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range m, ((v / m) * (gLog (x j) + gLog (x (j + 1))) / 2 -
            ∫ t in x j..x (j + 1), gLog t)|
        ≤ ∑ j ∈ Finset.range m, |(v / m) * (gLog (x j) + gLog (x (j + 1))) / 2 -
            ∫ t in x j..x (j + 1), gLog t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range m, (M0 * (v / m) ^ 3 / 12) := Finset.sum_le_sum hstep_err
      _ = (m : ℝ) * (M0 * (v / m) ^ 3 / 12) := by simp
      _ = M0 * v ^ 3 / (12 * (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']
  have hscale : |(∑ j ∈ Finset.Icc 1 m, gLog (x j)) - ((m : ℝ) / v) * (∫ t in (0 : ℝ)..v, gLog t) -
      gLog v / 2| = ((m : ℝ) / v) * |(v / m) * ((∑ j ∈ Finset.Icc 1 m, gLog (x j)) - gLog v / 2) -
      ∫ t in (0 : ℝ)..v, gLog t| := by
    conv_rhs => rw [← abs_of_pos (div_pos hm_pos hv0), ← abs_mul]
    congr 1
    field_simp [hv0.ne', hm_pos.ne']
    ring
  rw [hscale]
  calc ((m : ℝ) / v) * |(v / m) * ((∑ j ∈ Finset.Icc 1 m, gLog (x j)) - gLog v / 2) -
          ∫ t in (0 : ℝ)..v, gLog t|
      ≤ ((m : ℝ) / v) * (M0 * v ^ 3 / (12 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left htot (div_pos hm_pos hv0).le
    _ = (M0 * v ^ 2 / 12) / m := by field_simp [hv0.ne', hm_pos.ne']

lemma riemann_sum_lipschitz {f f' : ℝ → ℝ} {v : ℝ} (hv0 : 0 < v)
    (hf : ∀ t ∈ Set.Icc 0 v, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc 0 v)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m : ℕ, 0 < m →
      |(v / m) * (∑ j ∈ Finset.Icc 1 m, f ((j : ℝ) * v / m)) - ∫ t in (0 : ℝ)..v, f t| ≤ L / m := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  let M0 := max M 0
  have hM0 : 0 ≤ M0 := le_max_right M 0
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) v, ∀ y ∈ Set.Icc (0 : ℝ) v, |f x - f y| ≤ M0 * |x - y| := by
    intro x hx y hy
    have hbd := (convex_Icc (0 : ℝ) v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hf t ht).hasDerivWithinAt)
      (fun t ht => (hM t ht).trans (le_max_left M 0)) hy hx
    simpa [Real.norm_eq_abs] using hbd
  refine ⟨M0 * v ^ 2, by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let x : ℕ → ℝ := fun j => (j : ℝ) * v / m
  have hx_step : ∀ j : ℕ, x (j + 1) - x j = v / m := by
    intro j; simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hfc : ContinuousOn f (Set.Icc 0 v) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hx_mem : ∀ j : ℕ, j ≤ m → x j ∈ Set.Icc 0 v := by
    intro j hj
    refine ⟨by simp only [x]; positivity, ?_⟩
    simp only [x]
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    calc (j : ℝ) * v / m ≤ m * v / m := by gcongr
      _ = v := by field_simp [hm_pos.ne']
  have hsum_int : ∑ j ∈ Finset.range m, ∫ t in x j..x (j + 1), f t = ∫ t in (0 : ℝ)..v, f t := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := x) (n := m)
      (fun k hk => (hfc.mono fun t ht => ⟨(hx_mem k hk.le).1.trans ht.1, ht.2.trans (hx_mem (k + 1) hk).2⟩).intervalIntegrable_of_Icc
        (by rw [← sub_nonneg, hx_step]; positivity))
    have hx0 : x 0 = 0 := by simp [x]
    have hxm : x m = v := by simp [x, hm_pos.ne']
    rwa [hx0, hxm] at h1
  have hsum_riem : (v / m) * (∑ j ∈ Finset.Icc 1 m, f (x j)) =
      ∑ j ∈ Finset.range m, ∫ _ in x j..x (j + 1), f (x (j + 1)) := by
    have hs1 : ∑ j ∈ Finset.Icc 1 m, f (x j) = ∑ j ∈ Finset.range m, f (x (j + 1)) := by
      symm
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j1 _ j2 _ heq; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hs1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hx_step j]
  rw [hsum_riem, ← hsum_int, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ Finset.range m, ((∫ _ in x j..x (j + 1), f (x (j + 1))) - ∫ t in x j..x (j + 1), f t)|
      ≤ ∑ j ∈ Finset.range m, |(∫ _ in x j..x (j + 1), f (x (j + 1))) - ∫ t in x j..x (j + 1), f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range m, (M0 * (v / m) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hle : x j ≤ x (j + 1) := by rw [← sub_nonneg, hx_step]; positivity
        have hsub : Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc 0 v := fun t ht =>
          ⟨(hx_mem j hj.le).1.trans ht.1, ht.2.trans (hx_mem (j + 1) hj).2⟩
        have hfi : IntervalIntegrable f volume (x j) (x (j + 1)) :=
          (hfc.mono hsub).intervalIntegrable_of_Icc hle
        rw [← intervalIntegral.integral_sub intervalIntegrable_const hfi]
        calc |∫ t in x j..x (j + 1), (f (x (j + 1)) - f t)|
            ≤ ∫ t in x j..x (j + 1), |f (x (j + 1)) - f t| :=
              intervalIntegral.abs_integral_le_integral_abs hle
          _ ≤ ∫ _ in x j..x (j + 1), (M0 * (v / m)) := by
              refine intervalIntegral.integral_mono_on hle (intervalIntegrable_const.sub hfi).abs
                intervalIntegrable_const ?_
              intro t ht
              have hdist : |x (j + 1) - t| ≤ v / m := by
                rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
                linarith [ht.1, hx_step j]
              exact (hlip _ (hx_mem (j + 1) hj) t (hsub ht)).trans
                (mul_le_mul_of_nonneg_left hdist hM0)
          _ = M0 * (v / m) ^ 2 := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hx_step j]; ring
    _ = M0 * v ^ 2 / m := by simp; field_simp [hm_pos.ne']

lemma prod_Icc_eq_factorial (m : ℕ) : ∏ j ∈ Finset.Icc 1 m, (j : ℝ) = (m ! : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

noncomputable def genReal (m : ℕ) (r : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 m, (1 - r ^ j)⁻¹

lemma tendsto_genReal_saddle {v : ℝ} (hv0 : 0 < v) (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    let b := 1 - Real.exp (-v)
    let d := Real.exp (2 * v) / b
    Tendsto (fun m : ℕ => genReal m (Real.exp (-v / m)) * Real.exp (v * m) * Real.sqrt m / d ^ m)
      atTop (𝓝 (Real.sqrt (v / (2 * Real.pi * b)))) := by
  intro b d
  have hb_pos : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv0))
  have hd_pos : 0 < d := div_pos (Real.exp_pos _) hb_pos
  obtain ⟨C, _, hC⟩ := composite_trapezoid_gLog hv0
  let err : ℕ → ℝ := fun m =>
    (∑ j ∈ Finset.Icc 1 m, gLog ((j : ℝ) * v / m)) -
      ((m : ℝ) / v) * (∫ t in (0 : ℝ)..v, gLog t) - gLog v / 2
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun m : ℕ => C / m) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      simpa [Real.norm_eq_abs, err] using hC m hm
    · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr_neg : Tendsto (fun m : ℕ => -err m) atTop (𝓝 0) := by
    simpa using herr_tendsto.neg
  have hexp_err : Tendsto (fun m : ℕ => Real.exp (-err m)) atTop (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp herr_neg
    rw [Real.exp_zero] at h1
    exact h1
  have hstir : Tendsto (fun m : ℕ => (Real.sqrt (2 * m * Real.pi) * (m / Real.exp 1) ^ m) / (m ! : ℝ))
      atTop (𝓝 1) := by
    have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun m : ℕ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mp
      Stirling.factorial_isEquivalent_stirling.symm
    exact h1
  have hlim : Tendsto (fun m : ℕ =>
      Real.sqrt (v / (2 * Real.pi * b)) *
        ((Real.sqrt (2 * m * Real.pi) * (m / Real.exp 1) ^ m) / (m ! : ℝ)) *
        Real.exp (-err m)) atTop (𝓝 (Real.sqrt (v / (2 * Real.pi * b)))) := by
    simpa using (tendsto_const_nhds.mul hstir).mul hexp_err
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrm_prod : ∏ j ∈ Finset.Icc 1 m, (1 - Real.exp (-v / m) ^ j) =
      (v / m) ^ m * (m ! : ℝ) * Real.exp (∑ j ∈ Finset.Icc 1 m, gLog ((j : ℝ) * v / m)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        1 - Real.exp (-v / m) ^ j = ((j : ℝ) * v / m) * Real.exp (gLog ((j : ℝ) * v / m)) := by
      intro j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
      have harg_pos : 0 < (j : ℝ) * v / m := by positivity
      rw [gLog, Real.exp_log (h_pos _), h_eq_of_ne_zero harg_pos.ne']
      rw [mul_div_cancel₀ _ harg_pos.ne', ← Real.exp_nat_mul]
      congr 2; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Real.exp_sum]
    congr 1
    have hfac : ∏ j ∈ Finset.Icc 1 m, ((j : ℝ) * v / m) =
        (∏ j ∈ Finset.Icc 1 m, (j : ℝ)) * ∏ _ ∈ Finset.Icc 1 m, (v / m) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hfac, Finset.prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
      prod_Icc_eq_factorial, mul_comm]
  have hsum_g : ∑ j ∈ Finset.Icc 1 m, gLog ((j : ℝ) * v / m) =
      (m : ℝ) * Real.log (b / v) + m - v * m + Real.log (b / v) / 2 + err m := by
    have hint := integral_gLog_eq hv0 hvsad
    have hgv : gLog v = Real.log (b / v) := by simp [gLog, h_eq_of_ne_zero hv0.ne', b]
    have hmul : ((m : ℝ) / v) * (∫ t in (0 : ℝ)..v, gLog t) = (m : ℝ) * Real.log (b / v) + m - v * m := by
      rw [hint]
      change ((m : ℝ) / v) * (v * Real.log (b / v) + v - v ^ 2) = _
      field_simp [hv0.ne']
    dsimp only [err]
    rw [hmul, hgv]
    ring
  have hexp_sum : Real.exp (∑ j ∈ Finset.Icc 1 m, gLog ((j : ℝ) * v / m)) =
      (b / v) ^ m * Real.exp m * (Real.exp (v * m))⁻¹ * Real.sqrt (b / v) * Real.exp (err m) := by
    rw [hsum_g, Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add,
      show Real.exp ((m : ℝ) * Real.log (b / v)) = (b / v) ^ m by
        rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hb_pos hv0), Real.rpow_natCast],
      show Real.exp (Real.log (b / v) / 2) = Real.sqrt (b / v) by
        rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log (div_pos hb_pos hv0), Real.sqrt_eq_rpow, one_div]]
    ring
  have hgen : genReal m (Real.exp (-v / m)) =
      ((v / m) ^ m * (m ! : ℝ) *
        ((b / v) ^ m * Real.exp m * (Real.exp (v * m))⁻¹ * Real.sqrt (b / v) * Real.exp (err m)))⁻¹ := by
    rw [genReal, Finset.prod_inv_distrib, hrm_prod, hexp_sum]
  rw [hgen]
  have hdm : d ^ m = Real.exp (2 * v * m) / b ^ m := by
    simp only [d, div_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hdm]
  have hfact_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_1m : (Real.exp 1) ^ m = Real.exp m := by
    rw [← Real.exp_nat_mul, mul_one]
  have hexp_2vm : Real.exp (2 * v * m) = Real.exp (v * m) * Real.exp (v * m) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsqrt_prod : Real.sqrt (v / (2 * Real.pi * b)) * Real.sqrt (2 * m * Real.pi) * Real.sqrt (b / v) =
      Real.sqrt m := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hv0.ne', hb_pos.ne', Real.pi_pos.ne']
  have hsqrt_bv_pos : 0 < Real.sqrt (b / v) := Real.sqrt_pos.mpr (div_pos hb_pos hv0)
  have hpow_vm : (v / m) ^ m * (b / v) ^ m = b ^ m / (m : ℝ) ^ m := by
    rw [div_pow, div_pow]
    field_simp [hv0.ne', hm_pos.ne']
  rw [div_pow, hexp_1m, Real.exp_neg, hexp_2vm]
  have h1 : (v / m) ^ m * (m ! : ℝ) * ((b / v) ^ m * Real.exp m * (Real.exp (v * m))⁻¹ *
      Real.sqrt (b / v) * Real.exp (err m)) =
      b ^ m / (m : ℝ) ^ m * (m ! : ℝ) * Real.exp m * (Real.exp (v * m))⁻¹ *
      Real.sqrt (b / v) * Real.exp (err m) := by
    rw [← hpow_vm]; ring
  rw [h1]
  have hsqrt_eq : Real.sqrt (v / (2 * Real.pi * b)) * Real.sqrt (2 * m * Real.pi) =
      Real.sqrt m / Real.sqrt (b / v) := by
    rw [eq_div_iff hsqrt_bv_pos.ne']
    exact hsqrt_prod
  have hne_exp_vm : Real.exp (v * m) ≠ 0 := (Real.exp_pos _).ne'
  have hne_exp_m : Real.exp m ≠ 0 := (Real.exp_pos _).ne'
  have hne_exp_err : Real.exp (err m) ≠ 0 := (Real.exp_pos _).ne'
  have hne_bm : b ^ m ≠ 0 := pow_ne_zero m hb_pos.ne'
  have hne_mm : (m : ℝ) ^ m ≠ 0 := pow_ne_zero m hm_pos.ne'
  calc Real.sqrt (v / (2 * Real.pi * b)) *
        (Real.sqrt (2 * m * Real.pi) * ((m : ℝ) ^ m / Real.exp m) / (m ! : ℝ)) *
        (Real.exp (err m))⁻¹
      = (Real.sqrt (v / (2 * Real.pi * b)) * Real.sqrt (2 * m * Real.pi)) *
        ((m : ℝ) ^ m / Real.exp m / (m ! : ℝ) * (Real.exp (err m))⁻¹) := by ring
    _ = (Real.sqrt m / Real.sqrt (b / v)) *
        ((m : ℝ) ^ m / Real.exp m / (m ! : ℝ) * (Real.exp (err m))⁻¹) := by rw [hsqrt_eq]
    _ = (b ^ m / (m : ℝ) ^ m * (m ! : ℝ) * Real.exp m * (Real.exp (v * m))⁻¹ *
          Real.sqrt (b / v) * Real.exp (err m))⁻¹ *
        Real.exp (v * m) * Real.sqrt m / (Real.exp (v * m) * Real.exp (v * m) / b ^ m) := by
      field_simp [hfact_pos.ne', hsqrt_bv_pos.ne', hne_exp_vm, hne_exp_m, hne_exp_err, hne_bm, hne_mm]

/-! ### Section 4: Characteristic function, tail bound, central arc, and uniform local CLT -/

lemma norm_cexp_ofReal_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
  have hsq : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |x| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig : (Real.cos x - 1) * (Real.cos x - 1) + Real.sin x * Real.sin x =
        4 * (Real.sin (x / 2)) ^ 2 := by
      have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      have h2 : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
        have hcos := Real.cos_two_mul' (x / 2)
        have hsc2 := Real.sin_sq_add_cos_sq (x / 2)
        rw [show 2 * (x / 2) = x by ring] at hcos
        nlinarith
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    have hsin2 : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
      have := sq_le_sq.mpr hsin
      simpa using this
    rw [sq_abs]
    nlinarith
  have h1 : 0 ≤ ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ |x| := abs_nonneg _
  nlinarith

lemma exp_half_le_one_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (y / 2) ≤ 1 + y := by
  have h1 : 1 - y / 2 ≤ Real.exp (-(y / 2)) := by
    linarith [Real.add_one_le_exp (-(y / 2))]
  have h2 : 1 ≤ (1 - y / 2) * (1 + y) := by nlinarith
  have hexp_pos : 0 < Real.exp (y / 2) := Real.exp_pos _
  have h3 : Real.exp (y / 2) ≤ Real.exp (y / 2) * ((1 - y / 2) * (1 + y)) := by nlinarith
  have h4 : Real.exp (y / 2) * ((1 - y / 2) * (1 + y)) ≤
      Real.exp (y / 2) * (Real.exp (-(y / 2)) * (1 + y)) := by
    apply mul_le_mul_of_nonneg_left _ hexp_pos.le
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h5 : Real.exp (y / 2) * (Real.exp (-(y / 2)) * (1 + y)) = 1 + y := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

lemma two_sin_mul_sum_cos (m : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ) =
      Real.sin (((m : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2) := by
  induction m with
  | zero => simp [div_eq_inv_mul]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    have hstep : 2 * Real.sin (θ / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
        Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((k : ℝ) + 1 / 2) * θ) := by
      have ha : (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 := by
        push_cast; ring
      have hb : ((k : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ / 2 := by
        push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      ring
    linarith

lemma sum_sin_sq_lower {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ1 : 2 * Real.pi / m ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    (m : ℝ) / 4 ≤ ∑ j ∈ Finset.Icc 1 m, (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2sum : 2 * ∑ j ∈ Finset.Icc 1 m, (Real.sin ((j : ℝ) * θ / 2)) ^ 2 =
      (m : ℝ) - ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.Icc 1 m,
        2 * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 = 1 - Real.cos ((j : ℝ) * θ) := by
      intro j _
      have hcos := Real.cos_two_mul' ((j : ℝ) * θ / 2)
      have hsc := Real.sin_sq_add_cos_sq ((j : ℝ) * θ / 2)
      rw [show 2 * ((j : ℝ) * θ / 2) = (j : ℝ) * θ by ring] at hcos
      nlinarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show m + 1 - 1 = m by omega, nsmul_eq_mul, mul_one]
  have hsin_lb : 2 / (m : ℝ) ≤ |Real.sin (θ / 2)| := by
    have hhalf : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hjor := Real.mul_abs_le_abs_sin hhalf
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hjor
    have hpi : 0 < Real.pi := Real.pi_pos
    calc 2 / (m : ℝ) = (2 / Real.pi) * ((2 * Real.pi / m) / 2) := by field_simp [hpi.ne', hm_pos.ne']
      _ ≤ (2 / Real.pi) * (|θ| / 2) := by gcongr
      _ ≤ |Real.sin (θ / 2)| := hjor
  have hsin_pos : 0 < |Real.sin (θ / 2)| := lt_of_lt_of_le (by positivity) hsin_lb
  have htel : |2 * Real.sin (θ / 2) * ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)| ≤ 2 := by
    rw [two_sin_mul_sum_cos]
    calc |Real.sin (((m : ℝ) + 1 / 2) * θ) - Real.sin (θ / 2)|
        ≤ |Real.sin (((m : ℝ) + 1 / 2) * θ)| + |Real.sin (θ / 2)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      _ = 2 := by norm_num
  have hcos_ub : |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)| ≤ (m : ℝ) / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htel
    have h1 : |Real.sin (θ / 2)| * |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)| ≤ 1 := by linarith
    have h2 : (2 / (m : ℝ)) * |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)| ≤ 1 := by
      calc (2 / (m : ℝ)) * |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)|
          ≤ |Real.sin (θ / 2)| * |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)| :=
            mul_le_mul_of_nonneg_right hsin_lb (abs_nonneg _)
        _ ≤ 1 := h1
    have h3 : (m : ℝ) * ((2 / (m : ℝ)) * |∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ)|) ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h2 hm_pos.le
    have h4 : (m : ℝ) * (2 / (m : ℝ)) = 2 := by field_simp [hm_pos.ne']
    rw [← mul_assoc, h4, mul_one] at h3
    linarith
  have hcos_le : ∑ j ∈ Finset.Icc 1 m, Real.cos ((j : ℝ) * θ) ≤ (m : ℝ) / 2 :=
    (le_abs_self _).trans hcos_ub
  linarith

noncomputable def Phi (m : ℕ) (r θ : ℝ) : ℂ :=
  ∏ j ∈ Finset.Icc 1 m,
    ((1 - (r : ℂ) ^ j) * (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹)

lemma one_sub_pow_cexp_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {j : ℕ} (hj : 0 < j) (θ : ℝ) :
    (1 : ℂ) - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) ≠ 0 := by
  intro hsub
  have heq1 : (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) = 1 :=
    (sub_eq_zero.mp hsub).symm
  have hnorm := congrArg norm heq1
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, norm_one] at hnorm
  have h1 : ‖Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ = 1 := by
    have : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, mul_one] at hnorm
  have hlt : r ^ j < 1 := pow_lt_one₀ hr0.le hr1 hj.ne'
  linarith

lemma continuous_Phi (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Continuous (Phi m r) := by
  refine continuous_finsetProd _ fun j hj => ?_
  refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
  · exact continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
  · intro θ
    exact one_sub_pow_cexp_ne_zero hr0 hr1 (Finset.mem_Icc.mp hj).1 θ

lemma genReal_pos (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 < genReal m r := by
  refine Finset.prod_pos fun j hj => ?_
  have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
  exact inv_pos.mpr (sub_pos.mpr (pow_lt_one₀ hr0 hr1 hjpos.ne'))

lemma P_mul_pow_div_genReal (m n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (P m n : ℝ) * r ^ n / genReal m r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi,
          (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ).re := by
  have hgen_pos : 0 < genReal m r := genReal_pos m hr0.le hr1
  have hfac : ∀ θ : ℝ,
      (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        ∏ j ∈ Finset.Icc 1 m, (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹).re =
      genReal m r * (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ).re := by
    intro θ
    rw [← Complex.re_ofReal_mul]
    congr 1
    have hprod : (genReal m r : ℂ) * Phi m r θ =
        ∏ j ∈ Finset.Icc 1 m, (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)))⁻¹ := by
      simp only [genReal, Phi, Complex.ofReal_prod, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
      have hne : (1 : ℂ) - (r : ℂ) ^ j ≠ 0 := by
        have hlt : r ^ j < 1 := pow_lt_one₀ hr0.le hr1 hjpos.ne'
        have hneR : 1 - r ^ j ≠ 0 := by linarith
        exact_mod_cast hneR
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [← hprod]; ring
  rw [P_eq_fourier_integral m n hr0 hr1]
  simp_rw [hfac]
  rw [intervalIntegral.integral_const_mul]
  field_simp [hgen_pos.ne']

lemma norm_Phi_le_exp_sum (m : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    ‖Phi m r θ‖ ≤
      Real.exp (-(1 / 4) * ∑ j ∈ Finset.Icc 1 m,
        min (4 * r ^ j * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 / (1 - r ^ j) ^ 2) 1) := by
  let u : ℕ → ℝ := fun j => 4 * r ^ j * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 / (1 - r ^ j) ^ 2
  have hsq : ‖Phi m r θ‖ ^ 2 = (∏ j ∈ Finset.Icc 1 m, (1 + u j))⁻¹ := by
    simp only [Phi, norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
    have h1rj : 0 < 1 - r ^ j := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 hjpos.ne')
    rw [norm_mul, norm_inv, mul_pow, inv_pow]
    have hnum : ‖(1 : ℂ) - (r : ℂ) ^ j‖ ^ 2 = (1 - r ^ j) ^ 2 := by
      have : (1 : ℂ) - (r : ℂ) ^ j = ((1 - r ^ j : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1rj]
    have hden : ‖(1 : ℂ) - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))‖ ^ 2 =
        (1 - r ^ j) ^ 2 * (1 + u j) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hexp : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.sub_im, Complex.one_im, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hpow_re : ((r : ℂ) ^ j).re = r ^ j := by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hpow_im : ((r : ℂ) ^ j).im = 0 := by
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
      rw [hpow_re, hpow_im]
      have hsc : Real.sin ((j : ℝ) * θ) ^ 2 + Real.cos ((j : ℝ) * θ) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq _
      have hcos : Real.cos ((j : ℝ) * θ) = 1 - 2 * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := by
        have h2 := Real.cos_two_mul' ((j : ℝ) * θ / 2)
        have hsc2 := Real.sin_sq_add_cos_sq ((j : ℝ) * θ / 2)
        rw [show 2 * ((j : ℝ) * θ / 2) = (j : ℝ) * θ by ring] at h2
        nlinarith
      simp only [u]
      have hne : (1 - r ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 h1rj.ne'
      field_simp [hne]
      nlinarith
    rw [hnum, hden]
    have hne : (1 - r ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 h1rj.ne'
    have hu0 : 0 ≤ u j := by simp only [u]; positivity
    have h1u : 1 + u j ≠ 0 := by linarith
    field_simp [hne, h1u]
  have hprod_lb : Real.exp ((1 / 2) * ∑ j ∈ Finset.Icc 1 m, min (u j) 1) ≤
      ∏ j ∈ Finset.Icc 1 m, (1 + u j) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
    have hu0 : 0 ≤ u j := by simp only [u]; positivity
    have hmin0 : 0 ≤ min (u j) 1 := le_min hu0 zero_le_one
    have hmin1 : min (u j) 1 ≤ 1 := min_le_right _ _
    have hexp := exp_half_le_one_add hmin0 hmin1
    rw [show (1 / 2 : ℝ) * min (u j) 1 = min (u j) 1 / 2 by ring]
    exact hexp.trans (by linarith [min_le_left (u j) 1])
  have hsq_le : ‖Phi m r θ‖ ^ 2 ≤
      (Real.exp (-(1 / 4) * ∑ j ∈ Finset.Icc 1 m, min (u j) 1)) ^ 2 := by
    rw [hsq, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (-(1 / 4 : ℝ) * ∑ j ∈ Finset.Icc 1 m, min (u j) 1) =
        -((1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 m, min (u j) 1) by push_cast; ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hprod_lb
  have h1 : 0 ≤ ‖Phi m r θ‖ := norm_nonneg _
  have h2 : 0 ≤ Real.exp (-(1 / 4) * ∑ j ∈ Finset.Icc 1 m, min (u j) 1) := (Real.exp_pos _).le
  nlinarith

lemma tail_Phi_bound {v : ℝ} (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1)
    {m : ℕ} (hm : 4 ≤ m) {θ : ℝ}
    (hθ1 : (m : ℝ) ^ (-(7 / 5 : ℝ)) ≤ |θ|) (hθ2 : |θ| ≤ Real.pi) :
    ‖Phi m (Real.exp (-v / m)) θ‖ ≤ Real.exp (-(1 / (9 * Real.pi ^ 2)) * (m : ℝ) ^ (1 / 5 : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let r := Real.exp (-v / m)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hm_pos)
  let u : ℕ → ℝ := fun j => 4 * r ^ j * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 / (1 - r ^ j) ^ 2
  have hcoeff : ∀ j ∈ Finset.Icc 1 m, (4 / 3 : ℝ) * ((m : ℝ) / j) ^ 2 ≤ 4 * r ^ j / (1 - r ^ j) ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hjmR : (j : ℝ) ≤ m := by exact_mod_cast hjm
    have hrj : r ^ j = Real.exp (-((j : ℝ) * v / m)) := by
      simp only [r, ← Real.exp_nat_mul]; congr 1; ring
    have ht_le : (j : ℝ) * v / m ≤ 1 := by
      calc (j : ℝ) * v / m ≤ m * 1 / m := by gcongr
        _ = 1 := by field_simp [hm_pos.ne']
    have hrj_lb : (1 / 3 : ℝ) ≤ r ^ j := by
      rw [hrj]
      have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) he1.le
      exact he_inv.trans (Real.exp_le_exp.mpr (by linarith))
    have h1r_pos : 0 < 1 - r ^ j := sub_pos.mpr (pow_lt_one₀ hr0.le hr1 (by omega))
    have h1r_ub : 1 - r ^ j ≤ (j : ℝ) / m := by
      rw [hrj]
      have hlin : 1 - (j : ℝ) * v / m ≤ Real.exp (-((j : ℝ) * v / m)) := by
        linarith [Real.add_one_le_exp (-((j : ℝ) * v / m))]
      have hvm : (j : ℝ) * v / m ≤ (j : ℝ) / m := by
        calc (j : ℝ) * v / m ≤ (j : ℝ) * 1 / m := by gcongr
          _ = (j : ℝ) / m := by ring
      linarith
    have h1r_sq : (1 - r ^ j) ^ 2 ≤ ((j : ℝ) / m) ^ 2 := by
      nlinarith
    calc (4 / 3 : ℝ) * ((m : ℝ) / j) ^ 2
        = 4 * (1 / 3) / ((j : ℝ) / m) ^ 2 := by field_simp [hj_pos.ne', hm_pos.ne']
      _ ≤ 4 * r ^ j / ((j : ℝ) / m) ^ 2 := by gcongr
      _ ≤ 4 * r ^ j / (1 - r ^ j) ^ 2 := by gcongr
  have hsum_lb : (4 / (9 * Real.pi ^ 2)) * (m : ℝ) ^ (1 / 5 : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 m, min (u j) 1 := by
    by_cases hreg : |θ| ≤ 2 * Real.pi / m
    · have hsub : Finset.Icc 1 (m / 2) ⊆ Finset.Icc 1 m := by
        intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      have hsum_sub : ∑ j ∈ Finset.Icc 1 (m / 2), min (u j) 1 ≤ ∑ j ∈ Finset.Icc 1 m, min (u j) 1 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          le_min (by simp only [u]; positivity) zero_le_one
      have hterm_lb : ∀ j ∈ Finset.Icc 1 (m / 2),
          (4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ)) ≤ min (u j) 1 := by
        intro j hj
        have hj_mem : j ∈ Finset.Icc 1 m := hsub hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj2 : j ≤ m / 2 := (Finset.mem_Icc.mp hj).2
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
        have hj_half : (j : ℝ) ≤ (m : ℝ) / 2 := by
          have : 2 * j ≤ m := by omega
          have : (2 : ℝ) * j ≤ m := by exact_mod_cast this
          linarith
        have harg : |(j : ℝ) * θ / 2| ≤ Real.pi / 2 := by
          rw [abs_div, abs_mul, abs_of_pos hj_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc (j : ℝ) * |θ| / 2 ≤ ((m : ℝ) / 2) * (2 * Real.pi / m) / 2 := by gcongr
            _ = Real.pi / 2 := by field_simp [hm_pos.ne']
        have hsin := Real.mul_abs_le_abs_sin harg
        rw [abs_div, abs_mul, abs_of_pos hj_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
        have hsin_sq : ((j : ℝ) * |θ| / Real.pi) ^ 2 ≤ (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := by
          have h1 : (j : ℝ) * |θ| / Real.pi ≤ |Real.sin ((j : ℝ) * θ / 2)| := by
            calc (j : ℝ) * |θ| / Real.pi = 2 / Real.pi * ((j : ℝ) * |θ| / 2) := by ring
              _ ≤ |Real.sin ((j : ℝ) * θ / 2)| := hsin
          have h2 : ((j : ℝ) * |θ| / Real.pi) ^ 2 ≤ |Real.sin ((j : ℝ) * θ / 2)| ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          rwa [sq_abs] at h2
        have hu_lb : (4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ)) ≤ u j := by
          have hc := hcoeff j hj_mem
          have hθsq : ((m : ℝ) ^ (-(7 / 5 : ℝ))) ^ 2 ≤ |θ| ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _) hθ1 2
          have hrpow : (m : ℝ) ^ 2 * ((m : ℝ) ^ (-(7 / 5 : ℝ))) ^ 2 = (m : ℝ) ^ (-(4 / 5 : ℝ)) := by
            rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_natCast ((m : ℝ) ^ (-(7 / 5 : ℝ))) 2,
              ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
            congr 1; norm_num
          calc (4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ))
              = (4 / (3 * Real.pi ^ 2)) * ((m : ℝ) ^ 2 * ((m : ℝ) ^ (-(7 / 5 : ℝ))) ^ 2) := by rw [hrpow]
            _ ≤ (4 / (3 * Real.pi ^ 2)) * ((m : ℝ) ^ 2 * |θ| ^ 2) := by gcongr
            _ = ((4 / 3 : ℝ) * ((m : ℝ) / j) ^ 2) * ((j : ℝ) * |θ| / Real.pi) ^ 2 := by
                field_simp [hj_pos.ne', Real.pi_pos.ne']
            _ ≤ (4 * r ^ j / (1 - r ^ j) ^ 2) * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := by
                apply mul_le_mul hc hsin_sq (by positivity) (by positivity)
            _ = u j := by simp only [u]; ring
        have hle1 : (4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 := by
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hfrac : 4 / (3 * Real.pi ^ 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; nlinarith
          have hrpow1 : (m : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by norm_num)
          calc (4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ))
              ≤ 1 * 1 := mul_le_mul hfrac hrpow1 (Real.rpow_nonneg hm_pos.le _) zero_le_one
            _ = 1 := one_mul 1
        exact le_min hu_lb hle1
      have hcard : (m : ℝ) / 3 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hnat : m ≤ 3 * (m / 2) := by omega
        have hR : (m : ℝ) ≤ 3 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hrpow_mul : (m : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ)) = (m : ℝ) ^ (1 / 5 : ℝ) := by
        have h1 : (m : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ)) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ)) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hm_pos]
        congr 1; norm_num
      calc (4 / (9 * Real.pi ^ 2)) * (m : ℝ) ^ (1 / 5 : ℝ)
          = ((m : ℝ) / 3) * ((4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ))) := by
            rw [← hrpow_mul]; ring
        _ ≤ ((m / 2 : ℕ) : ℝ) * ((4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ))) := by gcongr
        _ = ∑ _ ∈ Finset.Icc 1 (m / 2), ((4 / (3 * Real.pi ^ 2)) * (m : ℝ) ^ (-(4 / 5 : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, show m / 2 + 1 - 1 = m / 2 by omega, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Icc 1 (m / 2), min (u j) 1 := Finset.sum_le_sum hterm_lb
        _ ≤ ∑ j ∈ Finset.Icc 1 m, min (u j) 1 := hsum_sub
    · push Not at hreg
      have hterm_lb : ∀ j ∈ Finset.Icc 1 m, (Real.sin ((j : ℝ) * θ / 2)) ^ 2 ≤ min (u j) 1 := by
        intro j hj
        refine le_min ?_ (Real.sin_sq_le_one _)
        have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
        have hge1 : (1 : ℝ) ≤ 4 * r ^ j / (1 - r ^ j) ^ 2 := by
          have h1 : (1 : ℝ) ≤ (m : ℝ) / j := (one_le_div hj_pos).mpr hjm
          have h2 : (1 : ℝ) ≤ ((m : ℝ) / j) ^ 2 := by nlinarith
          linarith [hcoeff j hj]
        calc (Real.sin ((j : ℝ) * θ / 2)) ^ 2
            = 1 * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := (one_mul _).symm
          _ ≤ (4 * r ^ j / (1 - r ^ j) ^ 2) * (Real.sin ((j : ℝ) * θ / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right hge1 (sq_nonneg _)
          _ = u j := by simp only [u]; ring
      have hsum_sin := sum_sin_sq_lower (by omega : 0 < m) hreg.le hθ2
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hc_le : 4 / (9 * Real.pi ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hrpow_le : (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) := by
        calc (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
          _ = (m : ℝ) := Real.rpow_one _
      calc (4 / (9 * Real.pi ^ 2)) * (m : ℝ) ^ (1 / 5 : ℝ)
          ≤ (1 / 4 : ℝ) * (m : ℝ) :=
            mul_le_mul hc_le hrpow_le (Real.rpow_nonneg hm_pos.le _) (by norm_num)
        _ = (m : ℝ) / 4 := by ring
        _ ≤ ∑ j ∈ Finset.Icc 1 m, (Real.sin ((j : ℝ) * θ / 2)) ^ 2 := hsum_sin
        _ ≤ ∑ j ∈ Finset.Icc 1 m, min (u j) 1 := Finset.sum_le_sum hterm_lb
  refine (norm_Phi_le_exp_sum m hr0 hr1 θ).trans (Real.exp_le_exp.mpr ?_)
  dsimp only [u] at hsum_lb
  have hmul : -(1 / 4 : ℝ) * (4 / (9 * Real.pi ^ 2) * (m : ℝ) ^ (1 / 5 : ℝ)) =
      -(1 / (9 * Real.pi ^ 2)) * (m : ℝ) ^ (1 / 5 : ℝ) := by ring
  linarith

noncomputable def weight (v : ℝ) (m j : ℕ) : ℝ :=
  (Real.exp (-v / m)) ^ j / (1 - (Real.exp (-v / m)) ^ j)

noncomputable def Emean (v : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (j : ℝ) * weight v m j

noncomputable def Svar (v : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2)

lemma j_mul_weight_eq {v : ℝ} (hv0 : 0 < v) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    (j : ℝ) * weight v m j = ((m : ℝ) / v) * psi ((j : ℝ) * v / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have ht_pos : 0 < (j : ℝ) * v / m := by positivity
  simp only [weight, psi, h_eq_of_ne_zero ht_pos.ne']
  rw [← Real.exp_nat_mul, show (j : ℝ) * (-v / m) = -((j : ℝ) * v / m) by ring]
  have h1e : 1 - Real.exp (-((j : ℝ) * v / m)) ≠ 0 := by
    have : Real.exp (-((j : ℝ) * v / m)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hv0.ne', hm_pos.ne', hj_pos.ne', h1e]

lemma j_sq_mul_weight_var_eq {v : ℝ} (hv0 : 0 < v) {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    (j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) = ((m : ℝ) / v) ^ 2 * f2 ((j : ℝ) * v / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have ht_pos : 0 < (j : ℝ) * v / m := by positivity
  simp only [weight, f2, h_eq_of_ne_zero ht_pos.ne']
  rw [← Real.exp_nat_mul, show (j : ℝ) * (-v / m) = -((j : ℝ) * v / m) by ring]
  have h1e : 1 - Real.exp (-((j : ℝ) * v / m)) ≠ 0 := by
    have : Real.exp (-((j : ℝ) * v / m)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp [hv0.ne', hm_pos.ne', hj_pos.ne', h1e]
  ring

lemma Emean_sub_sq_bound {v : ℝ} (hv0 : 0 < v) (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ m : ℕ, 0 < m → |Emean v m - (m : ℝ) ^ 2| ≤ C₁ * m := by
  obtain ⟨L, hL0, hL⟩ := riemann_sum_lipschitz hv0
    (fun t _ => hasDerivAt_psi t) continuous_psi_deriv.continuousOn
  refine ⟨L / v ^ 2, by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hE : Emean v m = ((m : ℝ) / v) ^ 2 * ((v / m) * ∑ j ∈ Finset.Icc 1 m, psi ((j : ℝ) * v / m)) := by
    simp only [Emean]
    rw [Finset.sum_congr rfl fun j hj => j_mul_weight_eq hv0 hm (Finset.mem_Icc.mp hj).1,
      ← Finset.mul_sum]
    field_simp [hv0.ne', hm_pos.ne']
  have hdiff : Emean v m - (m : ℝ) ^ 2 =
      ((m : ℝ) / v) ^ 2 * ((v / m) * (∑ j ∈ Finset.Icc 1 m, psi ((j : ℝ) * v / m)) - ∫ t in (0 : ℝ)..v, psi t) := by
    rw [hE, ← hvsad]
    field_simp [hv0.ne']
  rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((m : ℝ) / v) ^ 2)]
  calc ((m : ℝ) / v) ^ 2 * |(v / m) * (∑ j ∈ Finset.Icc 1 m, psi ((j : ℝ) * v / m)) - ∫ t in (0 : ℝ)..v, psi t|
      ≤ ((m : ℝ) / v) ^ 2 * (L / m) := mul_le_mul_of_nonneg_left (hL m hm) (by positivity)
    _ = (L / v ^ 2) * m := by field_simp [hv0.ne', hm_pos.ne']

lemma tendsto_Svar_div_cube {v : ℝ} (hv0 : 0 < v) (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    Tendsto (fun m : ℕ => Svar v m / (m : ℝ) ^ 3) atTop
      (𝓝 ((2 - 3 * Real.exp (-v)) / (v * (1 - Real.exp (-v))))) := by
  obtain ⟨L, hL0, hL⟩ := riemann_sum_lipschitz hv0
    (fun t _ => hasDerivAt_f2 t) continuous_f2_deriv.continuousOn
  have hlim_riem : Tendsto (fun m : ℕ => (v / m) * ∑ j ∈ Finset.Icc 1 m, f2 ((j : ℝ) * v / m))
      atTop (𝓝 (∫ t in (0 : ℝ)..v, f2 t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun m : ℕ => L / m) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with m hm
      simpa [Real.norm_eq_abs] using hL m hm
    · simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun m : ℕ => ((v / m) * ∑ j ∈ Finset.Icc 1 m, f2 ((j : ℝ) * v / m)) / v ^ 3)
      atTop (𝓝 ((∫ t in (0 : ℝ)..v, f2 t) / v ^ 3)) :=
    hlim_riem.div_const (v ^ 3)
  have hval : (∫ t in (0 : ℝ)..v, f2 t) / v ^ 3 = (2 - 3 * Real.exp (-v)) / (v * (1 - Real.exp (-v))) := by
    rw [integral_f2_eq hv0 hvsad]
    have hb_ne : 1 - Real.exp (-v) ≠ 0 := by
      have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv0)
      linarith
    field_simp [hv0.ne', hb_ne]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  simp only [Svar]
  rw [Finset.sum_congr rfl fun j hj => j_sq_mul_weight_var_eq hv0 hm (Finset.mem_Icc.mp hj).1,
    ← Finset.mul_sum]
  field_simp [hv0.ne', hm_pos.ne']

lemma central_arc_pointwise {v C₁ : ℝ} (hv0 : (1 / 2 : ℝ) ≤ v)
    (hE : ∀ m : ℕ, 0 < m → |Emean v m - (m : ℝ) ^ 2| ≤ C₁ * m)
    {m n : ℕ} (hm : 32 ≤ m) (hn1 : m ^ 2 ≤ n) (hn2 : n < (m + 1) ^ 2)
    (hη : (C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1)
    {θ : ℝ} (hθ : |θ| ≤ (m : ℝ) ^ (-(7 / 5 : ℝ))) :
    |(Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m (Real.exp (-v / m)) θ).re -
        Real.exp (-(1 / 2) * Svar v m * θ ^ 2)| ≤
      2 * ((C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ))) *
        Real.exp (-(1 / 2) * Svar v m * θ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hv_pos : 0 < v := by linarith
  let r := Real.exp (-v / m)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hm_pos)
  let δ := (m : ℝ) ^ (-(7 / 5 : ℝ))
  have hm_pow : 4 ≤ (m : ℝ) ^ (2 / 5 : ℝ) := by
    have h5 : (4 : ℝ) ^ (5 : ℕ) ≤ ((m : ℝ) ^ (2 / 5 : ℝ)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (2 / 5 : ℝ)) 5, ← Real.rpow_mul hm_pos.le,
        show (2 / 5 : ℝ) * (5 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hm32 : (32 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg hm_pos.le _) (by norm_num)).mp h5
  have h2mδ : 2 * (m : ℝ) * δ ≤ 1 / 2 := by
    have hmul : (m : ℝ) * δ = (m : ℝ) ^ (-(2 / 5 : ℝ)) := by
      simp only [δ]
      have h1 : (m : ℝ) * (m : ℝ) ^ (-(7 / 5 : ℝ)) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(7 / 5 : ℝ)) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    rw [mul_assoc, hmul, Real.rpow_neg hm_pos.le]
    have hinv : ((m : ℝ) ^ (2 / 5 : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hm_pow
    linarith
  have hmθ_le : (m : ℝ) * |θ| ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hθ hm_pos.le
    linarith
  let z : ℕ → ℂ := fun j =>
    (weight v m j : ℂ) * (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) - 1)
  have hjw_le : ∀ j ∈ Finset.Icc 1 m, 0 ≤ (j : ℝ) * weight v m j ∧ (j : ℝ) * weight v m j ≤ 2 * m := by
    intro j hj
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    rw [j_mul_weight_eq hv_pos (by omega) hj_pos]
    refine ⟨by exact mul_nonneg (by positivity) (psi_pos _).le, ?_⟩
    have hpsi1 : psi ((j : ℝ) * v / m) ≤ 1 := psi_le_one (by positivity)
    have hmv : (m : ℝ) / v ≤ 2 * m := by
      rw [div_le_iff₀ hv_pos]; nlinarith
    calc ((m : ℝ) / v) * psi ((j : ℝ) * v / m) ≤ (2 * m) * 1 :=
          mul_le_mul hmv hpsi1 (psi_pos _).le (by positivity)
      _ = 2 * m := mul_one _
  have hz_norm : ∀ j ∈ Finset.Icc 1 m, ‖z j‖ ≤ 2 * (m : ℝ) * |θ| := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hw_nonneg : 0 ≤ weight v m j := by
      have h1 := (hjw_le j hj).1
      exact nonneg_of_mul_nonneg_right h1 hj_pos
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
    have hexp_eq : Complex.I * (j : ℂ) * (θ : ℂ) = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_eq]
    have hcexp := norm_cexp_ofReal_mul_I_sub_one_le ((j : ℝ) * θ)
    rw [abs_mul, abs_of_pos hj_pos] at hcexp
    calc weight v m j * ‖Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ weight v m j * ((j : ℝ) * |θ|) := mul_le_mul_of_nonneg_left hcexp hw_nonneg
      _ = ((j : ℝ) * weight v m j) * |θ| := by ring
      _ ≤ (2 * m) * |θ| := mul_le_mul_of_nonneg_right (hjw_le j hj).2 (abs_nonneg θ)
  have hPhi_exp : Phi m r θ = Complex.exp (∑ j ∈ Finset.Icc 1 m, Complex.log (1 - z j)⁻¹) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hz_half : ‖z j‖ ≤ 1 / 2 := (hz_norm j hj).trans (by linarith)
    have h1z_ne : 1 - z j ≠ 0 := by
      intro h0
      have h1 : z j = 1 := (sub_eq_zero.mp h0).symm
      have h2 := congrArg norm h1
      rw [norm_one] at h2
      linarith
    rw [Complex.exp_log (inv_ne_zero h1z_ne)]
    have hj_pos : 0 < j := (Finset.mem_Icc.mp hj).1
    have h1rj : (1 : ℂ) - (r : ℂ) ^ j ≠ 0 := by
      have hlt : r ^ j < 1 := pow_lt_one₀ hr0.le hr1 hj_pos.ne'
      have hneR : 1 - r ^ j ≠ 0 := by linarith
      exact_mod_cast hneR
    have h1z_eq : 1 - z j =
        (1 - (r : ℂ) ^ j * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))) * (1 - (r : ℂ) ^ j)⁻¹ := by
      have hzj : z j = ((r : ℂ) ^ j / (1 - (r : ℂ) ^ j)) *
          (Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) - 1) := by
        simp only [z, weight, r, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub,
          Complex.ofReal_one]
      rw [hzj]
      field_simp [h1rj]
      ring
    rw [h1z_eq, mul_inv, inv_inv, mul_comm]
  have hterm_err : ∀ j ∈ Finset.Icc 1 m,
      ‖Complex.log (1 - z j)⁻¹ -
        (Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
          (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2)‖ ≤
        10 * (m : ℝ) ^ 3 * |θ| ^ 3 := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    have hw_nonneg : 0 ≤ weight v m j := nonneg_of_mul_nonneg_right (hjw_le j hj).1 hj_pos
    have hz_le : ‖z j‖ ≤ 2 * (m : ℝ) * |θ| := hz_norm j hj
    have hz_half : ‖z j‖ ≤ 1 / 2 := hz_le.trans (by linarith)
    have hz_lt1 : ‖z j‖ < 1 := lt_of_le_of_lt hz_half (by norm_num)
    let u : ℂ := Complex.I * (j : ℂ) * (θ : ℂ)
    have hu_norm : ‖u‖ = (j : ℝ) * |θ| := by
      simp only [u, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
    have hu_le1 : ‖u‖ ≤ 1 := by
      rw [hu_norm]
      calc (j : ℝ) * |θ| ≤ (m : ℝ) * |θ| := mul_le_mul_of_nonneg_right hjm (abs_nonneg θ)
        _ ≤ 1 / 4 := hmθ_le
        _ ≤ 1 := by norm_num
    -- Piece 1: log (1 - z)⁻¹ - (z + z^2 / 2)
    have hp1 : ‖Complex.log (1 - z j)⁻¹ - (z j + z j ^ 2 / 2)‖ ≤
        (16 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 := by
      have hlog := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 2 hz_lt1
      have htay : Complex.logTaylor 3 (-z j) = -(z j + z j ^ 2 / 2) := by
        simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num
        ring
      rw [htay, ← sub_eq_add_neg] at hlog
      have hinv2 : (1 - ‖z j‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      calc ‖Complex.log (1 - z j)⁻¹ - (z j + z j ^ 2 / 2)‖
          ≤ ‖z j‖ ^ 3 * (1 - ‖z j‖)⁻¹ / 3 := by norm_num at hlog; exact hlog
        _ ≤ (2 * (m : ℝ) * |θ|) ^ 3 * 2 / 3 := by
            gcongr
        _ = (16 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 := by ring
    -- Piece 2: z - w * (u + u^2 / 2)
    have hp2 : ‖z j - (weight v m j : ℂ) * (u + u ^ 2 / 2)‖ ≤
        (2 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 := by
      have hexp3 := Complex.exp_bound' (x := u) (n := 3) (by linarith)
      have hsum3 : ∑ k ∈ Finset.range 3, u ^ k / (k.factorial : ℂ) = 1 + u + u ^ 2 / 2 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        norm_num
      rw [hsum3] at hexp3
      have hdiff : z j - (weight v m j : ℂ) * (u + u ^ 2 / 2) =
          (weight v m j : ℂ) * (Complex.exp u - (1 + u + u ^ 2 / 2)) := by
        simp only [z, u]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nonneg]
      have h3fac : (3 : ℕ).factorial = 6 := by decide
      rw [h3fac] at hexp3
      calc weight v m j * ‖Complex.exp u - (1 + u + u ^ 2 / 2)‖
          ≤ weight v m j * (‖u‖ ^ 3 / 6 * 2) := mul_le_mul_of_nonneg_left (by simpa using hexp3) hw_nonneg
        _ = ((j : ℝ) * weight v m j) * (j : ℝ) ^ 2 * |θ| ^ 3 / 3 := by rw [hu_norm]; ring
        _ ≤ (2 * m) * (m : ℝ) ^ 2 * |θ| ^ 3 / 3 := by
            have hjw2 := (hjw_le j hj).2
            gcongr
        _ = (2 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 := by ring
    -- Piece 3: z^2 / 2 - (w^2 / 2) * u^2
    have hp3 : ‖z j ^ 2 / 2 - ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2‖ ≤
        4 * (m : ℝ) ^ 3 * |θ| ^ 3 := by
      have hfac : z j ^ 2 / 2 - ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2 =
          ((weight v m j : ℂ) ^ 2 / 2) * ((Complex.exp u - 1 - u) * ((Complex.exp u - 1) + u)) := by
        simp only [z, u]; ring
      rw [hfac, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hw_nonneg, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_mul]
      have he1 : ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hu_le1
      have he2 : ‖Complex.exp u - 1‖ ≤ ‖u‖ := by
        have hexp_eq : u = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by simp only [u]; push_cast; ring
        rw [hu_norm, hexp_eq]
        simpa [abs_mul, abs_of_pos hj_pos] using norm_cexp_ofReal_mul_I_sub_one_le ((j : ℝ) * θ)
      have he3 : ‖(Complex.exp u - 1) + u‖ ≤ 2 * ‖u‖ := by
        calc ‖(Complex.exp u - 1) + u‖ ≤ ‖Complex.exp u - 1‖ + ‖u‖ := norm_add_le _ _
          _ ≤ ‖u‖ + ‖u‖ := add_le_add he2 le_rfl
          _ = 2 * ‖u‖ := by ring
      calc weight v m j ^ 2 / 2 * (‖Complex.exp u - 1 - u‖ * ‖Complex.exp u - 1 + u‖)
          ≤ weight v m j ^ 2 / 2 * (‖u‖ ^ 2 * (2 * ‖u‖)) := by
            apply mul_le_mul_of_nonneg_left (mul_le_mul he1 he3 (norm_nonneg _) (sq_nonneg _)) (by positivity)
        _ = ((j : ℝ) * weight v m j) ^ 2 * (j : ℝ) * |θ| ^ 3 := by rw [hu_norm]; ring
        _ ≤ (2 * m) ^ 2 * (m : ℝ) * |θ| ^ 3 := by
            have hjw2 := (hjw_le j hj).2
            have hjw1 := (hjw_le j hj).1
            gcongr
        _ = 4 * (m : ℝ) ^ 3 * |θ| ^ 3 := by ring
    -- Combine pieces 1, 2, 3
    have hpoly : (weight v m j : ℂ) * (u + u ^ 2 / 2) + ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2 =
        Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
          (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2 := by
      have hu2 : u ^ 2 = -((j : ℂ) ^ 2 * (θ : ℂ) ^ 2) := by
        simp only [u]
        rw [mul_pow, mul_pow, Complex.I_sq]
        ring
      rw [hu2]
      simp only [u]
      push_cast
      ring
    have hsplit : Complex.log (1 - z j)⁻¹ -
        (Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
          (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2) =
        (Complex.log (1 - z j)⁻¹ - (z j + z j ^ 2 / 2)) +
        (z j - (weight v m j : ℂ) * (u + u ^ 2 / 2)) +
        (z j ^ 2 / 2 - ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2) := by
      rw [← hpoly]; ring
    rw [hsplit]
    calc ‖(Complex.log (1 - z j)⁻¹ - (z j + z j ^ 2 / 2)) +
            (z j - (weight v m j : ℂ) * (u + u ^ 2 / 2)) +
            (z j ^ 2 / 2 - ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2)‖
        ≤ ‖Complex.log (1 - z j)⁻¹ - (z j + z j ^ 2 / 2)‖ +
          ‖z j - (weight v m j : ℂ) * (u + u ^ 2 / 2)‖ +
          ‖z j ^ 2 / 2 - ((weight v m j : ℂ) ^ 2 / 2) * u ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (16 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 +
          (2 / 3 : ℝ) * (m : ℝ) ^ 3 * |θ| ^ 3 +
          4 * (m : ℝ) ^ 3 * |θ| ^ 3 := add_le_add (add_le_add hp1 hp2) hp3
      _ = 10 * (m : ℝ) ^ 3 * |θ| ^ 3 := by ring
  let B : ℂ := (-Complex.I * (n : ℂ) * (θ : ℂ) + ∑ j ∈ Finset.Icc 1 m, Complex.log (1 - z j)⁻¹) -
      ((-(1 / 2 : ℝ) * Svar v m * θ ^ 2 : ℝ) : ℂ)
  have hB_norm : ‖B‖ ≤ (C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have hB_eq : B = Complex.I * ((Emean v m - (n : ℝ) : ℝ) : ℂ) * (θ : ℂ) +
        ∑ j ∈ Finset.Icc 1 m, (Complex.log (1 - z j)⁻¹ -
          (Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
            (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2)) := by
      simp only [B, Emean, Svar, Finset.sum_sub_distrib]
      push_cast
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hB_eq]
    have hEn : |Emean v m - (n : ℝ)| ≤ (C₁ + 3) * m := by
      have h1 := hE m (by omega)
      have hn1R : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn1
      have hn2R : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn2.le
      have hnm : |(n : ℝ) - (m : ℝ) ^ 2| ≤ 3 * m := by
        rw [abs_of_nonneg (by linarith)]
        push_cast at hn2R
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith
      calc |Emean v m - (n : ℝ)| = |(Emean v m - (m : ℝ) ^ 2) - ((n : ℝ) - (m : ℝ) ^ 2)| := by ring_nf
        _ ≤ |Emean v m - (m : ℝ) ^ 2| + |(n : ℝ) - (m : ℝ) ^ 2| := abs_sub _ _
        _ ≤ C₁ * m + 3 * m := add_le_add h1 hnm
        _ = (C₁ + 3) * m := by ring
    have hfirst : ‖Complex.I * ((Emean v m - (n : ℝ) : ℝ) : ℂ) * (θ : ℂ)‖ ≤
        (C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) := by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hmul : (m : ℝ) * δ = (m : ℝ) ^ (-(2 / 5 : ℝ)) := by
        simp only [δ]
        have h1 : (m : ℝ) * (m : ℝ) ^ (-(7 / 5 : ℝ)) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(7 / 5 : ℝ)) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_add hm_pos]; congr 1; norm_num
      calc |Emean v m - (n : ℝ)| * |θ|
          ≤ ((C₁ + 3) * m) * δ := mul_le_mul hEn hθ (abs_nonneg θ) (by
            have : 0 ≤ (C₁ + 3) * m := le_trans (abs_nonneg _) hEn; exact this)
        _ = (C₁ + 3) * ((m : ℝ) * δ) := by ring
        _ = (C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) := by rw [hmul]
    have hsecond : ‖∑ j ∈ Finset.Icc 1 m, (Complex.log (1 - z j)⁻¹ -
          (Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
            (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2))‖ ≤
        10 * (m : ℝ) ^ (-(1 / 5 : ℝ)) := by
      have hmul3 : (m : ℝ) ^ 4 * δ ^ 3 = (m : ℝ) ^ (-(1 / 5 : ℝ)) := by
        simp only [δ]
        rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_natCast ((m : ℝ) ^ (-(7 / 5 : ℝ))) 3,
          ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
        congr 1; norm_num
      calc _ ≤ ∑ j ∈ Finset.Icc 1 m, ‖Complex.log (1 - z j)⁻¹ -
              (Complex.I * ((j : ℝ) * weight v m j : ℂ) * (θ : ℂ) -
                (1 / 2 : ℂ) * ((j : ℝ) ^ 2 * (weight v m j + (weight v m j) ^ 2) : ℂ) * (θ : ℂ) ^ 2)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.Icc 1 m, (10 * (m : ℝ) ^ 3 * |θ| ^ 3) := Finset.sum_le_sum hterm_err
        _ = (m : ℝ) * (10 * (m : ℝ) ^ 3 * |θ| ^ 3) := by
            rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
        _ = 10 * (m : ℝ) ^ 4 * |θ| ^ 3 := by ring
        _ ≤ 10 * (m : ℝ) ^ 4 * δ ^ 3 := by
            have hθ3 : |θ| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
            gcongr
        _ = 10 * (m : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [mul_assoc, hmul3]
    exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  have hprod_eq : Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ =
      (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ) * Complex.exp B := by
    rw [hPhi_exp, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [B]; ring
  have hre_diff : |(Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ).re -
      Real.exp (-(1 / 2) * Svar v m * θ ^ 2)| ≤
      ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ -
        (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ)‖ := by
    have h := Complex.abs_re_le_norm
      (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ -
        (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact h
  refine hre_diff.trans ?_
  rw [hprod_eq, show (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ) * Complex.exp B -
      (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ) =
      (Real.exp (-(1 / 2) * Svar v m * θ ^ 2) : ℂ) * (Complex.exp B - 1) by ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexpB : ‖Complex.exp B - 1‖ ≤ 2 * ‖B‖ := Complex.norm_exp_sub_one_le (hB_norm.trans hη)
  calc Real.exp (-(1 / 2) * Svar v m * θ ^ 2) * ‖Complex.exp B - 1‖
      ≤ Real.exp (-(1 / 2) * Svar v m * θ ^ 2) * (2 * ‖B‖) :=
        mul_le_mul_of_nonneg_left hexpB (Real.exp_pos _).le
    _ ≤ Real.exp (-(1 / 2) * Svar v m * θ ^ 2) *
          (2 * ((C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ)))) := by
        gcongr
    _ = 2 * ((C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ))) *
          Real.exp (-(1 / 2) * Svar v m * θ ^ 2) := by ring

lemma tendsto_gaussian_central {v : ℝ} (hv0 : (1 / 2 : ℝ) ≤ v)
    (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    Tendsto (fun m : ℕ =>
      Real.sqrt (Svar v m) *
        ∫ θ in (-(m : ℝ) ^ (-(7 / 5 : ℝ)))..((m : ℝ) ^ (-(7 / 5 : ℝ))),
          Real.exp (-(1 / 2) * Svar v m * θ ^ 2))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  have hv_pos : 0 < v := by linarith
  have hb_pos : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv_pos))
  have hc2_pos : 0 < (2 - 3 * Real.exp (-v)) / (v * (1 - Real.exp (-v))) :=
    div_pos (two_sub_three_exp_neg_pos hv0) (mul_pos hv_pos hb_pos)
  have hS := tendsto_Svar_div_cube hv_pos hvsad
  have hcut_top : Tendsto (fun m : ℕ => Real.sqrt (Svar v m) * (m : ℝ) ^ (-(7 / 5 : ℝ))) atTop atTop := by
    have hsqrt_lim : Tendsto (fun m : ℕ => Real.sqrt (Svar v m / (m : ℝ) ^ 3)) atTop
        (𝓝 (Real.sqrt ((2 - 3 * Real.exp (-v)) / (v * (1 - Real.exp (-v)))))) :=
      (Real.continuous_sqrt.tendsto _).comp hS
    have hm10 : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 / 10 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
    have hprod : Tendsto (fun m : ℕ => Real.sqrt (Svar v m / (m : ℝ) ^ 3) * (m : ℝ) ^ (1 / 10 : ℝ))
        atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr hc2_pos) hsqrt_lim hm10
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3),
      Real.sqrt_eq_rpow ((m : ℝ) ^ 3), ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le,
      div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
    rw [mul_comm]
    congr 1
    rw [← Real.rpow_sub hm_pos]
    congr 1; norm_num
  have hcut_bot : Tendsto (fun m : ℕ => -(Real.sqrt (Svar v m) * (m : ℝ) ^ (-(7 / 5 : ℝ)))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hcut_top
  have hgauss := intervalIntegral_tendsto_integral (μ := volume)
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)) hcut_bot hcut_top
  have hval : (∫ x : ℝ, Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]
    congr 1; ring
  rw [hval] at hgauss
  refine hgauss.congr' ?_
  filter_upwards [hS.eventually (Ioi_mem_nhds (half_lt_self hc2_pos)), eventually_gt_atTop 0] with m hmS hm0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  have hS_pos : 0 < Svar v m := by
    have : 0 < Svar v m / (m : ℝ) ^ 3 := lt_trans (half_pos hc2_pos) hmS
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have hchg := intervalIntegral.smul_integral_comp_mul_left
    (f := fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2))
    (a := -((m : ℝ) ^ (-(7 / 5 : ℝ)))) (b := (m : ℝ) ^ (-(7 / 5 : ℝ)))
    (Real.sqrt (Svar v m))
  rw [smul_eq_mul, mul_neg] at hchg
  rw [← hchg]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 1
  rw [mul_pow, Real.sq_sqrt hS_pos.le]
  ring

lemma uniform_local_clt {v : ℝ} (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1)
    (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ^ 2 ≤ n → n < (m + 1) ^ 2 →
      |Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m))) - 1| < ε := by
  have hv_pos : 0 < v := by linarith
  have hb_pos : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv_pos))
  let c2 : ℝ := (2 - 3 * Real.exp (-v)) / (v * (1 - Real.exp (-v)))
  have hc2_pos : 0 < c2 := div_pos (two_sub_three_exp_neg_pos hv0) (mul_pos hv_pos hb_pos)
  obtain ⟨C₁, hC₁, hE⟩ := Emean_sub_sq_bound hv_pos hvsad
  let η : ℕ → ℝ := fun m => (C₁ + 3) * (m : ℝ) ^ (-(2 / 5 : ℝ)) + 10 * (m : ℝ) ^ (-(1 / 5 : ℝ))
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(2 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 / 5 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
    simpa [η] using (h1.const_mul (C₁ + 3)).add (h2.const_mul 10)
  have hS_lim : Tendsto (fun m : ℕ => Svar v m / (m : ℝ) ^ 3) atTop (𝓝 c2) :=
    tendsto_Svar_div_cube hv_pos hvsad
  let c_tail : ℝ := 1 / (9 * Real.pi ^ 2)
  have hct_pos : 0 < c_tail := by positivity
  have htail_lim : Tendsto (fun m : ℕ =>
      Real.sqrt (Svar v m) * (2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)))) atTop (𝓝 0) := by
    let x : ℕ → ℝ := fun m => c_tail * (m : ℝ) ^ (1 / 5 : ℝ)
    have hx_top : Tendsto x atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hct_pos
    have hpow_exp : Tendsto (fun m : ℕ =>
        (2 * Real.pi * Real.sqrt (c2 + 1) / c_tail ^ 8) * (x m ^ 8 * Real.exp (-x m))) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hx_top).const_mul _
    refine squeeze_zero' ?_ ?_ hpow_exp
    · exact Eventually.of_forall fun m => by positivity
    · filter_upwards [hS_lim.eventually (Iio_mem_nhds (lt_add_one c2)), eventually_ge_atTop 1] with m hmS hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hS_le : Svar v m ≤ (c2 + 1) * (m : ℝ) ^ 3 := by
        have h := hmS.le
        rwa [div_le_iff₀ (by positivity)] at h
      have hsqrt_le : Real.sqrt (Svar v m) ≤ Real.sqrt (c2 + 1) * (m : ℝ) ^ (8 / 5 : ℝ) := by
        calc Real.sqrt (Svar v m) ≤ Real.sqrt ((c2 + 1) * (m : ℝ) ^ 3) := Real.sqrt_le_sqrt hS_le
          _ = Real.sqrt (c2 + 1) * Real.sqrt ((m : ℝ) ^ 3) := Real.sqrt_mul (by linarith) _
          _ = Real.sqrt (c2 + 1) * (m : ℝ) ^ (3 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow ((m : ℝ) ^ 3), ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]
              congr 2; norm_num
          _ ≤ Real.sqrt (c2 + 1) * (m : ℝ) ^ (8 / 5 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num))
                (Real.sqrt_nonneg _)
      have hx8 : (m : ℝ) ^ (8 / 5 : ℝ) = x m ^ 8 / c_tail ^ 8 := by
        simp only [x, mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 5 : ℝ)) 8,
          ← Real.rpow_mul hm_pos.le]
        rw [show (1 / 5 : ℝ) * (8 : ℕ) = 8 / 5 by norm_num]
        field_simp [hct_pos.ne']
      calc Real.sqrt (Svar v m) * (2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)))
          ≤ (Real.sqrt (c2 + 1) * (m : ℝ) ^ (8 / 5 : ℝ)) *
              (2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ))) := by gcongr
        _ = (2 * Real.pi * Real.sqrt (c2 + 1) / c_tail ^ 8) * (x m ^ 8 * Real.exp (-x m)) := by
            rw [hx8, show -c_tail * (m : ℝ) ^ (1 / 5 : ℝ) = -x m by simp only [x]; ring]
            ring
  let G : ℕ → ℝ := fun m =>
    Real.sqrt (Svar v m) *
      ∫ θ in (-(m : ℝ) ^ (-(7 / 5 : ℝ)))..((m : ℝ) ^ (-(7 / 5 : ℝ))),
        Real.exp (-(1 / 2) * Svar v m * θ ^ 2)
  have hG_lim : Tendsto G atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
    tendsto_gaussian_central hv0 hvsad
  let tot_err : ℕ → ℝ := fun m =>
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (|G m - Real.sqrt (2 * Real.pi)| + 2 * η m * G m +
        Real.sqrt (Svar v m) * (2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ))))
  have htot_lim : Tendsto tot_err atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => |G m - Real.sqrt (2 * Real.pi)|) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hG_lim
    have h2 : Tendsto (fun m => 2 * η m * G m) atTop (𝓝 0) := by
      simpa using ((hη_lim.const_mul 2).mul hG_lim)
    simpa [tot_err] using ((h1.add h2).add htail_lim).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  intro ε hε
  filter_upwards [eventually_ge_atTop 32, hη_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hS_lim.eventually (Ioi_mem_nhds (half_lt_self hc2_pos)), htot_lim.eventually (Iio_mem_nhds hε)] with
    m hm32 hη1 hmS htot_lt
  intro n hn1 hn2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  let r := Real.exp (-v / m)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hm_pos)
  let δ := (m : ℝ) ^ (-(7 / 5 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hm_pos _
  have hδ_le_pi : δ ≤ Real.pi := by
    have h1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by norm_num)
    linarith [Real.pi_gt_three]
  have hS_pos : 0 < Svar v m := by
    have : 0 < Svar v m / (m : ℝ) ^ 3 := lt_trans (half_pos hc2_pos) hmS
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  let F : ℝ → ℝ := fun θ => (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul (continuous_Phi m hr0 hr1))
  have hsplit_int : (∫ θ in (-Real.pi)..Real.pi, F θ) =
      (∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in (-δ)..δ, F θ) + (∫ θ in δ..Real.pi, F θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
          (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)]
  have hrew : Real.sqrt (2 * Real.pi * Svar v m) * ((P m n : ℝ) * r ^ n / genReal m r) - 1 =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (Svar v m) * (∫ θ in (-Real.pi)..Real.pi, F θ) - Real.sqrt (2 * Real.pi)) := by
    rw [P_mul_pow_div_genReal m n hr0 hr1, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    field_simp [hsp]
    dsimp only [F]
    simp only [neg_mul]
    linear_combination
      (Real.sqrt (Svar v m) *
        ∫ θ in (-Real.pi)..Real.pi, (Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) * Phi m r θ).re) * hsq
  have hF_tail : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      |F θ| ≤ Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
    intro θ h1 h2
    have hnorm := Complex.abs_re_le_norm (Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) * Phi m r θ)
    rw [norm_mul] at hnorm
    have hce : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
      have : -Complex.I * (n : ℂ) * (θ : ℂ) = (((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hce, one_mul] at hnorm
    exact hnorm.trans (tail_Phi_bound hv0 hv1 (by omega) h1 h2)
  have hint_left : |∫ θ in (-Real.pi)..(-δ), F θ| ≤
      Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
    calc |∫ θ in (-Real.pi)..(-δ), F θ|
        ≤ ∫ θ in (-Real.pi)..(-δ), |F θ| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _ in (-Real.pi)..(-δ), Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hF_cont.abs.intervalIntegrable _ _)
            intervalIntegrable_const ?_
          intro θ hθ
          refine hF_tail θ ?_ ?_
          · rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
          · rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
      _ = (Real.pi - δ) * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          gcongr; linarith
  have hint_right : |∫ θ in δ..Real.pi, F θ| ≤
      Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
    calc |∫ θ in δ..Real.pi, F θ|
        ≤ ∫ θ in δ..Real.pi, |F θ| := intervalIntegral.abs_integral_le_integral_abs hδ_le_pi
      _ ≤ ∫ _ in δ..Real.pi, Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          refine intervalIntegral.integral_mono_on hδ_le_pi (hF_cont.abs.intervalIntegrable _ _)
            intervalIntegrable_const ?_
          intro θ hθ
          refine hF_tail θ ?_ ?_
          · rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1
          · rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2
      _ = (Real.pi - δ) * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by
          gcongr; linarith
  have hgauss_cont : Continuous (fun θ : ℝ => Real.exp (-(1 / 2) * Svar v m * θ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hint_cent : |(∫ θ in (-δ)..δ, F θ) - ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2)| ≤
      2 * η m * ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2) := by
    rw [← intervalIntegral.integral_sub (hF_cont.intervalIntegrable _ _) (hgauss_cont.intervalIntegrable _ _)]
    calc |∫ θ in (-δ)..δ, (F θ - Real.exp (-(1 / 2) * Svar v m * θ ^ 2))|
        ≤ ∫ θ in (-δ)..δ, |F θ - Real.exp (-(1 / 2) * Svar v m * θ ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ θ in (-δ)..δ, (2 * η m * Real.exp (-(1 / 2) * Svar v m * θ ^ 2)) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((hF_cont.sub hgauss_cont).abs.intervalIntegrable _ _)
            ((continuous_const.mul hgauss_cont).intervalIntegrable _ _) ?_
          intro θ hθ
          have habs : |θ| ≤ δ := abs_le.mpr ⟨hθ.1, hθ.2⟩
          exact central_arc_pointwise hv0 hE hm32 hn1 hn2 hη1 habs
      _ = 2 * η m * ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2) :=
          intervalIntegral.integral_const_mul _ _
  have hle_tot : |Real.sqrt (2 * Real.pi * Svar v m) * ((P m n : ℝ) * r ^ n / genReal m r) - 1| ≤
      tot_err m := by
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hsplit_int]
    have hdecomp : Real.sqrt (Svar v m) *
          ((∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in (-δ)..δ, F θ) + (∫ θ in δ..Real.pi, F θ)) -
          Real.sqrt (2 * Real.pi) =
        (G m - Real.sqrt (2 * Real.pi)) +
        Real.sqrt (Svar v m) * ((∫ θ in (-δ)..δ, F θ) - ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2)) +
        Real.sqrt (Svar v m) * ((∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in δ..Real.pi, F θ)) := by
      simp only [G, δ]; ring
    rw [hdecomp]
    calc |(G m - Real.sqrt (2 * Real.pi)) +
            Real.sqrt (Svar v m) * ((∫ θ in (-δ)..δ, F θ) - ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2)) +
            Real.sqrt (Svar v m) * ((∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in δ..Real.pi, F θ))|
        ≤ |G m - Real.sqrt (2 * Real.pi)| +
          |Real.sqrt (Svar v m) * ((∫ θ in (-δ)..δ, F θ) - ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2))| +
          |Real.sqrt (Svar v m) * ((∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in δ..Real.pi, F θ))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ |G m - Real.sqrt (2 * Real.pi)| + 2 * η m * G m +
            Real.sqrt (Svar v m) * (2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ))) := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            calc Real.sqrt (Svar v m) * |(∫ θ in (-δ)..δ, F θ) - ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2)|
                ≤ Real.sqrt (Svar v m) * (2 * η m * ∫ θ in (-δ)..δ, Real.exp (-(1 / 2) * Svar v m * θ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hint_cent (Real.sqrt_nonneg _)
              _ = 2 * η m * G m := by simp only [G, δ]; ring
          · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            calc |(∫ θ in (-Real.pi)..(-δ), F θ) + (∫ θ in δ..Real.pi, F θ)|
                ≤ |∫ θ in (-Real.pi)..(-δ), F θ| + |∫ θ in δ..Real.pi, F θ| := abs_add_le _ _
              _ ≤ Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) +
                  Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := add_le_add hint_left hint_right
              _ = 2 * Real.pi * Real.exp (-c_tail * (m : ℝ) ^ (1 / 5 : ℝ)) := by ring
  exact lt_of_le_of_lt hle_tot htot_lt

/-! ### Section 5: Uniform asymptotic envelope and final liminf theorem -/

lemma factor5_identity {v : ℝ} (hv0 : 0 < v) {m n : ℕ} (hm : 0 < m)
    (hn1 : m ^ 2 ≤ n) (hn2 : n < (m + 1) ^ 2) :
    let b := 1 - Real.exp (-v)
    let d := Real.exp (2 * v) / b
    let s := ((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)
    let δsq := s - (Real.sqrt n - (m : ℝ))
    0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ δsq ∧ δsq ≤ 1 / (2 * m) ∧
      (Real.exp (v * (n : ℝ) / m) / Real.exp (v * m)) * (d ^ m / Real.rpow d (Real.sqrt n)) =
        Real.rpow b s * Real.rpow d δsq := by
  intro b d s δsq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb_pos : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv0))
  have hd_pos : 0 < d := div_pos (Real.exp_pos _) hb_pos
  have hn1R : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ (m : ℝ) ^ 2 + 2 * m := by
    have : n ≤ m ^ 2 + 2 * m := by nlinarith
    exact_mod_cast this
  have hs0 : 0 ≤ s := by simp only [s]; exact div_nonneg (by linarith) (by positivity)
  have hs1 : s ≤ 1 := by
    simp only [s]
    rw [div_le_one (by positivity)]
    linarith
  have hsqrt_lb : (m : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq hm_pos.le]
    exact Real.sqrt_le_sqrt hn1R
  have hsqrt_ub : Real.sqrt n ≤ (m : ℝ) + 1 := by
    have hlt : (n : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact Real.sqrt_le_sqrt hlt
  have hdiff_sq : (Real.sqrt n - (m : ℝ)) * (Real.sqrt n + (m : ℝ)) = (n : ℝ) - (m : ℝ) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.sq_sqrt hn0]
  have hsum_pos : 0 < Real.sqrt n + (m : ℝ) := by linarith
  have hδ_eq : δsq = ((n : ℝ) - (m : ℝ) ^ 2) * (Real.sqrt n - (m : ℝ)) /
      (2 * m * (Real.sqrt n + (m : ℝ))) := by
    have hrm : Real.sqrt n - (m : ℝ) = ((n : ℝ) - (m : ℝ) ^ 2) / (Real.sqrt n + (m : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']; exact hdiff_sq
    simp only [δsq, s]
    rw [hrm]
    field_simp [hm_pos.ne', hsum_pos.ne']
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    nlinarith
  have hδ0 : 0 ≤ δsq := by
    rw [hδ_eq]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hδ1 : δsq ≤ 1 / (2 * m) := by
    rw [hδ_eq]
    have hnum : ((n : ℝ) - (m : ℝ) ^ 2) * (Real.sqrt n - (m : ℝ)) ≤ (2 * m) * 1 := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have hden : 2 * m * (2 * m) ≤ 2 * m * (Real.sqrt n + (m : ℝ)) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc ((n : ℝ) - (m : ℝ) ^ 2) * (Real.sqrt n - (m : ℝ)) / (2 * m * (Real.sqrt n + (m : ℝ)))
        ≤ (2 * m * 1) / (2 * m * (2 * m)) := by
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / (2 * m) := by field_simp [hm_pos.ne']
  refine ⟨hs0, hs1, hδ0, hδ1, ?_⟩
  have hexp_ratio : Real.exp (v * (n : ℝ) / m) / Real.exp (v * m) = Real.exp (2 * v * s) := by
    rw [← Real.exp_sub]
    congr 1
    simp only [s]
    field_simp [hm_pos.ne']
  have hd_ratio : d ^ m / Real.rpow d (Real.sqrt n) = Real.rpow d (-s) * Real.rpow d δsq := by
    change d ^ m / d ^ (Real.sqrt n) = d ^ (-s) * d ^ δsq
    rw [← Real.rpow_natCast d m, ← Real.rpow_sub hd_pos, ← Real.rpow_add hd_pos]
    congr 1
    simp only [δsq]; ring
  have hd_neg_s : Real.rpow d (-s) = Real.exp (-(2 * v * s)) * Real.rpow b s := by
    change (Real.exp (2 * v) / b) ^ (-s) = Real.exp (-(2 * v * s)) * b ^ s
    rw [Real.div_rpow (Real.exp_pos _).le hb_pos.le, ← Real.exp_mul, Real.rpow_neg hb_pos.le,
      div_inv_eq_mul]
    congr 2; ring
  rw [hexp_ratio, hd_ratio, hd_neg_s, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]

lemma main_liminf_theorem {v : ℝ} (hv0 : (1 / 2 : ℝ) ≤ v) (hv1 : v ≤ 1)
    (hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, psi t) :
    let b := 1 - Real.exp (-v)
    let d := Real.exp (2 * v) / b
    Filter.liminf (fun n : ℕ => (n : ℝ) * (OMA.S_oeis_a097356.count n : ℝ) / Real.rpow d (Real.sqrt n)) atTop =
      v * b / (2 * Real.pi * Real.sqrt (2 - 3 * Real.exp (-v))) := by
  intro b d
  have hv_pos : 0 < v := by linarith
  have hb_pos : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv_pos))
  have hb_lt1 : b < 1 := by simp only [b]; linarith [Real.exp_pos (-v)]
  have hd_pos : 0 < d := div_pos (Real.exp_pos _) hb_pos
  have hd_gt1 : 1 < d := by
    simp only [d]
    rw [one_lt_div hb_pos]
    have he1 : 1 < Real.exp (2 * v) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  have h23_pos : 0 < 2 - 3 * Real.exp (-v) := two_sub_three_exp_neg_pos hv0
  let c_upper : ℝ := v / (2 * Real.pi * Real.sqrt (2 - 3 * Real.exp (-v)))
  let c_lower : ℝ := v * b / (2 * Real.pi * Real.sqrt (2 - 3 * Real.exp (-v)))
  have hcl_eq : c_lower = c_upper * b := by simp only [c_lower, c_upper]; ring
  have hcu_pos : 0 < c_upper := by positivity
  let F : ℕ → ℝ := fun n => (n : ℝ) * (OMA.S_oeis_a097356.count n : ℝ) / Real.rpow d (Real.sqrt n)
  let c2 : ℝ := (2 - 3 * Real.exp (-v)) / (v * b)
  have hc2_pos : 0 < c2 := div_pos h23_pos (mul_pos hv_pos hb_pos)
  let A : ℕ → ℝ := fun m =>
    (genReal m (Real.exp (-v / m)) * Real.exp (v * m) * Real.sqrt m / d ^ m) *
      Real.sqrt ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m))
  have hA_lim : Tendsto A atTop (𝓝 c_upper) := by
    have h1 := tendsto_genReal_saddle hv_pos hvsad
    have hS := tendsto_Svar_div_cube hv_pos hvsad
    have h2 : Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m))) atTop
        (𝓝 (Real.sqrt ((2 * Real.pi * c2)⁻¹))) := by
      have hinv : Tendsto (fun m : ℕ => (2 * Real.pi * (Svar v m / (m : ℝ) ^ 3))⁻¹) atTop
          (𝓝 ((2 * Real.pi * c2)⁻¹)) :=
        (hS.const_mul (2 * Real.pi)).inv₀ (by positivity)
      have hsqrt := (Real.continuous_sqrt.tendsto _).comp hinv
      refine hsqrt.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hS.eventually (Ioi_mem_nhds (half_lt_self hc2_pos))] with m hm hmS
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hSm : 0 < Svar v m :=
        (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)).mp (lt_trans (half_pos hc2_pos) hmS)
      dsimp only [Function.comp_apply]
      congr 1
      field_simp [hm_pos.ne', Real.pi_pos.ne', hSm.ne']
    have hprod := h1.mul h2
    have hval : Real.sqrt (v / (2 * Real.pi * b)) * Real.sqrt ((2 * Real.pi * c2)⁻¹) = c_upper := by
      rw [← Real.sqrt_mul (by positivity)]
      have hinside : v / (2 * Real.pi * b) * (2 * Real.pi * c2)⁻¹ =
          (v / (2 * Real.pi)) ^ 2 / (2 - 3 * Real.exp (-v)) := by
        simp only [c2]
        field_simp [hv_pos.ne', hb_pos.ne', Real.pi_pos.ne', h23_pos.ne']
      rw [hinside, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ v / (2 * Real.pi))]
      simp only [c_upper]; ring
    rwa [hval] at hprod
  -- Exact 5-factor decomposition for any n with m = sqrt n > 0
  have hF_decomp : ∀ {m n : ℕ}, 0 < m → m ^ 2 ≤ n → n < (m + 1) ^ 2 → 0 < Svar v m →
      F n = ((n : ℝ) / (m : ℝ) ^ 2) *
        (Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m)))) *
        A m *
        (Real.rpow b (((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) *
          Real.rpow d ((((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) - (Real.sqrt n - (m : ℝ)))) := by
    intro m n hm hn1 hn2 hSm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsq_eq : Nat.sqrt n = m :=
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by simpa [sq] using hn2)))
        (Nat.le_sqrt.mpr (by simpa [sq] using hn1))
    have hF_eq : F n = (n : ℝ) * (P m n : ℝ) / Real.rpow d (Real.sqrt n) := by
      simp only [F, count_eq_P, hsq_eq]
    rw [hF_eq]
    have hfac5 := (factor5_identity hv_pos hm hn1 hn2).2.2.2.2
    rw [← hfac5]
    simp only [A]
    have hrm_pos : 0 < Real.exp (-v / m) := Real.exp_pos _
    have hrm_lt1 : Real.exp (-v / m) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hm_pos)
    have hgen_ne : genReal m (Real.exp (-v / m)) ≠ 0 := (genReal_pos m hrm_pos.le hrm_lt1).ne'
    have hgen_ne' : genReal m (Real.exp (-(v / m))) ≠ 0 := by rwa [← neg_div]
    have hsqrt_cancel : Real.sqrt (2 * Real.pi * Svar v m) * Real.sqrt m *
        Real.sqrt ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m)) = (m : ℝ) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      have hsimp : 2 * Real.pi * Svar v m * m * ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m)) = ((m : ℝ) ^ 2) ^ 2 := by
        field_simp [Real.pi_pos.ne', hSm.ne']
      rw [hsimp, Real.sqrt_sq (by positivity)]
    have hexp_cancel : (Real.exp (-v / m)) ^ n * Real.exp (v * (n : ℝ) / m) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, show (n : ℝ) * (-v / m) + v * (n : ℝ) / m = 0 by ring,
        Real.exp_zero]
    have hdm_ne : d ^ m ≠ 0 := pow_ne_zero m hd_pos.ne'
    have hds_ne : Real.rpow d (Real.sqrt n) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
    have hevm_ne : Real.exp (v * m) ≠ 0 := (Real.exp_pos _).ne'
    have hstep1 : ((n : ℝ) / (m : ℝ) ^ 2) *
          (Real.sqrt (2 * Real.pi * Svar v m) * ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m)))) *
          ((genReal m (Real.exp (-v / m)) * Real.exp (v * m) * Real.sqrt m / d ^ m) *
            Real.sqrt ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m))) *
          (Real.exp (v * (n : ℝ) / m) / Real.exp (v * m) * (d ^ m / Real.rpow d (Real.sqrt n))) =
        (n : ℝ) * (P m n : ℝ) / Real.rpow d (Real.sqrt n) *
          ((Real.sqrt (2 * Real.pi * Svar v m) * Real.sqrt m *
            Real.sqrt ((m : ℝ) ^ 3 / (2 * Real.pi * Svar v m))) / (m : ℝ) ^ 2) *
          ((Real.exp (-v / m)) ^ n * Real.exp (v * (n : ℝ) / m)) := by
      field_simp [hm_pos.ne', hgen_ne, hgen_ne', hdm_ne, hds_ne, hevm_ne]
    rw [hstep1, hsqrt_cancel, hexp_cancel, div_self (pow_ne_zero 2 hm_pos.ne'), mul_one, mul_one]
  -- Subsequence n_m = m^2 + 2 * m converges to c_lower
  have hsubseq : Tendsto (fun m : ℕ => F (m ^ 2 + 2 * m)) atTop (𝓝 c_lower) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Use uniform_local_clt + hA_lim + d^(1/(2m)) → 1 + (m^2 + 2m)/m^2 → 1
    have hS := tendsto_Svar_div_cube hv_pos hvsad
    have hclt := uniform_local_clt hv0 hv1 hvsad
    -- Show each factor converges along m:
    have hfac1 : Tendsto (fun m : ℕ => (((m ^ 2 + 2 * m : ℕ) : ℝ) / (m : ℝ) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 2 / (m : ℝ)) atTop (𝓝 1) := by
        have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h0
        exact h0
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      push_cast; field_simp [hm_pos.ne']
    have hfac2 : Tendsto (fun m : ℕ =>
        Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m (m ^ 2 + 2 * m) : ℝ) * (Real.exp (-v / m)) ^ (m ^ 2 + 2 * m) / genReal m (Real.exp (-v / m))))
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hclt δ hδ)
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq]
      exact hN m hm (m ^ 2 + 2 * m) (by omega) (by nlinarith)
    have hfac5 : Tendsto (fun m : ℕ =>
        Real.rpow d (1 - (Real.sqrt ((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ)))) atTop (𝓝 1) := by
      have hhi : Tendsto (fun m : ℕ => Real.rpow d (1 / (2 * (m : ℝ)))) atTop (𝓝 1) := by
        have harg : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ))) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.const_mul_atTop (two_pos : (0 : ℝ) < 2))
        have h := ((Real.continuousAt_const_rpow hd_pos.ne').tendsto).comp harg
        rw [Real.rpow_zero] at h
        exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with m hm
        have hf := factor5_identity hv_pos hm (n := m ^ 2 + 2 * m) (by omega) (by nlinarith)
        have hs1 : (((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ) ^ 2) / (2 * (m : ℝ)) = 1 := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          push_cast; field_simp [hm_pos.ne']; ring
        have h1 := hf.2.2.1
        rw [hs1] at h1
        calc (1 : ℝ) = d ^ (0 : ℝ) := (Real.rpow_zero d).symm
          _ ≤ d ^ (1 - (Real.sqrt ((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le hd_gt1.le h1
      · filter_upwards [eventually_gt_atTop 0] with m hm
        have hf := factor5_identity hv_pos hm (n := m ^ 2 + 2 * m) (by omega) (by nlinarith)
        have hs1 : (((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ) ^ 2) / (2 * (m : ℝ)) = 1 := by
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
          push_cast; field_simp [hm_pos.ne']; ring
        have h1 := hf.2.2.2.1
        rw [hs1] at h1
        exact Real.rpow_le_rpow_of_exponent_le hd_gt1.le h1
    have hall : Tendsto (fun m : ℕ =>
        (((m ^ 2 + 2 * m : ℕ) : ℝ) / (m : ℝ) ^ 2) *
        (Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m (m ^ 2 + 2 * m) : ℝ) * (Real.exp (-v / m)) ^ (m ^ 2 + 2 * m) / genReal m (Real.exp (-v / m)))) *
        A m *
        (b * Real.rpow d (1 - (Real.sqrt ((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ))))) atTop (𝓝 c_lower) := by
      have h := ((hfac1.mul hfac2).mul hA_lim).mul (hfac5.const_mul b)
      simpa [hcl_eq] using h
    have hF_ev : ∀ᶠ m : ℕ in atTop,
        F (m ^ 2 + 2 * m) =
        (((m ^ 2 + 2 * m : ℕ) : ℝ) / (m : ℝ) ^ 2) *
        (Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m (m ^ 2 + 2 * m) : ℝ) * (Real.exp (-v / m)) ^ (m ^ 2 + 2 * m) / genReal m (Real.exp (-v / m)))) *
        A m *
        (b * Real.rpow d (1 - (Real.sqrt ((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ)))) := by
      filter_upwards [eventually_gt_atTop 0, hS.eventually (Ioi_mem_nhds (half_lt_self hc2_pos))] with m hm hmS
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hSm : 0 < Svar v m :=
        (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)).mp (lt_trans (half_pos hc2_pos) hmS)
      have hdec := hF_decomp hm (n := m ^ 2 + 2 * m) (by omega) (by nlinarith) hSm
      have hs1 : (((m ^ 2 + 2 * m : ℕ) : ℝ) - (m : ℝ) ^ 2) / (2 * (m : ℝ)) = 1 := by
        push_cast; field_simp [hm_pos.ne']; ring
      have hb1 : Real.rpow b 1 = b := Real.rpow_one b
      rw [hs1, hb1] at hdec
      exact hdec
    have hF_lim : Tendsto (fun m : ℕ => F (m ^ 2 + 2 * m)) atTop (𝓝 c_lower) :=
      hall.congr' (hF_ev.mono fun _ h => h.symm)
    exact (Metric.tendsto_atTop.mp hF_lim) ε hε
  -- Boundedness below + all eventual lower bounds ≤ c_lower
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) atTop F :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hd_pos.le _))⟩
  have h_all_le : ∀ a : ℝ, (∀ᶠ n : ℕ in atTop, a ≤ F n) → a ≤ c_lower := by
    intro a ha
    have hnm_top : Tendsto (fun m : ℕ => m ^ 2 + 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by nlinarith : ∀ m : ℕ, m ≤ m ^ 2 + 2 * m) tendsto_id
    exact ge_of_tendsto hsubseq (hnm_top.eventually ha)
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop F := ⟨c_lower, h_all_le⟩
  -- Lower bound: ∀ ε > 0, ∀ᶠ n, c_lower - ε ≤ F n
  have hliminf_ge : c_lower ≤ Filter.liminf F atTop := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h_ev : ∀ᶠ n : ℕ in atTop, c_lower - ε ≤ F n := by
      -- Pick δ > 0 so that (1 - δ) * (c_upper - δ) * b ≥ c_lower - ε
      obtain ⟨δ, hδ_pos, hδ_lt1, hδ_cu, hδ_ineq⟩ :
          ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < c_upper ∧ c_lower - ε ≤ (1 - δ) * (c_upper - δ) * b := by
        have hcont : ContinuousAt (fun x : ℝ => (1 - x) * (c_upper - x) * b) 0 := by fun_prop
        have hlt : c_lower - ε < (1 - 0) * (c_upper - 0) * b := by rw [hcl_eq]; linarith
        obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
        let δ := min (min (r / 2) (1 / 2)) (c_upper / 2)
        have hδ0 : 0 < δ := by positivity
        refine ⟨δ, hδ0, lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num),
          lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
        have hdist : dist δ 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
          exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
        have hval := hr hdist
        rw [Real.dist_eq] at hval
        simp only [sub_zero, one_mul] at hval
        rw [abs_lt] at hval
        rw [hcl_eq]
        linarith
      have hS := tendsto_Svar_div_cube hv_pos hvsad
      have hclt := uniform_local_clt hv0 hv1 hvsad δ hδ_pos
      have hA_ev := hA_lim.eventually (Ioi_mem_nhds (by linarith : c_upper - δ < c_upper))
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
        ((hS.eventually (Ioi_mem_nhds (half_lt_self hc2_pos))).and (hclt.and hA_ev)))
      refine eventually_atTop.mpr ⟨M ^ 2, fun n hn => ?_⟩
      let m := Nat.sqrt n
      have hmM : M ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hn)
      obtain ⟨hm0, hmS, hclt_m, hAm⟩ := hM m hmM
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
      have hn1 : m ^ 2 ≤ n := by simpa [m, sq] using Nat.sqrt_le n
      have hn2 : n < (m + 1) ^ 2 := by simpa [m, sq] using Nat.lt_succ_sqrt n
      have hSm : 0 < Svar v m :=
        (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)).mp (lt_trans (half_pos hc2_pos) hmS)
      rw [hF_decomp hm0 hn1 hn2 hSm]
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (m : ℝ) ^ 2 := by
        rw [one_le_div (by positivity)]
        exact_mod_cast hn1
      have h2 : 1 - δ ≤ Real.sqrt (2 * Real.pi * Svar v m) *
          ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m))) := by
        have := (abs_lt.mp (hclt_m n hn1 hn2)).1
        linarith
      have h3 : c_upper - δ ≤ A m := hAm.le
      have hf5 := factor5_identity hv_pos hm0 hn1 hn2
      have h4 : b ≤ Real.rpow b (((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) := by
        conv_lhs => rw [← Real.rpow_one b]
        exact Real.rpow_le_rpow_of_exponent_ge hb_pos hb_lt1.le hf5.2.1
      have h5 : (1 : ℝ) ≤ Real.rpow d ((((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) - (Real.sqrt n - (m : ℝ))) := by
        rw [← Real.rpow_zero d]
        exact Real.rpow_le_rpow_of_exponent_le hd_gt1.le hf5.2.2.1
      have h45 : b ≤ Real.rpow b (((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) *
          Real.rpow d ((((n : ℝ) - (m : ℝ) ^ 2) / (2 * m)) - (Real.sqrt n - (m : ℝ))) := by
        calc b = b * 1 := (mul_one b).symm
          _ ≤ _ := mul_le_mul h4 h5 zero_le_one (Real.rpow_nonneg hb_pos.le _)
      have h12 : 1 - δ ≤ ((n : ℝ) / (m : ℝ) ^ 2) *
          (Real.sqrt (2 * Real.pi * Svar v m) *
            ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m)))) := by
        calc 1 - δ = 1 * (1 - δ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul h1 h2 (by linarith) (by positivity)
      have h123 : (1 - δ) * (c_upper - δ) ≤
          ((n : ℝ) / (m : ℝ) ^ 2) *
            (Real.sqrt (2 * Real.pi * Svar v m) *
              ((P m n : ℝ) * (Real.exp (-v / m)) ^ n / genReal m (Real.exp (-v / m)))) *
            A m :=
        mul_le_mul h12 h3 (by linarith) (by linarith)
      calc c_lower - ε ≤ (1 - δ) * (c_upper - δ) * b := hδ_ineq
        _ ≤ _ := mul_le_mul h123 h45 hb_pos.le (by nlinarith)
    have hle := Filter.le_liminf_of_le hcobdd h_ev
    linarith
  have hliminf_le : Filter.liminf F atTop ≤ c_lower :=
    Filter.liminf_le_of_le hbdd h_all_le
  exact le_antisymm hliminf_le hliminf_ge

end A097356Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a097356.main := by
  obtain ⟨v, hv0, hv1, hveq⟩ := A097356Proof.exists_saddle_v
  refine ⟨v, by linarith, hveq, ?_⟩
  have hvsad : v ^ 2 = ∫ t in (0 : ℝ)..v, A097356Proof.psi t := by
    rwa [A097356Proof.integral_raw_eq_integral_psi] at hveq
  exact A097356Proof.main_liminf_theorem hv0 hv1 hvsad
