import OMAStatements.S_mo_368318
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.S_mo_368318

private lemma weighted_mul_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (a b : Lp ℝ 2 μ) :
    Integrable (fun x => a x * w x * b x) μ := by
  have hab : Integrable (fun x => a x * b x) μ := by
    have h1 := (Lp.memLp a).integrable_mul (Lp.memLp b)
    exact h1
  have hmeas : AEStronglyMeasurable (fun x => a x * w x * b x) μ :=
    ((Lp.aestronglyMeasurable a).mul hw).mul (Lp.aestronglyMeasurable b)
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine Integrable.mono' (hab.norm.const_mul (max C 0)) hmeas ?_
  filter_upwards [hC] with x hx
  have hCx : |w x| ≤ max C 0 := le_trans (by simpa using hx) (le_max_left C 0)
  calc ‖a x * w x * b x‖ = |w x| * (|a x| * |b x|) := by
        simp only [Real.norm_eq_abs, abs_mul]; ring
    _ ≤ max C 0 * (|a x| * |b x|) := by gcongr
    _ = max C 0 * ‖a x * b x‖ := by simp only [Real.norm_eq_abs, abs_mul]

private lemma weighted_mul_bound {X : Type} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) (a b : Lp ℝ 2 μ) :
    |∫ x, a x * w x * b x ∂μ| ≤ C * ‖a‖ * ‖b‖ := by
  have hab_norm : Integrable (fun x => |a x| * |b x|) μ := by
    simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul] using ((Lp.memLp a).integrable_mul (Lp.memLp b)).norm
  have h1 : |∫ x, a x * w x * b x ∂μ| ≤ ∫ x, ‖a x * w x * b x‖ ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => a x * w x * b x)
  have h2 : ∫ x, ‖a x * w x * b x‖ ∂μ ≤ ∫ x, C * (|a x| * |b x|) ∂μ := by
    refine integral_mono_ae (weighted_mul_integrable μ w hw hC a b).norm
      (hab_norm.const_mul C) ?_
    filter_upwards [hC] with x hx
    simp only [Real.norm_eq_abs, abs_mul] at hx ⊢
    calc |a x| * |w x| * |b x| = |w x| * (|a x| * |b x|) := by ring
      _ ≤ C * (|a x| * |b x|) := by gcongr
  have hcs : ∫ x, |a x| * |b x| ∂μ ≤ ‖a‖ * ‖b‖ := by
    let aa : Lp ℝ 2 μ := (Lp.memLp a).norm.toLp (fun x => ‖a x‖)
    let bb : Lp ℝ 2 μ := (Lp.memLp b).norm.toLp (fun x => ‖b x‖)
    have haa_norm : ‖aa‖ = ‖a‖ := by
      simp only [aa, Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    have hbb_norm : ‖bb‖ = ‖b‖ := by
      simp only [bb, Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    have hinner : inner ℝ aa bb = ∫ x, |a x| * |b x| ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp a).norm.coeFn_toLp, (Lp.memLp b).norm.coeFn_toLp] with x hax hbx
      rw [hax, hbx, Real.norm_eq_abs, Real.norm_eq_abs]
      change |b x| * |a x| = |a x| * |b x|
      ring
    rw [← hinner, ← haa_norm, ← hbb_norm]
    exact real_inner_le_norm aa bb
  calc |∫ x, a x * w x * b x ∂μ|
      ≤ ∫ x, C * (|a x| * |b x|) ∂μ := h1.trans h2
    _ = C * ∫ x, |a x| * |b x| ∂μ := integral_const_mul C _
    _ ≤ C * (‖a‖ * ‖b‖) := by gcongr
    _ = C * ‖a‖ * ‖b‖ := by ring

private lemma part1 : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
    AEStronglyMeasurable w μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
    ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ)) := by
  intro X _ μ w hw ⟨C, hC⟩ u v u₀ v₀ hu hv
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ᵐ x ∂μ, ‖w x‖ ≤ C' := hC.mono fun x hx => hx.trans (le_max_left C 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hnorm_u : Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖u₀‖) := hu.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_u 1 zero_lt_one
  have hub : ∀ n ≥ N₀, ‖u n‖ ≤ ‖u₀‖ + 1 := fun n hn => by
    have := hN₀ n hn
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2]
  have hM_pos : 0 < C' * (‖u₀‖ + 1) + C' * ‖v₀‖ + 1 := by positivity
  set δ : ℝ := ε / (2 * (C' * (‖u₀‖ + 1) + C' * ‖v₀‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hv δ hδ
  refine ⟨max N₀ (max N₁ N₂), fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hdiff : (∫ x, v n x * w x * u n x ∂μ) - (∫ x, v₀ x * w x * u₀ x ∂μ) =
      (∫ x, (v n - v₀) x * w x * u n x ∂μ) + (∫ x, v₀ x * w x * (u n - u₀) x ∂μ) := by
    rw [← integral_sub (weighted_mul_integrable μ w hw hC' (v n) (u n))
        (weighted_mul_integrable μ w hw hC' v₀ u₀),
      ← integral_add (weighted_mul_integrable μ w hw hC' (v n - v₀) (u n))
        (weighted_mul_integrable μ w hw hC' v₀ (u n - u₀))]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (v n) v₀, Lp.coeFn_sub (u n) u₀] with x hxv hxu
    simp only [Pi.sub_apply] at hxv hxu
    rw [hxv, hxu]
    ring
  rw [Real.dist_eq, hdiff]
  have hb1 := weighted_mul_bound μ w hw hC'0 hC' (v n - v₀) (u n)
  have hb2 := weighted_mul_bound μ w hw hC'0 hC' v₀ (u n - u₀)
  have hv_lt : ‖v n - v₀‖ < δ := by simpa [dist_eq_norm] using hN₂ n hn2
  have hu_lt : ‖u n - u₀‖ < δ := by simpa [dist_eq_norm] using hN₁ n hn1
  have hle1 : C' * ‖v n - v₀‖ * ‖u n‖ ≤ C' * (‖u₀‖ + 1) * δ := by
    have h1 := hub n hn0
    calc C' * ‖v n - v₀‖ * ‖u n‖ ≤ C' * δ * (‖u₀‖ + 1) := by gcongr
      _ = C' * (‖u₀‖ + 1) * δ := by ring
  have hle2 : C' * ‖v₀‖ * ‖u n - u₀‖ ≤ C' * ‖v₀‖ * δ := by gcongr
  have hsum : (C' * (‖u₀‖ + 1) + C' * ‖v₀‖) * δ < ε := by
    have hmul : (C' * (‖u₀‖ + 1) + C' * ‖v₀‖ + 1) * δ = ε / 2 := by
      simp only [δ]; field_simp
    nlinarith
  linarith [abs_add_le (∫ x, (v n - v₀) x * w x * u n x ∂μ)
    (∫ x, v₀ x * w x * (u n - u₀) x ∂μ)]

private lemma part2 : ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c := by
  let u : ℕ → ℝ → ℝ := fun n x => Real.exp (-(n : ℝ) / 2) * Real.exp (-((x - (n : ℝ)) ^ 2))
  have hcont : ∀ n, ContDiff ℝ ⊤ (u n) := fun n => by
    unfold u
    fun_prop
  have hderiv : ∀ n x, deriv (u n) x =
      Real.exp (-(n : ℝ) / 2) * (-2 * (x - (n : ℝ)) * Real.exp (-((x - (n : ℝ)) ^ 2))) := by
    intro n x
    have h1 : HasDerivAt (fun y : ℝ => -((y - (n : ℝ)) ^ 2)) (-2 * (x - (n : ℝ))) x := by
      have hmul : HasDerivAt (fun y : ℝ => (y - (n : ℝ)) * (y - (n : ℝ)))
          (1 * (x - (n : ℝ)) + (x - (n : ℝ)) * 1) x :=
        ((hasDerivAt_id x).sub_const (n : ℝ)).mul ((hasDerivAt_id x).sub_const (n : ℝ))
      have hneg : HasDerivAt (fun y : ℝ => (-1 : ℝ) * ((y - (n : ℝ)) * (y - (n : ℝ))))
          ((-1 : ℝ) * (1 * (x - (n : ℝ)) + (x - (n : ℝ)) * 1)) x :=
        hmul.const_mul (-1 : ℝ)
      have hfn : (fun y : ℝ => (-1 : ℝ) * ((y - (n : ℝ)) * (y - (n : ℝ)))) =
          (fun y : ℝ => -((y - (n : ℝ)) ^ 2)) := by ext y; ring
      have hval : (-1 : ℝ) * (1 * (x - (n : ℝ)) + (x - (n : ℝ)) * 1) = -2 * (x - (n : ℝ)) := by ring
      rw [hfn, hval] at hneg
      exact hneg
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-((y - (n : ℝ)) ^ 2)))
        (Real.exp (-((x - (n : ℝ)) ^ 2)) * (-2 * (x - (n : ℝ)))) x :=
      h1.exp
    have h3 : HasDerivAt (u n)
        (Real.exp (-(n : ℝ) / 2) * (Real.exp (-((x - (n : ℝ)) ^ 2)) * (-2 * (x - (n : ℝ))))) x :=
      h2.const_mul _
    rw [h3.deriv]
    ring
  have hint_g0 : Integrable (fun y : ℝ => Real.exp (-2 * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hint_g2 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-2 * y ^ 2)) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2) (by norm_num : (-1 : ℝ) < 2)
    simpa [Real.rpow_two] using h
  have hint_ge : Integrable (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) := by
    have hshift : Integrable (fun y : ℝ => Real.exp (-2 * (y - 1 / 4) ^ 2)) :=
      hint_g0.comp_sub_right (1 / 4)
    have heq : (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) =
        fun y : ℝ => Real.exp (1 / 8) * Real.exp (-2 * (y - 1 / 4) ^ 2) := by
      ext y; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact hshift.const_mul _
  have hu2_eq : ∀ n x, (u n x) ^ 2 = Real.exp (-(n : ℝ)) * Real.exp (-2 * (x - (n : ℝ)) ^ 2) := by
    intro n x
    simp only [u, mul_pow, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
      show (2 : ℕ) * -((x - (n : ℝ)) ^ 2) = -2 * (x - (n : ℝ)) ^ 2 by push_cast; ring]
  have hdu2_eq : ∀ n x, (deriv (u n) x) ^ 2 =
      4 * Real.exp (-(n : ℝ)) * ((x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) := by
    intro n x
    rw [hderiv n x]
    have hexp1 : Real.exp (-(n : ℝ) / 2) ^ 2 = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp2 : Real.exp (-((x - (n : ℝ)) ^ 2)) ^ 2 = Real.exp (-2 * (x - (n : ℝ)) ^ 2) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (Real.exp (-(n : ℝ) / 2) * (-2 * (x - (n : ℝ)) * Real.exp (-((x - (n : ℝ)) ^ 2)))) ^ 2
        = Real.exp (-(n : ℝ) / 2) ^ 2 * (4 * (x - (n : ℝ)) ^ 2 * Real.exp (-((x - (n : ℝ)) ^ 2)) ^ 2) := by ring
      _ = Real.exp (-(n : ℝ)) * (4 * (x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) := by
          rw [hexp1, hexp2]
      _ = 4 * Real.exp (-(n : ℝ)) * ((x - (n : ℝ)) ^ 2 * Real.exp (-2 * (x - (n : ℝ)) ^ 2)) := by ring
  have hexpu2_eq : ∀ n x, Real.exp x * (u n x) ^ 2 =
      Real.exp ((x - (n : ℝ)) - 2 * (x - (n : ℝ)) ^ 2) := by
    intro n x
    rw [hu2_eq n x, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  refine ⟨u, hcont, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hu2_eq]
      exact (hint_g0.comp_sub_right (n : ℝ)).const_mul _
    · simp_rw [hdu2_eq]
      exact (hint_g2.comp_sub_right (n : ℝ)).const_mul _
    · simp_rw [hexpu2_eq]
      exact hint_ge.comp_sub_right (n : ℝ)
  · have hfn : (fun n : ℕ => ∫ x, (u n x) ^ 2) =
        fun n : ℕ => Real.exp (-(n : ℝ)) * ∫ y : ℝ, Real.exp (-2 * y ^ 2) := by
      ext n
      simp_rw [hu2_eq]
      rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-2 * y ^ 2)) (n : ℝ)]
    rw [hfn]
    have h0 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    simpa only [zero_mul] using h0.mul_const (∫ y : ℝ, Real.exp (-2 * y ^ 2))
  · have hfn : (fun n : ℕ => ∫ x, (deriv (u n) x) ^ 2) =
        fun n : ℕ => (4 * Real.exp (-(n : ℝ))) * ∫ y : ℝ, y ^ 2 * Real.exp (-2 * y ^ 2) := by
      ext n
      simp_rw [hdu2_eq]
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun y : ℝ => y ^ 2 * Real.exp (-2 * y ^ 2)) (n : ℝ)]
    rw [hfn]
    have h0 : Tendsto (fun n : ℕ => 4 * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 4
      simpa only [Function.comp_def, mul_zero] using h
    simpa only [zero_mul] using h0.mul_const (∫ y : ℝ, y ^ 2 * Real.exp (-2 * y ^ 2))
  · refine ⟨∫ y : ℝ, Real.exp (y - 2 * y ^ 2), ?_, ?_⟩
    · exact integral_pos_of_integrable_nonneg_nonzero
        (by fun_prop) hint_ge (fun y => (Real.exp_pos _).le)
        (Real.exp_pos (0 - 2 * 0 ^ 2)).ne'
    · intro n
      simp_rw [hexpu2_eq]
      rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (y - 2 * y ^ 2)) (n : ℝ),
        setIntegral_const, Measure.real_def, Real.volume_Icc]
      norm_num

lemma solution_aux : (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
    AEStronglyMeasurable w μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
    ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ))) ∧
    (∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c) :=
  ⟨part1, part2⟩

end OMA.S_mo_368318

theorem OMA.solution : type_of% @OMA.S_mo_368318.main := OMA.S_mo_368318.solution_aux
