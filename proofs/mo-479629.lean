import OMAStatements.S_mo_479629
import Mathlib

open Filter MeasureTheory

open scoped Topology ENNReal NNReal

namespace OMA.Mo479629Proof

private lemma main_proved : type_of% @OMA.S_mo_479629.main := by
  intro Ω _ μ F hF
  have hdiff : DifferentiableOn ℂ F (Metric.ball 0 1) := hF.differentiableOn
  obtain ⟨p, r₀, hr₀⟩ := hF 0 (Metric.mem_ball_self zero_lt_one)
  let r : ℕ → ℝ≥0 := fun k => ⟨1 - 1 / ((k : ℝ) + 2), by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    linarith⟩
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k => by
    change (0 : ℝ) < 1 - 1 / ((k : ℝ) + 2)
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
    linarith
  have hr_lt : ∀ k : ℕ, (r k : ℝ) < 1 := fun k => by
    change 1 - 1 / ((k : ℝ) + 2) < 1
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_mono : ∀ k : ℕ, r k < r (k + 1) := fun k => by
    change 1 - 1 / ((k : ℝ) + 2) < 1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)
    have hlt : 1 / (((k + 1 : ℕ) : ℝ) + 2) < 1 / ((k : ℝ) + 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    linarith
  have hp_ball : ∀ k : ℕ, HasFPowerSeriesOnBall F p 0 (r k) := fun k => by
    have hsub : Metric.closedBall (0 : ℂ) (r k) ⊆ Metric.ball (0 : ℂ) 1 := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hz (hr_lt k)
    exact hr₀.exchange_radius ((hdiff.mono hsub).hasFPowerSeriesOnBall (hr_pos k))
  have hsumm : ∀ k : ℕ, Summable (fun n : ℕ => ‖p.coeff n‖ * (r k : ℝ) ^ n) := fun k => by
    have hrad : (r k : ℝ≥0∞) < p.radius :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (hr_mono k)) (hp_ball (k + 1)).r_le
    simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef] using p.summable_norm_mul_pow hrad
  refine ⟨fun z ω => ∑' n : ℕ, (p.coeff n : Ω → ℂ) ω * z ^ n, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
    have hzk : ‖z‖ < (r k : ℝ) := by
      change ‖z‖ < 1 - 1 / ((k : ℝ) + 2)
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hzb : z ∈ Metric.eball (0 : ℂ) (r k) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr (hr_pos k))).mpr hzk
    have hF_sum : F z = ∑' n : ℕ, z ^ n • p.coeff n := by
      have hs := ((hp_ball k).hasSum hzb).tsum_eq.symm
      simpa only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff] using hs
    have hsum_norm : Summable (fun n : ℕ => ‖z ^ n • p.coeff n‖) := by
      refine (hsumm k).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      rw [norm_smul, norm_pow, mul_comm]
      gcongr
    have hne : ∑' n : ℕ, ‖z ^ n • p.coeff n‖ₑ ≠ ∞ := by
      simpa only [← ofReal_norm] using hsum_norm.tsum_ofReal_ne_top
    have h_tsum := Lp.coeFn_tsum hne
    have h_smul : ∀ᵐ ω ∂μ, ∀ n : ℕ, ⇑(z ^ n • p.coeff n) ω = z ^ n • (p.coeff n) ω :=
      ae_all_iff.mpr fun n => Lp.coeFn_smul (z ^ n) (p.coeff n)
    filter_upwards [h_tsum, h_smul] with ω hω1 hω2
    rw [hF_sum, hω1]
    simp only [hω2, smul_eq_mul, mul_comm]
  · have h_ae_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ => ‖(p.coeff n) ω‖ * (r k : ℝ) ^ n) := by
      intro k
      let u : ℕ → Lp ℂ 1 μ := fun n => (((r k : ℝ) : ℂ) ^ n) • p.coeff n
      have hsum_u : Summable (fun n : ℕ => ‖u n‖) := by
        refine (hsumm k).congr fun n => ?_
        dsimp only [u]
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
          mul_comm]
      have hne_u : ∑' n : ℕ, ‖u n‖ₑ ≠ ∞ := by
        simpa only [← ofReal_norm] using hsum_u.tsum_ofReal_ne_top
      have h_norm := summable_norm_of_tsum_eLpNorm_ne_top (p := 1) le_rfl
        (fun n => Lp.aestronglyMeasurable (u n)) (by simpa only [Lp.enorm_def] using hne_u)
      have h_smul : ∀ᵐ ω ∂μ, ∀ n : ℕ, ⇑(u n) ω = (((r k : ℝ) : ℂ) ^ n) • (p.coeff n) ω :=
        ae_all_iff.mpr fun n => Lp.coeFn_smul (((r k : ℝ) : ℂ) ^ n) (p.coeff n)
      filter_upwards [h_norm, h_smul] with ω hω1 hω2
      refine hω1.congr fun n => ?_
      rw [hω2 n, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (NNReal.coe_nonneg _), mul_comm]
    filter_upwards [ae_all_iff.mpr h_ae_k] with ω hω
    let p_ω : FormalMultilinearSeries ℂ ℂ ℂ :=
      fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) ((p.coeff n) ω)
    have hrad : (1 : ℝ≥0∞) ≤ p_ω.radius := by
      refine ENNReal.le_of_forall_nnreal_lt fun q hq => ?_
      have hq1 : (q : ℝ) < 1 := ENNReal.coe_lt_coe.mp hq
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hq1)
      have hqk : q ≤ r k := by
        change (q : ℝ) ≤ 1 - 1 / ((k : ℝ) + 2)
        have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hs : Summable (fun n : ℕ => ‖p_ω n‖ * (r k : ℝ) ^ n) := by
        simpa only [p_ω, ContinuousMultilinearMap.norm_mkPiRing] using hω k
      exact le_trans (ENNReal.coe_le_coe.mpr hqk) (p_ω.le_radius_of_summable_norm hs)
    have hp_ω : HasFPowerSeriesOnBall p_ω.sum p_ω 0 1 :=
      ⟨hrad, zero_lt_one, fun hy => by
        simpa only [zero_add] using p_ω.hasSum (Metric.eball_subset_eball hrad hy)⟩
    have hfun : (fun z => ∑' n : ℕ, (p.coeff n : Ω → ℂ) ω * z ^ n) = p_ω.sum := by
      ext z
      simp only [FormalMultilinearSeries.sum, p_ω, ContinuousMultilinearMap.mkPiRing_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.eball (0 : ℂ) 1 := fun z hz => by
      rw [Metric.mem_ball] at hz
      rw [Metric.mem_eball, edist_dist]
      simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz
    rw [hfun]
    exact hp_ω.analyticOnNhd.mono hsub

end OMA.Mo479629Proof

theorem OMA.solution : type_of% @OMA.S_mo_479629.main := OMA.Mo479629Proof.main_proved
