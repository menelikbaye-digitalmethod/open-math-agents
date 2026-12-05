import OMAReductions.R_ChebyshevBias_knapowski_turan_natural_density_false_R1_H1_R1

import Mathlib

/-!
Adapted from Ali Uyar’s Apache-2.0 proof in open-math-agents PR #49486,
commit 7c4f6e93b5484d7dba6504e0676424d0e9bb2570. This file extracts its
mod-four vertical second moment and specializes its horizontal parameter.
The character estimates were adapted there from @mattdorman, PR #11424.
The local disk factorization and holomorphic logarithm were adapted under
Apache-2.0 from @nil-commits' Arithmetica4, revision
023f6441c22a9ca0db1670e351e8ac44f00555ea, via PR #5370.
-/
noncomputable section
open Filter Finset Real Complex MeasureTheory Topology Metric MeromorphicOn Set Asymptotics
open scoped Nat Classical Topology


namespace OMA.ChebyshevZeroCount

noncomputable def χ4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

noncomputable def L4 : ℂ → ℂ :=
  DirichletCharacter.LFunction χ4

private lemma χ4_apply_nat (n : ℕ) :
    χ4 (n : ZMod 4) = ((ZMod.χ₄ (n : ZMod 4) : ℝ) : ℂ) := by
  simp [χ4, MulChar.ringHomComp_apply]

private lemma χ4_ne_one : χ4 ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hval : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  have hunit : IsUnit (3 : ZMod 4) := by decide
  rw [χ4, MulChar.ringHomComp_apply, hval, MulChar.one_apply hunit] at h3
  norm_num at h3

private lemma L4_differentiable : Differentiable ℂ L4 :=
  DirichletCharacter.differentiable_LFunction χ4_ne_one

noncomputable def altTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)

private lemma altTerm_eq_integral (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    altTerm k s = s * ∫ t in ((4 * k + 1 : ℕ) : ℝ)..((4 * k + 3 : ℕ) : ℝ),
      (t : ℂ) ^ (-(s + 1)) := by
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 := (hasDerivAt_ofReal_cpow_const htpos.ne' (neg_ne_zero.mpr hsne)).neg
    have heq : -(-s * (t : ℂ) ^ (-s - 1)) = s * (t : ℂ) ^ (-(s + 1)) := by
      rw [← neg_mul, neg_neg, show (-s - 1 : ℂ) = -(s + 1) by ring]
    exact h1.congr_deriv heq
  have hint : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    exact ((continuousAt_const).mul
      (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr htpos.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp only [altTerm]
  calc
    ((4 * k + 1 : ℕ) : ℂ) ^ (-s) - ((4 * k + 3 : ℕ) : ℂ) ^ (-s)
        = -((b : ℂ) ^ (-s)) - -((a : ℂ) ^ (-s)) := by
          dsimp [a, b]; push_cast; ring
    _ = s * ∫ t in a..b, (t : ℂ) ^ (-(s + 1)) := hftc.symm

private lemma norm_altTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [altTerm_eq_integral k hs, norm_mul]
  let a : ℝ := (4 * k + 1 : ℕ)
  let b : ℝ := (4 * k + 3 : ℕ)
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; norm_cast; omega
  have hba : |b - a| = 2 := by
    dsimp [a, b]; push_cast; rw [show (4 * (k : ℝ) + 3) - (4 * (k : ℝ) + 1) = 2 by ring]; norm_num
  have hbound : ∀ t ∈ Set.uIoc a b,
      ‖(t : ℂ) ^ (-(s + 1))‖ ≤ a ^ (-(s.re + 1)) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1.le
    rw [Complex.norm_cpow_eq_rpow_re_of_pos htpos, neg_re, add_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos ha ht.1.le (by linarith)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hba] at hint
  calc
    ‖s‖ * ‖∫ t in a..b, (t : ℂ) ^ (-(s + 1))‖
        ≤ ‖s‖ * (a ^ (-(s.re + 1)) * 2) := mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = 2 * ‖s‖ * a ^ (-(s.re + 1)) := by ring

private lemma summable_altTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (δ + 1))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsub : Summable (fun k : ℕ => (((4 * k + 1 : ℕ) : ℝ) ^ (δ + 1))⁻¹) :=
    hsum.comp_injective (i := fun k : ℕ => 4 * k + 1) (fun a b h => by dsimp only at h; omega)
  refine hsub.congr fun k => ?_
  rw [Real.rpow_neg (Nat.cast_nonneg (4 * k + 1))]

private lemma differentiableOn_altSum :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀pos : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀pos
  have hdiff_ball : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, altTerm k s) (Metric.ball s₀ δ) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)))
      ((summable_altTerm_bound hδ).mul_left _)
      (fun k => ?_) Metric.isOpen_ball (fun k w hw => ?_)
    · refine Differentiable.differentiableOn ?_
      have h1 : 0 < (((4 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
      have h2 : 0 < (((4 * k + 3 : ℕ) : ℂ)).re := by simp; positivity
      intro z
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
        ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))
    · have hwre : δ ≤ w.re := by
        have h1 : |w.re - s₀.re| ≤ ‖w - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s₀)
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        linarith
      have hwnorm : ‖w‖ ≤ ‖s₀‖ + δ := by
        have h2 : ‖w - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - s₀) + s₀‖ := by ring_nf
          _ ≤ ‖w - s₀‖ + ‖s₀‖ := norm_add_le _ _
          _ ≤ ‖s₀‖ + δ := by linarith
      have h1 := norm_altTerm_le k (lt_of_lt_of_le hδ hwre)
      have hpow : ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) ≤
          ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
      calc
        ‖altTerm k w‖ ≤ 2 * ‖w‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := h1
        _ ≤ 2 * (‖s₀‖ + δ) * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
          exact mul_le_mul (by linarith) hpow (by positivity) (by positivity)
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))).differentiableWithinAt

private lemma L4_eq_altSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  rw [L4, DirichletCharacter.LFunction_eq_LSeries χ4 hs]
  have hsumL : LSeriesSummable (fun n : ℕ => χ4 (n : ZMod 4)) s :=
    ZMod.LSeriesSummable_of_one_lt_re χ4 hs
  have hsumAlt : Summable (fun k : ℕ => altTerm k s) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
      ((summable_altTerm_bound (by linarith)).mul_left _) (fun k => norm_altTerm_le k (by linarith))
  have hpart : ∀ K : ℕ,
      ∑ n ∈ Finset.range (4 * K), LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n =
      ∑ k ∈ Finset.range K, altTerm k s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 4 * (K + 1) = 4 * K + 4 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      have h0 : χ4 ((4 * K : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h1 : χ4 ((4 * K + 1 : ℕ) : ZMod 4) = 1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h2 : χ4 ((4 * K + 2 : ℕ) : ZMod 4) = 0 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      have h3 : χ4 ((4 * K + 3 : ℕ) : ZMod 4) = -1 := by
        rw [χ4_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num <;> omega
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      simp only [LSeries.term_of_ne_zero (show 4 * K + 1 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 2 ≠ 0 by omega),
        LSeries.term_of_ne_zero (show 4 * K + 3 ≠ 0 by omega)]
      have ht0 : LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s (4 * K) = 0 := by
        by_cases hK : 4 * K = 0
        · simp [hK]
        · rw [LSeries.term_of_ne_zero hK, h0, zero_div]
      rw [ht0, h1, h2, h3]
      simp only [zero_add, altTerm, div_eq_mul_inv, cpow_neg]
      ring
  have ht1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (4 * K),
      LSeries.term (fun n : ℕ => χ4 (n : ZMod 4)) s n) atTop (𝓝 (LSeries (fun n : ℕ => χ4 (n : ZMod 4)) s)) :=
    hsumL.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  have ht2 : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, altTerm k s) atTop
      (𝓝 (∑' k : ℕ, altTerm k s)) :=
    hsumAlt.hasSum.tendsto_sum_nat
  simp_rw [hpart] at ht1
  exact tendsto_nhds_unique ht1 ht2

private lemma L4_eq_altSum {s : ℂ} (hs : 0 < s.re) :
    L4 s = ∑' k : ℕ, altTerm k s := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have han1 : AnalyticOnNhd ℂ L4 {z : ℂ | 0 < z.re} :=
    L4_differentiable.differentiableOn.analyticOnNhd hopen
  have han2 : AnalyticOnNhd ℂ (fun z => ∑' k : ℕ, altTerm k z) {z : ℂ | 0 < z.re} :=
    differentiableOn_altSum.analyticOnNhd hopen
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : L4 =ᶠ[𝓝 (2 : ℂ)] (fun z => ∑' k : ℕ, altTerm k z) := by
    refine Filter.eventually_of_mem
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)) ?_
    intro z hz
    exact L4_eq_altSum_of_one_lt_re hz
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconv.isPreconnected h2 hev hs

lemma norm_L4_le_of_re_ge {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, δ ≤ s.re → ‖L4 s‖ ≤ C * ‖s‖ := by
  have hsum : Summable (fun k : ℕ => ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    summable_altTerm_bound hδ
  let S := ∑' k : ℕ, ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))
  have hSpos : 0 < S := hsum.tsum_pos (fun k => by positivity) 0 (by positivity)
  refine ⟨2 * S, by positivity, fun s hs => ?_⟩
  rw [L4_eq_altSum (by linarith)]
  have hnorm_sum : Summable (fun k : ℕ => 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ))) :=
    hsum.mul_left _
  have hle : ∀ k : ℕ, ‖altTerm k s‖ ≤ 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := by
    intro k
    refine (norm_altTerm_le k (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)) (by positivity)
  have h1 := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hnorm_sum hle).norm
  have h2 := Summable.tsum_le_tsum hle (Summable.of_norm_bounded hnorm_sum hle).norm hnorm_sum
  calc
    ‖∑' k : ℕ, altTerm k s‖ ≤ ∑' k : ℕ, ‖altTerm k s‖ := h1
    _ ≤ ∑' k : ℕ, 2 * ‖s‖ * ((4 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1 : ℝ)) := h2
    _ = 2 * ‖s‖ * S := tsum_mul_left
    _ = (2 * S) * ‖s‖ := by ring

open scoped ArithmeticFunction.Moebius in

lemma norm_LFunction_two_lower (χ : DirichletCharacter ℂ 4) :
    ∃ b : ℝ, 0 < b ∧ ∀ s : ℂ, s.re = 2 → b ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  let f : ℕ → ℂ := (fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (μ n : ℂ))
  have hsum : LSeriesSummable f 2 := DirichletCharacter.LSeriesSummable_mul χ
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num))
  let B := 1 + ∑' n, ‖LSeries.term f 2 n‖
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨1 / B, by positivity, fun s hs => ?_⟩
  have h1 : 1 < s.re := by linarith
  have hnorm (n : ℕ) : ‖LSeries.term f s n‖ = ‖LSeries.term f 2 n‖ := by
    simp [LSeries.norm_term_eq, hs]
  have hsum' : Summable (fun n => ‖LSeries.term f s n‖) := by
    simpa only [hnorm] using (hsum.norm : Summable (fun n => ‖LSeries.term f 2 n‖))
  have hbound : ‖LSeries f s‖ ≤ B := by
    calc
      _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hsum'
      _ ≤ B := by simp only [hnorm, B]; linarith
  have hp := congrArg (fun z : ℂ => ‖z‖) (DirichletCharacter.LSeries.mul_mu_eq_one χ h1)
  change ‖LSeries (fun n : ℕ => (χ n : ℂ)) s * LSeries f s‖ = ‖(1 : ℂ)‖ at hp
  rw [norm_mul, norm_one] at hp
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1, div_le_iff₀ hB, ← hp]
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

private lemma log_block_bound {C : ℝ} (hC : 0 < C) (n : ℕ) :
    2*C * (Real.log ((n : ℝ)+3))^2 / (1/4+(n : ℝ)^2) ≤
      2048*C*(1/|(n : ℝ)+3|^(3/2 : ℝ)) := by
  let a := (n : ℝ) + 3
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hap : 0 < a := by linarith
  have hd : a^2 ≤ 64*(1/4+(n : ℝ)^2) := by
    dsimp [a]; nlinarith [sq_nonneg ((n : ℝ)-1/2), sq_nonneg (n : ℝ)]
  have hlog := Real.log_le_rpow_div hap.le (by norm_num : (0 : ℝ) < 1/4)
  have hlog' : (Real.log a)^2 ≤ 16 * a^(1/2 : ℝ) := by
    have h := pow_le_pow_left₀ (Real.log_nonneg ha) hlog 2
    rw [div_pow, ← Real.rpow_mul_natCast hap.le] at h
    norm_num at h
    linarith only [h]
  change 2*C*(Real.log a)^2/(1/4+(n : ℝ)^2) ≤ 2048*C*(1/|a|^(3/2 : ℝ))
  rw [abs_of_pos hap, mul_one_div, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hap _)]
  have hpow : a^(1/2 : ℝ)*a^(3/2 : ℝ) = a^2 := by
    rw [← Real.rpow_add hap]; norm_num
  calc
    _ ≤ (2*C*(16*a^(1/2 : ℝ)))*a^(3/2 : ℝ) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog' (by positivity)) (Real.rpow_nonneg hap.le _)
    _ = 32*C*a^2 := by rw [← hpow]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hd hC.le]

end OMA.ChebyshevZeroCount

namespace OMA.ChebyshevLocal

theorem borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

def blaschkeFactor (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma blaschkeFactor_denom_ne_zero {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem blaschkeFactor_norm_eq_one_on_sphere {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖blaschkeFactor s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := blaschkeFactor_denom_ne_zero hR hρ hz.le
  unfold blaschkeFactor
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
  
  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem blaschkeFactor_eval_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    blaschkeFactor s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold blaschkeFactor
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem blaschkeFactor_norm_center {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖blaschkeFactor s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [blaschkeFactor_eval_center hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

set_option maxHeartbeats 2000000 in

theorem exists_blaschke_factorization {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0
  
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot
  
  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => blaschkeFactor s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt
      
      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      · 
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      · 
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by
          
          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * blaschkeFactor s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := blaschkeFactor_denom_ne_zero hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, blaschkeFactor]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, blaschkeFactor_norm_eq_one_on_sphere hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, blaschkeFactor_norm_center hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : blaschkeFactor s₀ R ρ ρ = 0 := by simp [blaschkeFactor]
    have hprod_zero : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => blaschkeFactor s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := blaschkeFactor_denom_ne_zero hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold blaschkeFactor at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

set_option maxHeartbeats 2000000 in

theorem hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma hasDerivAt_logDeriv_list_prod {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

private lemma norm_center_prod {c : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) :
    ‖(Z.map (fun ρ => blaschkeFactor c (15/8) ρ c)).prod‖ ≤ (44/45 : ℝ)^Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    rw [mul_comm, blaschkeFactor_norm_center (by norm_num)]
    apply mul_le_mul (ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))) _ (by positivity)
      (by positivity)
    have h := hZ a (List.mem_cons_self ..)
    rw [mem_closedBall, dist_eq_norm] at h
    linarith

private lemma deriv_zero_free_factor {h : ℂ → ℂ} {c z : ℂ} {A : ℝ}
    (hd : DifferentiableOn ℂ h (ball c (11/6)))
    (hn : ∀ w ∈ ball c (11/6), h w ≠ 0)
    (hA : ∀ w ∈ ball c (11/6), ‖h w‖ ≤ A * ‖h c‖)
    (hz : z ∈ closedBall c (7/4)) :
    ‖deriv h z / h z‖ ≤ 5000 * Real.log A := by
  obtain ⟨L,h0,hL,he⟩ := exists_holomorphic_log_ball (by norm_num) hd hn
  have hLd : DifferentiableOn ℂ L (ball c (11/6)) :=
    fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
  have hc : 0 < ‖h c‖ := norm_pos_iff.mpr (hn _ (mem_ball_self (by norm_num)))
  have hre : ∀ w ∈ ball c (11/6), (L w).re ≤ Real.log A := by
    intro w hw
    have hpos := norm_pos_iff.mpr (div_ne_zero (hn _ hw) (norm_pos_iff.mp hc))
    have hh : ‖h w / h c‖ ≤ A := by rw [norm_div, div_le_iff₀ hc]; exact hA _ hw
    have hh' := Real.log_le_log hpos hh
    rwa [← he w hw, Complex.norm_exp, Real.log_exp] at hh'
  have hsub : closedBall z (1/24) ⊆ ball c (11/6) := by
    intro w hw
    rw [mem_ball]
    linarith [dist_triangle w z c, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hdiff := hLd.diffContOnCl_ball hsub
  have hbound : ∀ w ∈ sphere z (1/24), ‖L w‖ ≤ 86 * Real.log A := by
    intro w hw
    have hw' : ‖w-c‖ ≤ 43/24 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle w z c, mem_sphere.mp hw, mem_closedBall.mp hz]
    have hh := borelCaratheodory_sub_center (by norm_num) (by norm_num) hLd hre hw'
    rw [h0, sub_zero, zero_re, sub_zero] at hh
    norm_num at hh
    linarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hdiff hbound
  have hz' : z ∈ ball c (11/6) := hsub (mem_closedBall_self (by norm_num))
  rw [(hL _ hz').deriv] at hh
  linarith [hre c (mem_ball_self (by norm_num)), show (L c).re = 0 by simp [h0]]

private def reflectionTerm (c ρ z : ℂ) :=
  starRingEnd ℂ (ρ-c) / ((15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c))

private lemma norm_reflectionTerm {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) : ‖reflectionTerm c ρ z‖ ≤ 8 := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hm := mul_le_mul hρ hz (norm_nonneg _) (by norm_num)
  have h := norm_sub_norm_le ((15/8 : ℂ)^2) (starRingEnd ℂ (ρ-c)*(z-c))
  rw [norm_pow, norm_mul, Complex.norm_conj] at h
  rw [norm_div] at h
  norm_num only [Complex.norm_ofNat, Nat.cast_ofNat] at h
  unfold reflectionTerm
  rw [norm_div, Complex.norm_conj, div_le_iff₀ (by linarith)]
  linarith

private lemma factor_deriv {c ρ z : ℂ} (hρ : ρ ∈ closedBall c (11/6))
    (hz : z ∈ closedBall c (7/4)) (hn : z ≠ ρ) :
    HasDerivAt (blaschkeFactor c (15/8) ρ)
      (blaschkeFactor c (15/8) ρ z * (1/(z-ρ) + reflectionTerm c ρ z)) z := by
  rw [mem_closedBall, dist_eq_norm] at hρ hz
  have hden := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
    (lt_of_le_of_lt hρ (by norm_num)) (hz.trans (by norm_num))
  push_cast at hden
  have h := ((((hasDerivAt_id z).sub_const ρ).const_mul (15/8 : ℂ)).div
    ((((hasDerivAt_id z).sub_const c).const_mul (starRingEnd ℂ (ρ-c))).const_sub ((15/8 : ℂ)^2))
    hden)
  unfold blaschkeFactor
  push_cast
  apply h.congr_deriv
  let D := (15/8 : ℂ)^2 - starRingEnd ℂ (ρ-c)*(z-c)
  let u := z-ρ
  let v := starRingEnd ℂ (ρ-c)
  change (15/8 * 1 * D - 15/8 * u * -(v*1)) / D^2 = (15/8 * u / D) * (1/u + v/D)
  have hD : D ≠ 0 := hden
  have hu : u ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hD,hu]
  ring

private lemma sum_reflections_bound {c z : ℂ} (Z : List ℂ)
    (hZ : ∀ ρ ∈ Z, ρ ∈ closedBall c (11/6)) (hz : z ∈ closedBall c (7/4)) :
    ‖(Z.map (fun ρ => reflectionTerm c ρ z)).sum‖ ≤ 8 * Z.length := by
  induction Z with
  | nil => simp
  | cons a Z ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h := ih (fun ρ hρ => hZ _ (List.mem_cons_of_mem _ hρ))
    linarith [norm_add_le (reflectionTerm c a z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
      norm_reflectionTerm (hZ _ (List.mem_cons_self ..)) hz]

theorem local_poles {f : ℂ → ℂ} {c : ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall c (15/8))) (hc : f c ≠ 0)
    (hmax : ∀ w ∈ sphere c (15/8), ‖f w‖ ≤ A * ‖f c‖) :
    ∃ Z : List ℂ,
      (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ f ρ = 0) ∧
      (Z.length : ℝ) ≤ Real.log A / Real.log (45/44) ∧
      ∀ z ∈ closedBall c (7/4), f z ≠ 0 →
        ‖deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤
          (5000 + 8 / Real.log (45/44)) * Real.log A := by
  obtain ⟨Z,h,hZ,_,hhol,hnz,hfac,hbound⟩ := exists_blaschke_factorization
    (r := 11/6) (by norm_num) (by norm_num) hf hc hmax
  let P := fun w => (Z.map (fun ρ => blaschkeFactor c (15/8) ρ w)).prod
  have hcen : f c = h c * P c := hfac _ (mem_closedBall_self (by norm_num))
  have hncen := congrArg norm hcen
  rw [norm_mul] at hncen
  have hZr := fun ρ hρ => (hZ ρ hρ).1
  have hP := norm_center_prod Z hZr
  change ‖P c‖ ≤ _ at hP
  have hP1 : (44/45:ℝ)^Z.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hch : ‖f c‖ ≤ ‖h c‖ := by
    rw [hncen]; exact mul_le_of_le_one_right (norm_nonneg _) (hP.trans hP1)
  have hA' := hbound c (mem_closedBall_self (by norm_num))
  have hunit : 1 ≤ A * (44/45 : ℝ)^Z.length := by
    apply le_of_mul_le_mul_left (a := ‖f c‖) _ (norm_pos_iff.mpr hc)
    rw [mul_one]
    calc
      ‖f c‖ = ‖h c‖ * ‖P c‖ := hncen
      _ ≤ (A * ‖f c‖) * (44/45 : ℝ)^Z.length :=
        mul_le_mul hA' hP (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hlog := Real.log_le_log zero_lt_one hunit
  rw [Real.log_one, Real.log_mul (by linarith) (by positivity), Real.log_pow,
    show Real.log (44/45) = -Real.log (45/44) by
      rw [← Real.log_inv]; congr 1; norm_num] at hlog
  have hlength : (Z.length : ℝ) ≤ Real.log A / Real.log (45/44) := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
  refine ⟨Z, fun ρ hρ => ⟨hZr _ hρ,(hZ _ hρ).2.2⟩, hlength, ?_⟩
  intro z hz hfz
  have hsmall : ball c (11/6) ⊆ closedBall c (15/8) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hzbig : z ∈ ball c (15/8) :=
    closedBall_subset_ball (by norm_num : (7/4 : ℝ) < 15/8) hz
  have hhz := hnz z (closedBall_subset_closedBall (by norm_num) hz)
  have hhd := (hhol _ (ball_subset_closedBall hzbig)).differentiableAt
  have hb := deriv_zero_free_factor (hhol.differentiableOn.mono hsmall)
    (fun w hw => hnz w (ball_subset_closedBall hw))
    (fun w hw => (hbound w (hsmall hw)).trans (mul_le_mul_of_nonneg_left hch (by linarith))) hz
  let B := fun ρ => blaschkeFactor c (15/8) ρ
  let d := fun ρ => 1/(z-ρ) + reflectionTerm c ρ z
  have hzp (ρ : ℂ) (hρ : ρ ∈ Z) : z ≠ ρ := fun he => hfz (he ▸ (hZ _ hρ).2.2)
  have hden (ρ : ℂ) (hρ : ρ ∈ Z) : B ρ z ≠ 0 := by
    have hr : ‖ρ-c‖ ≤ 11/6 := by simpa [mem_closedBall,dist_eq_norm] using hZr _ hρ
    have hzB : ‖z-c‖ ≤ 15/8 := by simpa [dist_eq_norm] using (mem_ball.mp hzbig).le
    have hd := blaschkeFactor_denom_ne_zero (R := 15/8) (by norm_num)
      (lt_of_le_of_lt hr (by norm_num)) hzB
    exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (hzp _ hρ))) hd
  have hPd := hasDerivAt_logDeriv_list_prod (L := Z) (s₀ := z) (F := B)
    (F' := fun ρ => B ρ z * d ρ) (fun ρ hρ => factor_deriv (hZr _ hρ) hz (hzp _ hρ)) hden
  have heq : (Z.map (fun ρ => B ρ z * d ρ / B ρ z)) = Z.map d :=
    List.map_congr_left fun ρ hρ => mul_div_cancel_left₀ _ (hden _ hρ)
  rw [heq] at hPd
  have hev : f =ᶠ[𝓝 z] fun w => h w * P w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hzbig) fun w hw => hfac _ (ball_subset_closedBall hw)
  have hd := (hhd.hasDerivAt.mul hPd).congr_of_eventuallyEq hev
  have hfact : f z = h z * P z := hev.eq_of_nhds
  have hpnz : P z ≠ 0 := right_ne_zero_of_mul (hfact ▸ hfz)
  have hsplit : (Z.map d).sum = (Z.map (fun ρ => 1/(z-ρ))).sum +
      (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    simp [d, List.sum_map_add]
  have hrewrite : deriv f z / f z - (Z.map (fun ρ => 1/(z-ρ))).sum =
      deriv h z / h z + (Z.map (fun ρ => reflectionTerm c ρ z)).sum := by
    rw [hd.deriv,hfact]
    change (deriv h z * P z + h z * (P z * (Z.map d).sum)) / _ - _ = _
    rw [hsplit]; field_simp; ring
  rw [hrewrite]
  have hn := sum_reflections_bound Z hZr hz
  linarith [norm_add_le (deriv h z / h z) ((Z.map (fun ρ => reflectionTerm c ρ z)).sum),
    show 8 * (Real.log A / Real.log (45/44)) = (8 / Real.log (45/44)) * Real.log A by ring]

end OMA.ChebyshevLocal

namespace OMA.ChebyshevZeroCount

theorem logDeriv_L4_local_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      let c : ℂ := 2 + I * (t : ℂ)
      ∃ Z : List ℂ, (∀ ρ ∈ Z, ρ ∈ closedBall c (11/6) ∧ L4 ρ = 0) ∧
        (Z.length : ℝ) ≤ C * Real.log (|t|+2) ∧
        ∀ z ∈ closedBall c (7/4), L4 z ≠ 0 →
          ‖deriv L4 z / L4 z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ C * Real.log (|t|+2) := by
  obtain ⟨a,ha,hgrow⟩ := norm_L4_le_of_re_ge (by norm_num : (0:ℝ)<1/8)
  obtain ⟨b,hb,hlower⟩ := norm_LFunction_two_lower χ4
  let K := max 1 (2*a/b)
  have hK : 1 ≤ K := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < Real.log (45/44) := Real.log_pos (by norm_num)
  let V := Real.log K / Real.log 2 + 1
  have hlogK := Real.log_nonneg hK
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨(5000+8/Real.log (45/44))*V, by positivity, fun t => ?_⟩
  let c : ℂ := 2 + I * (t : ℂ)
  have hc : c.re = 2 := by simp [c]
  have hcsize : ‖c‖ ≤ 2 + |t| := by simpa [c] using norm_add_le (2:ℂ) (I*(t:ℂ))
  have hlow : b ≤ ‖L4 c‖ := hlower _ hc
  let A := K*(|t|+2)
  have ht := abs_nonneg t
  have hA : 1 ≤ A := by
    dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ |t|+2 by positivity)]
  have hmax : ∀ w ∈ sphere c (15/8), ‖L4 w‖ ≤ A*‖L4 c‖ := by
    intro w hw
    have hdist : ‖w-c‖ = 15/8 := by simpa [mem_sphere,dist_eq_norm] using hw
    have hdiff := Complex.abs_re_le_norm (w-c)
    rw [sub_re,hc,hdist] at hdiff
    have hre : 1/8 ≤ w.re := by linarith [(abs_le.mp hdiff).1]
    have hnorm := norm_add_le (w-c) c
    rw [sub_add_cancel,hdist] at hnorm
    have hKb : 2*a ≤ K*b := (div_le_iff₀ hb).mp (le_max_right _ _)
    calc
      ‖L4 w‖ ≤ a*‖w‖ := hgrow w hre
      _ ≤ (2*a)*(|t|+2) := by
        have hwsize : ‖w‖ ≤ 2*(|t|+2) := by linarith
        linarith [mul_le_mul_of_nonneg_left hwsize ha.le]
      _ ≤ K*b*(|t|+2) := mul_le_mul_of_nonneg_right hKb (by positivity)
      _ = A*b := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)
  obtain ⟨Z,hZ,hlen,happrox⟩ := OMA.ChebyshevLocal.local_poles hA
    (fun w _ => L4_differentiable.analyticAt w) (norm_pos_iff.mp (hb.trans_le hlow)) hmax
  have htlog : Real.log 2 ≤ Real.log (|t|+2) := Real.log_le_log (by norm_num) (by linarith)
  have hlogA : Real.log A ≤ V * Real.log (|t|+2) := by
    rw [show A = K*(|t|+2) by rfl, Real.log_mul (by linarith) (by positivity)]
    have hs := mul_le_mul_of_nonneg_left htlog (div_nonneg hlogK hlog2.le)
    rw [div_mul_cancel₀ _ hlog2.ne'] at hs
    dsimp [V]; linarith
  refine ⟨Z,hZ,?_, fun z hz hn => (happrox z hz hn).trans ?_⟩
  · have hC : 1 / Real.log (45/44) ≤ 5000 + 8/Real.log (45/44) := by
      linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 1) hD.le,
        show 8/Real.log (45/44) = 8*(1/Real.log (45/44)) by ring]
    calc
      (Z.length : ℝ) ≤ _ := hlen
      _ = (1 / Real.log (45/44)) * Real.log A := by ring
      _ ≤ (5000+8/Real.log (45/44))*(V*Real.log (|t|+2)) :=
        mul_le_mul hC hlogA (Real.log_nonneg hA) (by positivity)
      _ = _ := by ring
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlogA (by positivity)

private lemma L4_grh_nz_right
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2)
    {z : ℂ} (h : 1/2 < z.re) : L4 z ≠ 0 := by
  by_cases h1 : z.re < 1
  · intro hz
    linarith [hG z (by linarith) h1 hz]
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) (le_of_not_gt h1)

private lemma int_lorentzian_le (a b γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ t in a..b, (δ^2+(t-γ)^2)⁻¹) ≤ Real.pi/δ := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => (δ^2+t^2)⁻¹),
    integral_inv_sq_add_sq hδ.ne',inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  linarith [Real.arctan_lt_pi_div_two ((b-γ)/δ),Real.neg_pi_div_two_lt_arctan ((a-γ)/δ)]

/-- Unit-window second moment from a list of poles, with repetitions for multiplicity.
The approximation is required only at the evaluation points inside that window. -/
theorem unit_second_moment_of_local_poles (F : ℂ → ℂ)
    (hc : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      Continuous fun t : ℝ => F (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I))
    {C : ℝ} (hC : 0 < C)
    (hp : ∀ a : ℝ, ∃ Z : List ℂ, (∀ ρ ∈ Z, ρ.re = 1/2) ∧
      (Z.length : ℝ) ≤ C * Real.log (|a|+2) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → ∀ t ∈ Set.Icc (a-1/2) (a+1/2),
        let z : ℂ := ((1/2+δ:ℝ):ℂ)+(t:ℂ)*I
        ‖F z - (Z.map (fun ρ => 1/(z-ρ))).sum‖ ≤ C * Real.log (|a|+2)) :
    ∃ K : ℝ, 0 < K ∧ ∀ a δ : ℝ, 0 < δ → δ ≤ 1/2 →
      (∫ t in (a-1/2)..(a+1/2),
        ‖F (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖^2) ≤
        K * (Real.log (|a|+2))^2 / δ := by
  classical
  refine ⟨(2+2*Real.pi)*C^2,by positivity,?_⟩
  intro a δ hd hd'
  obtain ⟨Z,hzre,hlen,herr⟩ := hp a
  let B := C*Real.log (|a|+2)
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.log_nonneg (by linarith [abs_nonneg a]))
  let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  let P := fun (i : Fin Z.length) (t : ℝ) => 1/(s t - Z.get i)
  let Q := fun (i : Fin Z.length) (t : ℝ) => (δ^2+(t-(Z.get i).im)^2)⁻¹
  have hQ (i : Fin Z.length) (t : ℝ) : ‖P i t‖^2 = Q i t := by
    dsimp [P,Q]
    rw [norm_div,norm_one,one_div,inv_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,(hs t).1,(hs t).2,hzre _ (List.getElem_mem ..)]
    congr 1; ring
  have hsum (t : ℝ) : (Z.map (fun ρ => 1/(s t-ρ))).sum = ∑ i, P i t := by
    rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
      ‖F (s t)‖^2 ≤ 2*B^2 + 2*(Z.length:ℝ)*(∑ i, Q i t) := by
    have hh := herr δ hd hd' t ht
    change ‖F (s t) - (Z.map (fun ρ => 1/(s t-ρ))).sum‖ ≤ B at hh
    rw [hsum t] at hh
    have htri := norm_add_le (F (s t)-∑ i, P i t) (∑ i, P i t)
    rw [sub_add_cancel] at htri
    change ‖F (s t)-∑ i, P i t‖ ≤ B at hh
    let A := ∑ i, ‖P i t‖
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnorm : ‖F (s t)‖ ≤ B+A := by
      linarith [show ‖∑ i, P i t‖ ≤ A from norm_sum_le ..]
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖P i t‖)
    simp only [Finset.card_univ,Fintype.card_fin,hQ] at hsq
    change A^2 ≤ _ at hsq
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,sq_nonneg (B-A)]
  let l := a-1/2
  let r := a+1/2
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hQi (i : Fin Z.length) : Continuous (Q i) := by
    dsimp [Q]; fun_prop (disch := intro t; positivity)
  have hQsum : Continuous (fun t => ∑ i, Q i t) := continuous_finsetSum _ fun i _ => hQi i
  have hF : Continuous (fun t : ℝ => ‖F (s t)‖^2) := by
    exact (hc δ hd hd').norm.pow 2
  have hineq := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => ‖F (s t)‖^2)
    (g := fun t => 2*B^2+2*(Z.length:ℝ)*(∑ i, Q i t)) hlr (hF.intervalIntegrable l r)
    ((continuous_const.add (continuous_const.mul hQsum)).intervalIntegrable l r) he
  have hterm : IntervalIntegrable (fun u => 2*(Z.length:ℝ)*(∑ i, Q i u)) volume l r :=
    (continuous_const.mul hQsum).intervalIntegrable l r
  rw [intervalIntegral.integral_add intervalIntegrable_const hterm,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum] at hineq
  · have hS : (∑ i : Fin Z.length, ∫ t in l..r, Q i t) ≤ (Z.length:ℝ)*(Real.pi/δ) := by
      calc
        _ ≤ ∑ _i : Fin Z.length, Real.pi/δ := Finset.sum_le_sum fun i _ =>
          int_lorentzian_le l r (Z.get i).im hd
        _ = _ := by simp
    have hr' : r-l = 1 := by dsimp [r,l]; ring
    rw [hr',one_smul] at hineq
    have hlen' : (Z.length:ℝ) ≤ B := hlen
    have hmul := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 2*(Z.length:ℝ))
    have hzsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Z.length) hlen' 2
    have hh : 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) ≤ (2+2*Real.pi)*B^2/δ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hzsq Real.pi_pos.le,
        mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) (sq_nonneg B)]
    change (∫ t in l..r, ‖F (s t)‖^2) ≤ _
    calc
      _ ≤ 2*B^2+2*(Z.length:ℝ)*((Z.length:ℝ)*(Real.pi/δ)) := by linarith
      _ ≤ _ := hh.trans_eq (by dsimp [B]; ring)
  · exact fun i _ => (hQi i).intervalIntegrable l r

theorem logDeriv_L4_unit_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a δ : ℝ, 0 < δ → δ ≤ 1/2 →
      (∫ t in (a-1/2)..(a+1/2),
        ‖logDeriv L4 (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖^2) ≤
        K * (Real.log (|a|+2))^2 / δ := by
  classical
  obtain ⟨C,hC,hp⟩ := logDeriv_L4_local_approx
  apply unit_second_moment_of_local_poles (logDeriv L4) _ hC
  · intro a
    obtain ⟨Z,hZ,hlen,herr⟩ := hp a
    let c : ℂ := 2+(a:ℂ)*I
    refine ⟨Z, ?_, hlen, ?_⟩
    · intro ρ hρ
      obtain ⟨hh,hzero⟩ := hZ _ hρ
      have hdist : ‖ρ-c‖ ≤ 11/6 := by simpa only [c,mul_comm I,mem_closedBall,dist_eq_norm] using hh
      have h := Complex.abs_re_le_norm (ρ-c)
      rw [Complex.sub_re,show c.re=2 by simp [c]] at h
      have hr : 0 < ρ.re := by linarith [(abs_le.mp (h.trans hdist)).1]
      have hu : ρ.re < 1 := by
        by_contra! h'
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ4 (.inl χ4_ne_one) h' hzero
      exact hG _ hr hu hzero
    · intro δ hd hd' t ht
      let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
      have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
      have hball : s t ∈ closedBall c (7/4) := by
        rw [mem_closedBall,dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by norm_num),
          ← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
          (hs t).1,(hs t).2,show c.re=2 by simp [c],show c.im=a by simp [c]]
        have h1 : (1/2+δ-2)^2 ≤ (3/2:ℝ)^2 := by
          apply sq_le_sq' <;> linarith
        have h2 : (t-a)^2 ≤ (1/2:ℝ)^2 := by
          apply sq_le_sq' <;> linarith [ht.1,ht.2]
        nlinarith
      exact herr (s t) (by simpa [c,mul_comm I] using hball)
        (L4_grh_nz_right hG (by rw [(hs t).1]; linarith))
  · intro δ hd hd'
    let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
    have hs' : Continuous s := by dsimp [s]; fun_prop
    have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by simp [s]; linarith)
    exact (L4_differentiable.deriv.continuous.comp hs').div
      (L4_differentiable.continuous.comp hs') hn

private noncomputable def windowWeight (a : ℝ) := Real.log (|a|+3)^2 / (1/4+a^2)

private lemma summable_windowWeight : Summable fun n : ℤ => windowWeight n := by
  have h := (Real.summable_one_div_nat_add_rpow 3 (3/2)).mpr (by norm_num)
  have hn : Summable fun n : ℕ => windowWeight n := by
    refine (h.mul_left 1024).of_nonneg_of_le (fun n => by dsimp [windowWeight]; positivity) ?_
    intro n
    have hh := log_block_bound (C := 1/2) (by norm_num) n
    norm_num [windowWeight] at hh ⊢
    exact hh
  apply summable_int_iff_summable_nat_and_neg.mpr
  exact ⟨by simpa using hn,by simpa [windowWeight] using hn⟩

/-- Sum the unit-window moment over the full vertical line with the Perron denominator. -/
theorem vertical_second_moment_of_windows (F : ℂ → ℂ)
    (hc : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      Continuous fun t : ℝ => F (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I))
    {K : ℝ} (hK : 0 < K)
    (hblock : ∀ a δ : ℝ, 0 < δ → δ ≤ 1/2 →
      (∫ t in (a-1/2)..(a+1/2), ‖F (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖^2) ≤
        K * (Real.log (|a|+2))^2 / δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
      let H := fun t => ‖F (s t)/(s t)‖^2
      Integrable H ∧ (∫ t, H t) ≤ C/δ := by
  let V := ∑' n : ℤ, windowWeight n
  have hV : 0 ≤ V := tsum_nonneg fun n => by dsimp [windowWeight]; positivity
  refine ⟨3*K*(V+1),by positivity,?_⟩
  intro δ hd hd' s H
  have hs (t : ℝ) : (s t).re = 1/2+δ ∧ (s t).im = t := by simp [s]
  have hsn (t : ℝ) : s t ≠ 0 := by
    intro e
    have h := (hs t).1; rw [e,Complex.zero_re] at h; linarith
  have hs' : Continuous s := by dsimp [s]; fun_prop
  have hD : Continuous fun t => F (s t) := hc δ hd hd'
  have hH : Continuous H := ((hD.div hs' hsn).norm.pow 2)
  let W := fun n : ℤ => Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1)
  have hbound (n : ℤ) : (∫ t in W n, H t) ≤ (3*K/δ)*windowWeight n := by
    let a : ℝ := n
    let p := 1/4+a^2
    have hp : 0 < p := by dsimp [p]; positivity
    have he (t : ℝ) (ht : t ∈ Set.Icc (a-1/2) (a+1/2)) :
        H t ≤ (3/p)*‖F (s t)‖^2 := by
      have hden : ‖s t‖^2 = (1/2+δ)^2+t^2 := by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,(hs t).1,(hs t).2]; ring
      have hsub : (a-t)^2 ≤ (1/2:ℝ)^2 := sq_le_sq' (by linarith [ht.2]) (by linarith [ht.1])
      have hp' : p ≤ 3*‖s t‖^2 := by
        dsimp [p]; rw [hden]
        nlinarith [sq_nonneg (a-2*t),sq_nonneg δ,sq_nonneg t]
      dsimp only [H]
      rw [norm_div,div_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (hsn t)))]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hp' (sq_nonneg ‖F (s t)‖)]
    have hi := intervalIntegral.integral_mono_on (μ := volume) (show a-1/2 ≤ a+1/2 by linarith)
      (hH.intervalIntegrable _ _) ((hD.norm.pow 2).intervalIntegrable _ _ |>.const_mul (3/p)) he
    rw [intervalIntegral.integral_const_mul] at hi
    have hh := hblock a δ hd hd'
    change (∫ t in (a-1/2)..(a+1/2), ‖F (s t)‖^2) ≤ _ at hh
    have hlog : Real.log (|a|+2)^2 ≤ Real.log (|a|+3)^2 := pow_le_pow_left₀
      (Real.log_nonneg (by linarith [abs_nonneg a])) (Real.log_le_log (by positivity) (by linarith)) 2
    have hl : (-1/2:ℝ) + n = a-1/2 := by dsimp [a]; ring
    have hr : (-1/2:ℝ)+n+1 = a+1/2 := by dsimp [a]; ring
    rw [intervalIntegral.integral_of_le (by linarith)] at hi
    change ∫ t in Set.Ioc (-1/2+(n:ℝ)) (-1/2+(n:ℝ)+1), H t ≤ _
    rw [hr,hl]
    calc
      _ ≤ (3/p)*(K*Real.log (|a|+2)^2/δ) := hi.trans (mul_le_mul_of_nonneg_left hh (by positivity))
      _ ≤ (3/p)*(K*Real.log (|a|+3)^2/δ) := by gcongr
      _ = _ := by dsimp [windowWeight,p,a]; ring
  have hnn (x : ℝ) : 0 ≤ H x := sq_nonneg _
  have hS : Summable fun n : ℤ => ∫ t in W n, H t :=
    (summable_windowWeight.mul_left (3*K/δ)).of_nonneg_of_le (fun n => integral_nonneg hnn) hbound
  have hcover : ⋃ n : ℤ, W n = Set.univ := iUnion_Ioc_add_intCast (-1/2:ℝ)
  have hi : Integrable H := by
    rw [← integrableOn_univ,← hcover]
    exact integrableOn_iUnion_of_summable_integral_norm
      (fun n => (hH.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
      (by simpa only [Real.norm_of_nonneg (hnn _)] using hS)
  refine ⟨hi,?_⟩
  have hsum := hi.hasSum_intervalIntegral (-1/2)
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one)] at hsum
  change HasSum (fun n => ∫ t in W n, H t) (∫ t, H t) at hsum
  rw [← hsum.tsum_eq]
  calc
    _ ≤ ∑' n : ℤ, (3*K/δ)*windowWeight n :=
      hS.tsum_le_tsum hbound (summable_windowWeight.mul_left _)
    _ = (3*K/δ)*V := tsum_mul_left
    _ ≤ _ := by rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]; nlinarith

theorem logDeriv_L4_vertical_second_moment
    (hG : ∀ s : ℂ, 0 < s.re → s.re < 1 → L4 s = 0 → s.re = 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
      let H := fun t => ‖logDeriv L4 (s t)/(s t)‖^2
      Integrable H ∧ (∫ t, H t) ≤ C/δ := by
  obtain ⟨K,hK,hblock⟩ := logDeriv_L4_unit_second_moment hG
  refine vertical_second_moment_of_windows (logDeriv L4) ?_ hK hblock
  intro δ hd hd'
  let s := fun t : ℝ => (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)
  have hs' : Continuous s := by dsimp [s]; fun_prop
  have hn (t : ℝ) : L4 (s t) ≠ 0 := L4_grh_nz_right hG (by simp [s]; linarith)
  exact (L4_differentiable.deriv.continuous.comp hs').div
      (L4_differentiable.continuous.comp hs') hn

end OMA.ChebyshevZeroCount

open OMA.ChebyshevZeroCount in
theorem OMA.solution : OMA.R_ChebyshevBias_knapowski_turan_natural_density_false_R1_H1_R1.H2 := by
  intro hG
  obtain ⟨C, hC, h⟩ := logDeriv_L4_vertical_second_moment hG
  refine ⟨C, hC, fun σ hσ hσ' => ?_⟩
  have hh := h (σ - 1/2) (by linarith) (by linarith)
  simpa only [show (1/2 : ℝ) + (σ - 1/2) = σ by ring,
    logDeriv_apply, L4, χ4, div_div, mul_comm] using hh
