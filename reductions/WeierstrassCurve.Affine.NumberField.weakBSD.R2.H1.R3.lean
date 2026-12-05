import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2
import Mathlib

/-!
A finite moment test for Hasse–Weil meromorphic continuation. Absolute
convergence identifies the Taylor coefficients at 2 with logarithmic moments.
Finite polynomial multipliers may vary with both the tested degree and the
cutoff in the Dirichlet sum. A compactness argument extracts a single limit.
The coefficient bounds make the limit multiplier and the product entire.
The final quotient agrees pointwise with the original Dirichlet series on
its convergence half-plane, even where the multiplier vanishes.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

open Filter Topology Set
open scoped BigOperators

theorem extract_moment_multiplier (a : ℕ → ℂ) (u : ℕ → ℕ → ℂ)
    (hu : ∀ k, Tendsto (fun X ↦ u X k) atTop (𝓝 (a k)))
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (hf : ∀ N : ℕ, ∃ X ≥ N, ∃ q : ℕ → ℂ, q 0 = 1 ∧ ∀ k ≤ N,
      ‖q k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q j * u X (k-j)‖ ≤ M k) :
    ∃ b : ℕ → ℂ, b 0 = 1 ∧ ∀ k,
      ‖b k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), b j * a (k-j)‖ ≤ M k := by
  classical
  choose X hX q hq0 hq using hf
  let box : Set (ℕ → ℂ) := {b | ∀ j, b j ∈ Metric.closedBall 0 (M j)}
  have hb : IsCompact box := isCompact_pi_infinite (fun j ↦ isCompact_closedBall (0 : ℂ) (M j))
  let v (N j : ℕ) : ℂ := if j ≤ N then q N j else 0
  have hv (N : ℕ) : v N ∈ box := by
    intro j
    by_cases hj : j ≤ N
    · simpa [v, hj, Metric.mem_closedBall] using (hq N j hj).1
    · simpa [v, hj, Metric.mem_closedBall] using hM j
  obtain ⟨b, hb', φ, hφ, hvφ⟩ := hb.isSeqCompact hv
  have hvj (j : ℕ) : Tendsto (fun n ↦ v (φ n) j) atTop (𝓝 (b j)) := tendsto_pi_nhds.mp hvφ j
  have hXφ : Tendsto (X ∘ φ) atTop atTop := (tendsto_atTop_mono hX tendsto_id).comp hφ.tendsto_atTop
  have hzero : b 0 = 1 := by
    apply tendsto_nhds_unique (hvj 0)
    simpa only [v, Nat.zero_le, if_true, hq0] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℂ)) atTop (𝓝 1))
  refine ⟨b, hzero, fun k ↦ ⟨by simpa [Metric.mem_closedBall] using hb' k, ?_⟩⟩
  have hc : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k+1), v (φ n) j * u (X (φ n)) (k-j))
      atTop (𝓝 (∑ j ∈ Finset.range (k+1), b j * a (k-j))) :=
    tendsto_finsetSum _ fun j _ ↦ (hvj j).mul ((hu (k-j)).comp hXφ)
  apply le_of_tendsto hc.norm
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop k] with n hn
  have he : (∑ j ∈ Finset.range (k+1), v (φ n) j * u (X (φ n)) (k-j)) =
      ∑ j ∈ Finset.range (k+1), q (φ n) j * u (X (φ n)) (k-j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [v, hjk.trans hn]
  exact (congrArg norm he).le.trans (hq (φ n) k hn).2

theorem tendsto_truncated_logarithmic_moment {f : ℕ → ℂ}
    (hf : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal)) (n : ℕ) :
    Tendsto (fun X : ℕ ↦ (-1:ℂ)^n *
        (∑ j ∈ Finset.range X, LSeries.term (LSeries.logMul^[n] f) 2 j) / n.factorial)
      atTop (𝓝 ((-1:ℂ)^n * LSeries (LSeries.logMul^[n] f) 2 / n.factorial)) := by
  have hs : LSeriesSummable (LSeries.logMul^[n] f) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.absicssaOfAbsConv_logPowMul]
    exact lt_of_le_of_lt hf (by norm_num)
  have hsum : HasSum (LSeries.term (LSeries.logMul^[n] f) 2)
      (LSeries (LSeries.logMul^[n] f) 2) := hs.LSeriesHasSum
  exact (hsum.tendsto_sum_nat.const_mul _).div_const _

theorem LSeries_analyticOnNhd_three_halves {f : ℕ → ℂ}
    (h : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal)) :
    AnalyticOnNhd ℂ (LSeries f) {z : ℂ | 3/2 < z.re} := by
  intro z hz
  exact LSeries_analyticOnNhd f z (h.trans_lt (EReal.coe_lt_coe_iff.mpr hz))

theorem LSeries_logMoment_hasSum {f : ℕ → ℂ}
    (h : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal)) {z : ℂ}
    (hz : z ∈ Metric.ball 2 (1/4 : ℝ)) :
    HasSum (fun n : ℕ => ((-1:ℂ)^n * LSeries (LSeries.logMul^[n] f) 2 /
      (n.factorial : ℂ)) * (z-2)^n) (LSeries f z) := by
  have hsub : Metric.ball (2:ℂ) (1/4 : ℝ) ⊆ {w : ℂ | 3/2 < w.re} := by
    intro w hw
    have hnorm := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hnorm
    have hre := Complex.abs_re_le_norm (w - 2)
    rw [Complex.sub_re] at hre
    have hl := (abs_le.mp hre).1
    change (3/2 : ℝ) < w.re
    norm_num at hl
    linarith
  have hd := (LSeries_analyticOnNhd_three_halves h).differentiableOn.mono hsub
  have h2 : LSeries.abscissaOfAbsConv f < (2:ℂ).re := by
    apply h.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    norm_num
  refine (Complex.hasSum_taylorSeries_on_ball hd hz).congr_fun fun n => ?_
  rw [LSeries_iteratedDeriv n h2]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

theorem entire_coefficient_series (c : ℕ → ℂ)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ => ‖c n‖ * R ^ n) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n : ℕ, c n * (z - 2) ^ n) univ := by
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : p.radius = ⊤ := p.radius_eq_top_of_summable_norm fun r => by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm] using hc r r.coe_nonneg
  have hpos : 0 < p.radius := hr.symm ▸ ENNReal.zero_lt_top
  intro z _
  have hx : z - 2 ∈ Metric.eball (0 : ℂ) p.radius := by simp [hr]
  have h := (p.hasFPowerSeriesOnBall hpos).analyticAt_of_mem hx
  have h' : AnalyticAt ℂ (fun w : ℂ => ∑' n : ℕ, c n * w^n) (z-2) := by
    change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum c : ℂ → ℂ) (z-2) at h
    simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul] using h
  have hs : AnalyticAt ℂ (fun w : ℂ => w - 2) z := analyticAt_id.sub analyticAt_const
  exact h'.comp_of_eq hs rfl

theorem coefficient_product_at (a b c : ℕ → ℂ) (w : ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ * ‖w‖^n)
    (hb : Summable fun n : ℕ => ‖b n‖ * ‖w‖^n)
    (hc : ∀ n : ℕ, c n = ∑ j ∈ Finset.range (n+1), b j * a (n-j)) :
    (∑' n : ℕ, c n * w^n) =
      (∑' n : ℕ, b n * w^n) * (∑' n : ℕ, a n * w^n) := by
  have ha' : Summable fun n : ℕ => ‖a n * w^n‖ := by simpa only [norm_mul, norm_pow] using ha
  have hb' : Summable fun n : ℕ => ‖b n * w^n‖ := by simpa only [norm_mul, norm_pow] using hb
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb' ha']
  apply tsum_congr
  intro n
  rw [hc, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := by simpa using Finset.mem_range.mp hj
  calc
    b j * a (n-j) * w^n = b j * a (n-j) * w^(j+(n-j)) := by rw [Nat.add_sub_of_le h]
    _ = _ := by rw [pow_add]; ring

theorem coefficient_quotient_data (a b c : ℕ → ℂ)
    (hb : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ => ‖b n‖ * R ^ n)
    (hc : ∀ R : ℝ, 0 ≤ R → Summable fun n : ℕ => ‖c n‖ * R ^ n)
    (hprod : ∀ n : ℕ, c n = ∑ j ∈ Finset.range (n+1), b j * a (n-j)) :
    let B := fun z : ℂ => ∑' n : ℕ, b n * (z-2)^n
    let C := fun z : ℂ => ∑' n : ℕ, c n * (z-2)^n
    AnalyticOnNhd ℂ B univ ∧ AnalyticOnNhd ℂ C univ ∧
      ∀ z : ℂ, (Summable fun n : ℕ => ‖a n‖ * ‖z-2‖ ^ n) →
        C z = B z * ∑' n : ℕ, a n * (z-2)^n := by
  exact ⟨entire_coefficient_series b hb, entire_coefficient_series c hc,
    fun z ha => coefficient_product_at a b c _ ha (hb _ (norm_nonneg _)) hprod⟩

theorem centered_series_value (b : ℕ → ℂ) :
    (∑' n : ℕ, b n * ((2:ℂ)-2)^n) = b 0 := by
  simpa only [sub_self, FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul, mul_one]
    using (FormalMultilinearSeries.ofScalarsSum_zero (E := ℂ) b)

theorem continuation_of_entire_germ
    {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K) (A B : ℂ → ℂ)
    (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z)
    (h2 : B 2 = 1) (hL : AnalyticOnNhd ℂ E.LSeries {z : ℂ | 3/2 < z.re})
    (hg : A =ᶠ[𝓝 2] fun z => B z * E.LSeries z) :
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L := by
  classical
  have heq : EqOn A (fun z => B z * E.LSeries z) {z : ℂ | 3/2 < z.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hA z)
      (fun z hz => (hB z).mul (hL z hz)) (convex_halfSpace_re_gt _).isPreconnected
      (show (2:ℂ) ∈ {z : ℂ | 3/2 < z.re} by norm_num) hg
  let L (z : ℂ) := if 3 / 2 < z.re then E.LSeries z else A z / B z
  refine ⟨L, ?_, fun z hz => if_pos hz⟩
  intro z
  have hnon : ∀ᶠ y in 𝓝[≠] z, B y ≠ 0 := by
    by_contra! hh
    have hz : EqOn B 0 univ :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (fun w _ => hB w)
        isPreconnected_univ (mem_univ z) hh
    have hh2 := hz (mem_univ (2:ℂ))
    change B 2 = 0 at hh2
    rw [h2] at hh2
    exact one_ne_zero hh2
  apply ((hA z).meromorphicAt.div (hB z).meromorphicAt).congr
  filter_upwards [hnon] with w hw
  change A w / B w = (if 3 / 2 < w.re then E.LSeries w else A w / B w)
  split_ifs with h
  · rw [div_eq_iff hw, heq h, mul_comm]
  · rfl

/-- Absolute convergence on the arithmetic half-plane. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3/2 : ℝ) : EReal)

/-- Finite tests for cancellation of the truncated logarithmic moments at 2.
The common envelope controls both coefficient arrays at every geometric scale.
Each test uses the first N+1 coefficients of a polynomial and a finite Dirichlet sum. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let u := fun (X k : ℕ) ↦ (-1:ℂ)^k *
      (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / k.factorial
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R^k) ∧
      ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
        ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k+1), q.coeff j * u X (k-j)‖ ≤ M k

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2.H1 := by
  intro hf hcert K _ _ _ E _
  let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let a (k : ℕ) := (-1:ℂ)^k * LSeries (LSeries.logMul^[k] f) 2 / k.factorial
  let u (X k : ℕ) := (-1:ℂ)^k *
    (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / k.factorial
  have ha : LSeries.abscissaOfAbsConv f ≤ ((3/2 : ℝ) : EReal) := hf K E
  obtain ⟨M, hM, hR, hfin⟩ := hcert K E
  obtain ⟨b, hb0, hb⟩ := extract_moment_multiplier a u (tendsto_truncated_logarithmic_moment ha)
    M hM (fun N ↦ by
      obtain ⟨X, hX, q, hq0, hq⟩ := hfin N
      exact ⟨X, hX, q.coeff, hq0, hq⟩)
  let c (k : ℕ) := ∑ j ∈ Finset.range (k+1), b j * a (k-j)
  have hmajor {d : ℕ → ℂ} (hd : ∀ n, ‖d n‖ ≤ M n) (R : ℝ) (hR0 : 0 ≤ R) :
      Summable fun n ↦ ‖d n‖ * R^n :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 n))
      (fun n ↦ mul_le_mul_of_nonneg_right (hd n) (pow_nonneg hR0 n)) (hR R hR0)
  obtain ⟨hB, hC, hprod⟩ := coefficient_quotient_data a b c
    (hmajor (fun n ↦ (hb n).1)) (hmajor (fun n ↦ (hb n).2)) (fun _ ↦ rfl)
  apply continuation_of_entire_germ E _ _ (fun z ↦ hC z (mem_univ z))
    (fun z ↦ hB z (mem_univ z)) ((centered_series_value b).trans hb0)
    (LSeries_analyticOnNhd_three_halves ha)
  filter_upwards [Metric.ball_mem_nhds (2:ℂ) (show 0 < (1/4:ℝ) by norm_num)] with z hz
  have hs : HasSum (fun n ↦ a n * (z-2)^n) (E.LSeries z) := LSeries_logMoment_hasSum ha hz
  have hsum : Summable fun n ↦ ‖a n‖ * ‖z-2‖^n := by
    simpa only [norm_mul, norm_pow] using hs.summable.norm
  exact (hprod z hsum).trans (congrArg (_ * ·) hs.tsum_eq)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3
