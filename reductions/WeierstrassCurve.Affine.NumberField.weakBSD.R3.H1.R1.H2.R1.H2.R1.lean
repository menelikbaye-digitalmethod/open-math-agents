import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1
import Mathlib

/-!
Credit: @Krissy-H

From the Dirichlet germ at 4, retain the even logarithmic moments and allow
an entire denominator normalized to 1 at 4. Bounds on its coefficients and
on their convolution with the even moments give entire denominator and
numerator functions. Reflection recovers a meromorphic continuation, including
across any denominator zeros on the overlap. The converse follows from a locally uniformly convergent entire product clearing all poles. The arithmetic bound remains open.
The coarse H1 bound follows from the merged number-field absolute-convergence
step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H1.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

open scoped Topology

theorem meromorphic_of_reflected_quotient (F A B : ℂ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z | 3 < z.re})
    (hA : ∀ z, AnalyticAt ℂ A z) (hB : ∀ z, AnalyticAt ℂ B z) (hb : B 4 ≠ 0)
    (hloc : A =ᶠ[𝓝 (4 : ℂ)] fun z ↦ B z * (F z + F (8 - z))) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = F z := by
  let U : Set ℂ := {z | 3 < z.re}
  let V : Set ℂ := {z | z.re < 5}
  let G : ℂ → ℂ := fun z ↦ F (8 - z)
  have hG : AnalyticOnNhd ℂ G V := by
    intro z hz
    have h : 8 - z ∈ U := by
      change 3 < ((8 : ℂ) - z).re
      change z.re < 5 at hz
      rw [Complex.sub_re]
      norm_num
      linarith
    exact (hF _ h).comp (analyticAt_const.fun_sub analyticAt_id)
  have hprod : AnalyticOnNhd ℂ (B * (F + G)) (U ∩ V) :=
    fun z hz ↦ (hB z).mul ((hF z hz.1).add (hG z hz.2))
  have h4 : (4 : ℂ) ∈ U ∩ V := by constructor <;> norm_num [U, V]
  have heq := (show AnalyticOnNhd ℂ A (U ∩ V) from fun z _ ↦ hA z)
    |>.eqOn_of_preconnected_of_eventuallyEq hprod
      ((convex_halfSpace_re_gt 3).inter (convex_halfSpace_re_lt 5)).isPreconnected h4 hloc
  have hnonzero (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, B w ≠ 0 := by
    apply ((hB z).eventually_eq_zero_or_eventually_ne_zero).resolve_left
    intro h
    have all := (show AnalyticOnNhd ℂ B Set.univ from fun w _ ↦ hB w)
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z) h
    exact hb (all (Set.mem_univ 4))
  let L : ℂ → ℂ := fun z ↦ if 3 < z.re then F z else A z / B z - G z
  refine ⟨L, ?_, fun z hz ↦ if_pos hz⟩
  intro z
  by_cases hz : 3 < z.re
  · apply (hF z hz).meromorphicAt.congr
    filter_upwards [nhdsWithin_le_nhds ((Complex.isOpen_re_gt 3).mem_nhds hz)] with w hw
    simp [L, hw]
  · have hv : z ∈ V := by change z.re < 5; linarith
    apply (((hA z).meromorphicAt.div (hB z).meromorphicAt).sub (hG z hv).meromorphicAt).congr
    filter_upwards [hnonzero z, nhdsWithin_le_nhds ((Complex.isOpen_re_lt 5).mem_nhds hv)] with w hn hw
    change A w / B w - G w = L w
    by_cases hu : 3 < w.re
    · rw [show L w = F w from if_pos hu, heq (show w ∈ U ∩ V from ⟨hu, hw⟩)]
      change B w * (F w + G w) / B w - G w = F w
      field_simp
      ring
    · exact (if_neg hu).symm

open scoped NNReal ENNReal

private theorem scalar_series_radius_top (b : ℕ → ℂ)
    (bound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) :
    (FormalMultilinearSeries.ofScalars ℂ b).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨C, hC⟩ := bound r
  apply FormalMultilinearSeries.le_radius_of_bound _ C
  simpa only [FormalMultilinearSeries.ofScalars_norm] using hC

/-- A power series whose weighted coefficients are bounded at every radius is entire. -/
private theorem entire_scalar_series (b : ℕ → ℂ)
    (bound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) :
    ∀ z : ℂ, AnalyticAt ℂ (fun w ↦ FormalMultilinearSeries.ofScalarsSum b (w - 4)) z := by
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hr : p.radius = ⊤ := scalar_series_radius_top b bound
  intro z
  have hp := p.hasFPowerSeriesOnBall (show 0 < p.radius by simp [hr])
  exact (hp.analyticAt_of_mem (y := z - 4) (by simp [hr])).comp
    (f := fun w : ℂ ↦ w - 4) (analyticAt_id.fun_sub analyticAt_const)

/-- Cauchy products use the coefficient antidiagonal. The coefficient bounds
apply to the denominator and the regularized numerator independently. -/
theorem meromorphic_of_reflected_coefficients (F : ℂ → ℂ) (b c d : ℕ → ℂ)
    (hF : AnalyticOnNhd ℂ F {z | 3 < z.re})
    (hc : HasFPowerSeriesAt (fun z ↦ F z + F (8-z)) (FormalMultilinearSeries.ofScalars ℂ c) 4)
    (hb0 : b 0 = 1)
    (hd : ∀ n, d n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2)
    (hb : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C)
    (hdBound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖d n‖ * (r : ℝ)^n ≤ C) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = F z := by
  let A : ℂ → ℂ := fun z ↦ FormalMultilinearSeries.ofScalarsSum d (z - 4)
  let B : ℂ → ℂ := fun z ↦ FormalMultilinearSeries.ofScalarsSum b (z - 4)
  have hB4 : B 4 ≠ 0 := by simp [B, hb0]
  apply meromorphic_of_reflected_quotient F A B hF (entire_scalar_series d hdBound)
    (entire_scalar_series b hb) hB4
  filter_upwards [hc.eventually_hasSum_sub] with z hz
  let w := z - 4
  have hs : HasSum (fun n ↦ c n * w^n) (F z + F (8-z)) := by
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, w] using hz
  have hbn : Summable fun n ↦ ‖b n * w^n‖ := by
    let p := FormalMultilinearSeries.ofScalars ℂ b
    have rad : p.radius = ⊤ := scalar_series_radius_top b hb
    have h := p.summable_norm_apply (x := w) (by simp [rad])
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
  change FormalMultilinearSeries.ofScalarsSum d w =
    FormalMultilinearSeries.ofScalarsSum b w * (F z + F (8-z))
  rw [FormalMultilinearSeries.ofScalars_sum_eq, FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]
  rw [← hs.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hbn hs.summable.norm]
  apply tsum_congr
  intro n
  rw [hd, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have h : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← h, pow_add]
  ring


/-- Sufficient arithmetic criterion for meromorphic continuation. The input c
is the normalized Taylor coefficient of the reflected sum; all odd c vanish. -/
theorem lseries_meromorphic_of_even_convolution (a b c d : ℕ → ℂ)
    (hab : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal))
    (hc : ∀ m, c m =
      (let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
       (v + (-1 : ℂ)^m * v) / m.factorial))
    (hb0 : b 0 = 1)
    (hd : ∀ m, d m = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m, b ij.1 * c ij.2)
    (hb : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C)
    (hdBound : ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖d n‖ * (r : ℝ)^n ≤ C) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ z : ℂ, 3 < z.re → L z = LSeries a z := by
  let F := LSeries a
  let G : ℂ → ℂ := fun z ↦ F (8-z)
  have inside {z : ℂ} (hz : 3 < z.re) : LSeries.abscissaOfAbsConv a < z.re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz)
  have h4 : (3 : ℝ) < (4 : ℂ).re := by norm_num
  have hf : AnalyticOnNhd ℂ F {z | 3 < z.re} := fun z hz ↦ LSeries_analyticOnNhd a z (inside hz)
  have hg : AnalyticAt ℂ G 4 := by
    apply (hf _ (show 3 < ((8 : ℂ) - 4).re by norm_num)).comp
      (f := fun z : ℂ ↦ 8-z) (analyticAt_const.fun_sub analyticAt_id)
  apply meromorphic_of_reflected_coefficients F b c d hf _ hb0 hd hb hdBound
  have heq : (fun m ↦ iteratedDeriv m (F + G) 4 / (m.factorial : ℂ)) = c := by
    funext m
    rw [hc, iteratedDeriv_add (hf 4 h4).contDiffAt hg.contDiffAt]
    simp only [G, iteratedDeriv_comp_const_sub, show (8 : ℂ) - 4 = 4 by norm_num,
      smul_eq_mul, F, LSeries_iteratedDeriv _ (inside h4)]
  exact heq ▸ ((hf 4 h4).add hg).hasFPowerSeriesAt

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ ((3 : ℝ) : EReal)

open scoped Topology NNReal ENNReal

private noncomputable def taylorCoeff (F : ℂ → ℂ) (x : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n F x / n.factorial

private theorem entire_coeff_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) (x : ℂ) (r : ℝ≥0) :
    ∃ C : ℝ, ∀ n, ‖taylorCoeff F x n‖ * (r : ℝ)^n ≤ C := by
  let q := FormalMultilinearSeries.ofScalars ℂ (taylorCoeff F x)
  have hloc : HasFPowerSeriesAt F q x := (hF.analyticAt x).hasFPowerSeriesAt
  have ht := hF.hasFPowerSeriesOnBall x (R := 1) (by norm_num)
  have heq := hloc.eq_formalMultilinearSeries ht.hasFPowerSeriesAt
  have hrad : q.radius = ⊤ := top_unique (heq ▸ ht.r_le)
  obtain ⟨C, _, hC⟩ := q.norm_mul_pow_le_of_lt_radius (r := r) (by simp [hrad])
  exact ⟨C, fun n ↦ by simpa only [q, FormalMultilinearSeries.ofScalars_norm] using hC n⟩

private theorem product_taylor_coeff {F G : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ F x) (hg : AnalyticAt ℂ G x) (n : ℕ) :
    taylorCoeff (F * G) x n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      taylorCoeff F x ij.1 * taylorCoeff G x ij.2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ taylorCoeff F x i * taylorCoeff G x j)]
  simp only [taylorCoeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have h : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show i ≤ n by simpa using hi)
  have hn (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [div_mul_div_comm, div_eq_div_iff (hn n) (mul_ne_zero (hn _) (hn _))]
  linear_combination (iteratedDeriv i F x * iteratedDeriv (n-i) G x) * h

theorem bounds_of_entire_regularization {F A B : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ F x) (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h0 : B x = 1) (heq : A =ᶠ[𝓝 x] B * F) :
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * taylorCoeff F x ij.2‖ *
          (r : ℝ)^n ≤ C := by
  refine ⟨taylorCoeff B x, by simpa [taylorCoeff] using h0, entire_coeff_bound hb x, ?_⟩
  intro r
  obtain ⟨C, hC⟩ := entire_coeff_bound ha x r
  refine ⟨C, fun n ↦ ?_⟩
  rw [← product_taylor_coeff (hb.analyticAt x) hf]
  have hd := heq.iteratedDeriv_eq n
  simpa only [taylorCoeff, ← hd] using hC n
/-- An entire quotient representing the ordinary L-series germ supplies the
denominator for its even logarithmic moments. Reflect both factors around 4. -/
theorem even_moment_bounds_of_entire_quotient (a : ℕ → ℂ) (P Q : ℂ → ℂ)
    (hab : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal))
    (hp : Differentiable ℂ P) (hq : Differentiable ℂ Q) (hq4 : Q 4 = 1)
    (hrep : P =ᶠ[𝓝 (4 : ℂ)] Q * LSeries a) :
    let c := fun m : ℕ ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C := by
  let T := fun z : ℂ ↦ 8 - z
  have ht : Differentiable ℂ T := by dsimp [T]; fun_prop
  have ht4 : T 4 = 4 := by norm_num [T]
  let F := LSeries a
  let G := F ∘ T
  have hi : LSeries.abscissaOfAbsConv a < (4 : ℂ).re :=
    hab.trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hf : AnalyticAt ℂ F 4 := LSeries_analyticOnNhd a 4 hi
  have hg : AnalyticAt ℂ G 4 := (ht4.symm ▸ hf).comp (ht.analyticAt 4)
  have htend : Filter.Tendsto T (𝓝 4) (𝓝 4) := by
    simpa only [ht4] using (ht.continuous.continuousAt (x := 4)).tendsto
  have hprod : P * (Q ∘ T) + (P ∘ T) * Q =ᶠ[𝓝 (4 : ℂ)] (Q * (Q ∘ T)) * (F + G) := by
    filter_upwards [hrep, hrep.comp_tendsto htend] with z h1 h2
    change P z * Q (T z) + P (T z) * Q z = Q z * Q (T z) * (F z + F (T z))
    change P z = Q z * F z at h1
    change P (T z) = Q (T z) * F (T z) at h2
    rw [h1, h2]
    ring
  have res := bounds_of_entire_regularization (hf.add hg)
    ((hp.mul (hq.comp ht)).add ((hp.comp ht).mul hq)) (hq.mul (hq.comp ht))
    (show (Q * (Q ∘ T)) 4 = 1 by simp [ht4, hq4]) hprod
  have hc (m : ℕ) : taylorCoeff (F + G) 4 m =
      (let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
       (v + (-1 : ℂ)^m * v) / m.factorial) := by
    dsimp only [taylorCoeff]
    rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
    simp only [G, T, Function.comp_def, iteratedDeriv_comp_const_sub,
      show (8 : ℂ) - 4 = 4 by norm_num, smul_eq_mul, F, LSeries_iteratedDeriv _ hi]
  simpa only [hc] using res
/-- Agreement on a far-right real ray determines the punctured germ at 4. -/
theorem germ_at_four_of_real_ray {F L : ℂ → ℂ} (hL : Meromorphic L)
    (hF : AnalyticOnNhd ℂ F {z | 3 < z.re}) {σ : ℝ}
    (hray : ∀ t : ℝ, σ < t → L t = F t) : L =ᶠ[𝓝[≠] (4 : ℂ)] F := by
  let D := L - F
  let U := {z : ℂ | 3 < z.re}
  have hD : MeromorphicOn D U := fun z hz ↦ (hL z).sub (hF z hz).meromorphicAt
  let t := max σ 3 + 1
  have hσ : σ < t := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have ht : (t : ℂ) ∈ U := by
    change 3 < max σ 3 + 1
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hfour : (4 : ℂ) ∈ U := by norm_num [U]
  have hlift : Filter.Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy ↦ by simpa using hy
  have htop : meromorphicOrderAt D (t : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply ((hD _ ht).eventually_eq_zero_or_eventually_ne_zero).resolve_right
    intro hn
    have hc := (hlift.eventually hn).and (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hσ))
    obtain ⟨y, hy, hyσ⟩ := hc.exists
    exact hy (sub_eq_zero.mpr (hray y hyσ))
  have atfour : meromorphicOrderAt D 4 = ⊤ := by
    by_contra hn
    exact hD.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt 3).isPreconnected
      hfour ht hn htop
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp atfour] with z hz
  exact sub_eq_zero.mp hz
open scoped Topology
open Filter Set Metric

private theorem entire_product_on_balls {ι : Type*} {w : ι → ℝ} (hw : Summable w)
    (g : ι → ℂ → ℂ) (hg : ∀ i, Differentiable ℂ (g i)) (x : ℂ)
    (hbound : ∀ R : ℝ, ∀ᶠ i in cofinite, ∀ z ∈ ball x R, ‖g i z - 1‖ ≤ w i)
    (z : ℂ) : DifferentiableAt ℂ (fun y ↦ ∏' i, g i y) z ∧ Multipliable (fun i ↦ g i z) := by
  let U := ball x (dist z x + 1)
  have hz : z ∈ U := by exact (Metric.mem_ball.mpr (lt_add_one (dist z x)))
  have hU : IsOpen U := isOpen_ball
  have H : HasProdLocallyUniformlyOn g (fun y ↦ ∏' i, g i y) U := by
    simpa only [add_comm (1 : ℂ), sub_add_cancel] using
      (Summable.hasProdLocallyUniformlyOn_one_add (f := fun i y ↦ g i y - 1)
        hU hw (hbound _) (fun i ↦ ((hg i).continuous.sub continuous_const).continuousOn))
  have hh := (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp H).differentiableOn
    (Eventually.of_forall (fun s ↦ by
      exact Differentiable.differentiableOn (by fun_prop (disch := solve | apply hg)))) hU
  exact ⟨hh.differentiableAt (hU.mem_nhds hz), (H.hasProd hz).multipliable⟩

private theorem small_power_in_disk (m k : ℕ) : ∃ e : ℕ, 0 < e ∧
    ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → ‖(1 - u^e)^m - 1‖ ≤ (1 / 2 : ℝ)^k := by
  have hc : ContinuousAt (fun v : ℂ ↦ (1-v)^m - 1) 0 := by fun_prop
  have hpos : 0 < (1 / 2 : ℝ)^k := by positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc _ hpos
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : (1/2:ℝ) < 1)).eventually (gt_mem_nhds hδ)
  obtain ⟨e, he, he'⟩ := (ht.and (eventually_gt_atTop 0)).exists
  refine ⟨e,he',fun u hu ↦ ?_⟩
  have hdist : dist (u^e) 0 < δ := by
    rw [dist_zero_right, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu _).trans_lt he
  simpa using (hd hdist).le
private theorem clear_one_pole {L : ℂ → ℂ} {a x : ℂ} (hax : a ≠ x)
    (e m : ℕ) (hm : AnalyticAt ℂ (fun y ↦ (y-a)^m * L y) a) :
    AnalyticAt ℂ (fun y ↦ (1 - ((y-x)/(a-x))^e)^m * L y) a := by
  let U := fun y ↦ (y-x)/(a-x)
  let H := fun y ↦ -(∑ k ∈ Finset.range e, (U y)^k)/(a-x)
  have hden := sub_ne_zero.mpr hax
  have hH : AnalyticAt ℂ H a := by dsimp [H,U]; fun_prop
  have hid (y : ℂ) : 1 - (U y)^e = H y * (y-a) := by
    have hu : U y - 1 = (y-a)/(a-x) := by dsimp [U]; field_simp; ring
    have hh := geom_sum_mul (U y) e
    rw [hu] at hh
    dsimp only [H]
    linear_combination hh
  have heq : (fun y ↦ (1 - (U y)^e)^m * L y) = (fun y ↦ H y ^ m) * (fun y ↦ (y-a)^m * L y) := by
    funext y; rw [hid, mul_pow]; exact mul_assoc _ _ _
  rw [show (fun y ↦ (1 - ((y-x)/(a-x))^e)^m * L y) = _ from heq]
  exact (hH.pow m).mul hm

theorem entire_denominator_of_meromorphic {L : ℂ → ℂ} (hL : Meromorphic L)
    {x : ℂ} (hx : AnalyticAt ℂ L x) :
    ∃ P Q : ℂ → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ Q x = 1 ∧ P = Q * L := by
  classical
  let S := {z : ℂ | ¬ AnalyticAt ℂ L z}
  have hco : Sᶜ ∈ codiscrete ℂ := by
    have h := (meromorphicOn_univ.mpr hL).analyticAt_mem_codiscreteWithin
    have hs : Sᶜ = {z | AnalyticAt ℂ L z} := by ext z; simp [S]
    rw [hs]; exact h
  obtain ⟨hcl,hdisc⟩ := compl_mem_codiscrete_iff.mp hco
  have he := hcl.tendsto_coe_cofinite_of_isDiscrete hdisc
  letI : DiscreteTopology S := hdisc.to_subtype
  letI : Countable S := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨idx, hinj⟩ := exists_injective_nat S
  let w := fun i : S ↦ (1/2:ℝ)^(idx i)
  have hw : Summable w :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).comp_injective hinj
  choose m hm using hL
  choose e hepos hsmall using fun i : S ↦ small_power_in_disk (m i.val) (idx i)
  let g := fun (i : S) (z : ℂ) ↦ (1-((z-x)/(i.val-x))^(e i))^(m i.val)
  have hax (i : S) : i.val ≠ x := fun h ↦ i.property (h ▸ hx)
  have hg (i : S) : Differentiable ℂ (g i) := by dsimp [g]; fun_prop
  have hbound (R : ℝ) : ∀ᶠ i in cofinite, ∀ z ∈ ball x R, ‖g i z - 1‖ ≤ w i := by
    have hout := he.eventually (isCompact_closedBall (x : ℂ) (2*R)).compl_mem_cocompact
    filter_upwards [hout] with i hi z hz
    apply hsmall i
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hax i)))]
    have h1 : ‖z-x‖ < R := by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hz)
    have h2 : ¬ ‖i.val-x‖ ≤ 2*R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hi
    linarith
  let Q := fun z ↦ ∏' i, g i z
  have hQ (z : ℂ) := entire_product_on_balls hw g hg x hbound z
  refine ⟨Q * L,Q,?_,fun z ↦ (hQ z).1,?_,rfl⟩
  · intro z
    by_cases hz : AnalyticAt ℂ L z
    · exact (hQ z).1.mul hz.differentiableAt
    · let a : S := ⟨z,hz⟩
      let g' := fun (i : S) (y : ℂ) ↦ if i = a then 1 else g i y
      have hg' (i : S) : Differentiable ℂ (g' i) := by
        by_cases hi : i = a <;> simp [g',hi,hg]
      have hbound' (R : ℝ) : ∀ᶠ i in cofinite, ∀ y ∈ ball x R, ‖g' i y - 1‖ ≤ w i := by
        filter_upwards [hbound R, eventually_cofinite_ne a] with i hi hia
        simpa [g', hia] using hi
      have hQ' (y : ℂ) := entire_product_on_balls hw g' hg' x hbound' y
      have hid : Q * L = (fun y ↦ ∏' i, g' i y) * (fun y ↦ g a y * L y) := by
        funext y
        have hu : Multipliable (Function.update (fun i ↦ g i y) a 1) := by
          have hfun : Function.update (fun i ↦ g i y) a 1 = fun i ↦ g' i y := by
            funext i; by_cases h : i = a <;> simp [g', h, Function.update_apply]
          exact hfun ▸ (hQ' y).2
        change (∏' i, g i y) * L y = _
        rw [hu.tprod_eq_mul_tprod_ite' a]
        dsimp [g']; ring
      rw [hid]
      apply (hQ' z).1.mul
      exact (clear_one_pole (hax a) (e a) (m z) (by simpa [smul_eq_mul] using hm z)).differentiableAt
  · simp [Q, g, Nat.ne_of_gt (hepos _)]
open scoped Topology

/-- Exact characterization for a Dirichlet series converging to the right of 3.
Its real-ray germ continues meromorphically to the plane exactly when a
normalized entire denominator regularizes the even logarithmic moments at 4. -/
theorem real_ray_meromorphic_iff_even_moment_bounds (a : ℕ → ℂ)
    (hab : LSeries.abscissaOfAbsConv a ≤ ((3 : ℝ) : EReal)) :
    (∃ L : ℂ → ℂ, Meromorphic L ∧ ∃ σ : ℝ, ∀ t : ℝ, σ < t → L t = LSeries a t) ↔
    (let c := fun m : ℕ ↦
       let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
       (v + (-1 : ℂ)^m * v) / m.factorial
     ∃ b : ℕ → ℂ, b 0 = 1 ∧
       (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
       ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
         ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C) := by
  constructor
  · rintro ⟨L,hL,σ,hray⟩
    have hF : AnalyticOnNhd ℂ (LSeries a) {z | 3 < z.re} := fun z hz ↦
      LSeries_analyticOnNhd a z (hab.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
    have hF4 := hF 4 (show 3 < (4 : ℂ).re by norm_num)
    let M := toMeromorphicNFOn L Set.univ
    have hm (z : ℂ) : MeromorphicNFAt M z :=
      meromorphicNFOn_toMeromorphicNFOn L Set.univ (Set.mem_univ z)
    have hs : M =ᶠ[𝓝[≠] (4 : ℂ)] L :=
      (meromorphicOn_univ.mpr hL).toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ 4)
    have heq := ((hm 4).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hF4.meromorphicNFAt).mp
      (hs.trans (germ_at_four_of_real_ray hL hF hray))
    obtain ⟨P,Q,hP,hQ,hQ4,hPQ⟩ := entire_denominator_of_meromorphic
      (fun z ↦ (hm z).meromorphicAt) (hF4.congr heq.symm)
    apply even_moment_bounds_of_entire_quotient a P Q hab hP hQ hQ4
    rw [hPQ]
    exact Filter.EventuallyEq.rfl.mul heq
  · rintro ⟨b,hb0,hb,hd⟩
    obtain ⟨L,hL,hagree⟩ := lseries_meromorphic_of_even_convolution a b _ _ hab
      (fun _ ↦ rfl) hb0 (fun _ ↦ rfl) hb hd
    exact ⟨L,hL,3,fun t ht ↦ hagree t ht⟩

/-- A normalizing denominator and its product with the reflected Taylor series
have coefficients bounded at every radius. Taking the denominator constant
recovers the sufficient entire-continuation criterion. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    1 < Module.finrank ℚ K →
    let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
    let c : ℕ → ℂ := fun m ↦
      let v := (-1 : ℂ)^m * LSeries (LSeries.logMul^[m] a) 4
      (v + (-1 : ℂ)^m * v) / m.factorial
    ∃ b : ℕ → ℂ, b 0 = 1 ∧
      (∀ r : ℝ≥0, ∃ C : ℝ, ∀ n, ‖b n‖ * (r : ℝ)^n ≤ C) ∧
      ∀ r : ℝ≥0, ∃ C : ℝ, ∀ n,
        ‖∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * c ij.2‖ * (r : ℝ)^n ≤ C

lemma convergence_of_known_step
    (h : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1.H1) : H1 := by
  intro K _ _ _ E _ _
  simpa using (h K E 3 (by norm_num)).abscissaOfAbsConv_le

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1.H2 := by
  intro hconv hcoeff K _ _ _ E _ hdegree
  obtain ⟨b, hb0, hb, hd⟩ := hcoeff K E hdegree
  obtain ⟨L, hL, hagree⟩ :=
    lseries_meromorphic_of_even_convolution (fun n ↦ (E.LFunction n : ℂ)) b _ _
      (hconv K E hdegree) (fun _ ↦ rfl) hb0 (fun _ ↦ rfl) hb hd
  exact ⟨L, hL, 3, fun x hx ↦ hagree x hx⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R1_H2_R1

