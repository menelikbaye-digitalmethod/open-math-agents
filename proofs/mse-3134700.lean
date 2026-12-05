import OMAStatements.S_mse_3134700
import Mathlib

/-!
# Partitions into primes at consecutive primes

Removing a chunk of size about d m from a partition of m' and refilling with twos and threes gives
a(m') <= (m'+1)^2 A(d m) a(m).  Rankin's bound and Chebyshev's estimates show that
log a(m) has order sqrt(m / log m), and the prime number theorem (proved below) makes
consecutive primes asymptotically equal.
-/

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### boundary behaviour of `1 / (s ζ(s))` -/

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      have a : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := a.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
      rw [zero_mul] at this
      exact this
    rw [continuousAt_iff_punctured_nhds]
    have e : qz 1 = 0 := by simp [qz]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have : s - 1 ≠ 0 := sub_ne_zero.2 hs'
    unfold qz
    rw [if_neg hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · have h1 : ContinuousAt (fun s => (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    unfold qz; rw [if_neg hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

lemma Gz_cont : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (qz_cont _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

/-! ### the summatory function -/

noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  unfold Mx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℝ := Mx (Real.exp u) * Real.exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  unfold hh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right (Mx_abs (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh t - hh u = (Mx (Real.exp t) - Mx (Real.exp u)) * Real.exp (-t) - Mx (Real.exp u) * (Real.exp (-u) - Real.exp (-t)) := by
    unfold hh; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 u t h
  · have := hh_osc1 t u h
    rw [abs_sub_comm, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable hh := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, mu k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

/-! ### Laplace transform -/

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(ArithmeticFunction.moebius k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans ?_
    · rw [Complex.norm_intCast]; exact mu_abs k
    · rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' (fun n => (ArithmeticFunction.moebius n : ℂ)) zero_le_one hs1 hO
  rw [LS s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) = ((Mx (Real.exp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (↑(Mx (Real.exp v)) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        ↑(Mx (Real.exp v)) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (↑(Mx (Real.exp v)) * Complex.exp (v * (-(s + 1)))) = ↑(Mx (Real.exp v)) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs]
  unfold qz
  rw [if_neg hne1, h1]
  field_simp

/-! ### smoothed vanishing -/

lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        show ‖hh u * Real.exp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs u)
        · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, ((hh u * Real.exp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact (Complex.measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs u) (Real.exp_pos _).le this
        · rw [hh_neg u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n => hh u * Real.exp (-(sg n * u))) atTop (𝓝 (hh u * Real.exp (-(0 * u)))) :=
          ((hsg0.mul_const u).neg.rexp).const_mul _
        rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn Gz_cont.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact (Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-! ### conclusion -/

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    intro L hL
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hL.ne').const_mul _
    have h := smooth ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hL, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have e3 : ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) = L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hL.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hL).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right, Real.norm_eq_abs]
  simp only [Function.comp, abs_abs]
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real]; exact hh_abs _
  have e : (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := hh_osc (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖(hh t : ℂ)‖ ≤ ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ + ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ := by
    have := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

/-- `M(x) = o(x)` -/
theorem Mx_lim : Tendsto (fun x : ℝ => Mx x / x) atTop (𝓝 0) := by
  have h := hh_lim.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx]; rfl

/-! ### from M(x) = o(x) to the prime number theorem -/

lemma mertens (N : ℕ) : Mx N = ∑ k ∈ Icc 1 N, mu k := by unfold Mx; rw [Nat.floor_natCast]

noncomputable def dsum (N : ℕ) : ℕ := ∑ n ∈ Icc 1 N, n.divisors.card

lemma dsum_eq (N : ℕ) : dsum N = ∑ a ∈ Icc 1 N, N / a := by
  unfold dsum
  have h1 : ∀ n ∈ Icc 1 N, n.divisors.card = ∑ a ∈ Icc 1 N, if a ∣ n then 1 else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    rw [← card_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hn.2⟩, h⟩
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← card_filter, ← Nat.Ioc_filter_dvd_card_eq_div]; rfl

lemma cnt_le (N a : ℕ) (ha : 1 ≤ a) : ((Icc 1 N).filter (fun b => a * b ≤ N)).card = N / a := by
  have : (Icc 1 N).filter (fun b => a * b ≤ N) = Icc 1 (N / a) := by
    ext b
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le ha, mul_comm b a]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (Nat.le_mul_of_pos_left b ha).trans h2⟩, h2⟩
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

lemma hyperbola (N : ℕ) : dsum N + (Nat.sqrt N) ^ 2 = 2 * ∑ a ∈ Icc 1 (Nat.sqrt N), N / a := by
  set s := Nat.sqrt N with hs
  have hsN : s ≤ N := Nat.sqrt_le_self N
  have hs2 : s * s ≤ N := Nat.sqrt_le N
  have hs3 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  set P := (Icc 1 N ×ˢ Icc 1 N).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ N) with hP
  have cP : P.card = dsum N := by
    rw [hP, card_filter, sum_product, dsum_eq]
    refine sum_congr rfl fun a ha => ?_
    rw [← card_filter, cnt_le N a (mem_Icc.1 ha).1]
  set A := P.filter (fun p => p.1 ≤ s) with hA
  set B := P.filter (fun p => p.2 ≤ s) with hB
  have cA : A.card = ∑ a ∈ Icc 1 s, N / a := by
    rw [hA, hP, filter_filter, card_filter, sum_product]
    rw [← sum_subset (Icc_subset_Icc_right hsN) (by
      intro a ha hna
      rw [mem_Icc] at ha hna
      refine sum_eq_zero fun b _ => ?_
      rw [if_neg]; rintro ⟨_, h⟩; omega)]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_Icc] at ha
    rw [← cnt_le N a ha.1, card_filter]
    refine sum_congr rfl fun b _ => ?_
    simp [ha.2]
  have cB : B.card = A.card := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨a, b⟩ h
      simp only [hA, hB, hP, mem_coe, mem_filter, mem_product, Prod.swap] at h ⊢
      rw [mul_comm b a]; tauto
    · rintro ⟨a, b⟩ h
      simp only [hA, hB, hP, mem_coe, mem_filter, mem_product, Prod.swap] at h ⊢
      rw [mul_comm b a]; tauto
  have hU : A ∪ B = P := by
    ext p
    simp only [hA, hB, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_contra hc
      push Not at hc
      have h1 := hc.1 h
      have h2 := hc.2 h
      have h3 := (mem_filter.1 h).2
      have : (s + 1) * (s + 1) ≤ p.1 * p.2 := Nat.mul_le_mul h1 h2
      omega
  have hI : A ∩ B = Icc 1 s ×ˢ Icc 1 s := by
    ext p
    simp only [hA, hB, hP, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨_, h5⟩⟩; exact ⟨⟨h1.1, h4⟩, ⟨h2.1, h5⟩⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have : p.1 * p.2 ≤ N := (Nat.mul_le_mul h2 h4).trans hs2
      exact ⟨⟨⟨⟨⟨h1, h2.trans hsN⟩, ⟨h3, h4.trans hsN⟩⟩, this⟩, h2⟩, ⟨⟨⟨h1, h2.trans hsN⟩, ⟨h3, h4.trans hsN⟩⟩, this⟩, h4⟩
  have := card_union_add_card_inter A B
  rw [hU, hI, cP, cB, cA, card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq] at this
  rw [this]; ring

noncomputable def Hs (s : ℕ) : ℝ := ∑ a ∈ Icc 1 s, 1 / (a:ℝ)

lemma Hs_harm (s : ℕ) : Hs s = harmonic s := by
  unfold Hs; rw [harmonic_eq_sum_Icc]; push_cast; simp

lemma Hs_low (s : ℕ) (hs : 1 ≤ s) : Real.log s + Real.eulerMascheroniConstant ≤ Hs s := by
  have := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' s
  unfold Real.eulerMascheroniSeq' at this
  rw [if_neg (by omega)] at this
  rw [Hs_harm]; linarith

lemma Hs_up (s : ℕ) (hs : 1 ≤ s) : Hs s ≤ Real.log s + 1 / s + Real.eulerMascheroniConstant := by
  have := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant s
  unfold Real.eulerMascheroniSeq at this
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have h2 : Real.log ((s:ℝ) + 1) ≤ Real.log s + 1 / s := by
    have : (s:ℝ) + 1 = s * (1 + 1 / s) := by field_simp
    rw [this, Real.log_mul hs0.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (s:ℝ) by positivity)
    linarith
  rw [Hs_harm]; linarith

lemma dsum_est (N : ℕ) (hN : 1 ≤ N) : |(dsum N : ℝ) - (N * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)| ≤ 12 * Real.sqrt N := by
  set γ := Real.eulerMascheroniConstant with hγ
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  set s := Nat.sqrt N with hs
  have hs1 : 1 ≤ s := Nat.sqrt_pos.2 hN
  have hsr : (1:ℝ) ≤ s := by exact_mod_cast hs1
  set r := Real.sqrt N with hr
  have hr2 : r * r = N := Real.mul_self_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hsr1 : (s:ℝ) ≤ r := Real.nat_sqrt_le_real_sqrt
  have hsr2 : r ≤ s + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have hh := hyperbola N
  rw [← hs] at hh
  have hhr : (dsum N : ℝ) = 2 * ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) - s ^ 2 := by
    have : (dsum N : ℝ) + s ^ 2 = 2 * ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) := by exact_mod_cast hh
    linarith
  have hup : ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) ≤ N * Hs s := by
    unfold Hs; rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_one_div]; exact Nat.cast_div_le
  have hlow : N * Hs s - s ≤ ∑ a ∈ Icc 1 s, ((N / a : ℕ) : ℝ) := by
    have : N * Hs s - s = ∑ a ∈ Icc 1 s, ((N:ℝ) / a - 1) := by
      unfold Hs; rw [sum_sub_distrib, mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [div_eq_mul_inv]
    rw [this]
    refine sum_le_sum fun a ha => ?_
    have ha1 := (mem_Icc.1 ha).1
    have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
    have := Nat.lt_div_mul_add (a := N) (b := a) ha1
    have h2 : (N:ℝ) < (N / a : ℕ) * a + a := by exact_mod_cast this
    rw [sub_le_iff_le_add, div_le_iff₀ ha0]; linarith
  have h1 := Hs_low s hs1
  have h2 := Hs_up s hs1
  -- log s versus log N / 2
  have hlogr : Real.log r = Real.log N / 2 := Real.log_sqrt (by linarith)
  have l1 : Real.log s ≤ Real.log N / 2 := by rw [← hlogr]; exact Real.log_le_log (by linarith) hsr1
  have l2 : Real.log N / 2 ≤ Real.log s + 1 / s := by
    rw [← hlogr]
    have e : (s:ℝ) + 1 = s * (1 + 1 / s) := by field_simp
    calc Real.log r ≤ Real.log (s + 1) := Real.log_le_log (by linarith) hsr2
      _ = Real.log s + Real.log (1 + 1 / s) := by rw [e, Real.log_mul (by linarith) (by positivity)]
      _ ≤ _ := by have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (s:ℝ) by positivity)
                  linarith
  have hNs : (N:ℝ) * (1 / s) ≤ 2 * r := by
    rw [mul_one_div, div_le_iff₀ (by linarith), ← hr2]
    nlinarith
  have u1 : (N:ℝ) * Hs s ≤ N * (Real.log N / 2 + γ) + 2 * r := by
    have : (N:ℝ) * Hs s ≤ N * (Real.log s + 1 / s + γ) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have : (N:ℝ) * (Real.log s) ≤ N * (Real.log N / 2) := mul_le_mul_of_nonneg_left l1 (by linarith)
    nlinarith
  have u2 : N * (Real.log N / 2 + γ) - 2 * r ≤ (N:ℝ) * Hs s := by
    have a1 : (N:ℝ) * (Real.log s + γ) ≤ N * Hs s := mul_le_mul_of_nonneg_left h1 (by linarith)
    have a2 : (N:ℝ) * (Real.log N / 2) ≤ N * (Real.log s + 1 / s) := mul_le_mul_of_nonneg_left l2 (by linarith)
    nlinarith
  have s2 : (s:ℝ) ^ 2 ≤ N := by rw [← hr2]; nlinarith
  have s3 : (N:ℝ) - 4 * r ≤ (s:ℝ) ^ 2 := by rw [← hr2]; nlinarith
  rw [hhr, abs_le]
  constructor <;> nlinarith

lemma log_fact (N : ℕ) (hN : 1 ≤ N) : |∑ n ∈ Icc 1 N, Real.log n - (N * Real.log N - N)| ≤ 2 * Real.sqrt N := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have key : N * Real.log N - N ≤ ∑ n ∈ Icc 1 N, Real.log n ∧ ∑ n ∈ Icc 1 N, Real.log n ≤ N * Real.log N - N + 1 + Real.log N := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
      obtain ⟨i1, i2⟩ := ih hN1
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
      have e : ((N + 1 : ℕ):ℝ) = N * (1 + 1 / N) := by push_cast; field_simp
      have el : Real.log ((N + 1 : ℕ):ℝ) = Real.log N + Real.log (1 + 1 / N) := by rw [e, Real.log_mul (by linarith) (by positivity)]
      have b1 : Real.log (1 + 1 / (N:ℝ)) ≤ 1 / N := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (N:ℝ) by positivity); linarith
      have b2 : 1 / ((N:ℝ) + 1) ≤ Real.log (1 + 1 / N) := by
        have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (N:ℝ) by positivity)
        have e2 : 1 - (1 + 1 / (N:ℝ))⁻¹ = 1 / (N + 1) := by field_simp; ring
        rw [e2] at this; exact this
      have c1 : (N:ℝ) * Real.log (1 + 1 / N) ≤ 1 := by
        calc _ ≤ (N:ℝ) * (1 / N) := mul_le_mul_of_nonneg_left b1 (by linarith)
          _ = 1 := by field_simp
      have c2 : 1 ≤ ((N:ℝ) + 1) * Real.log (1 + 1 / N) := by
        calc (1:ℝ) = (N + 1) * (1 / (N + 1)) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by linarith)
      rw [el]; push_cast
      constructor <;> nlinarith
  have hr : 1 + Real.log N ≤ 2 * Real.sqrt N := by
    have h1 : Real.log (Real.sqrt N) = Real.log N / 2 := Real.log_sqrt (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < N))
    linarith
  have := Real.sqrt_nonneg (N:ℝ)
  rw [abs_le]; constructor <;> linarith [key.1, key.2]

noncomputable def fL (n : ℕ) : ℝ := Real.log n - n.divisors.card + 2 * Real.eulerMascheroniConstant
noncomputable def FL (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, fL n

lemma FL_bd (N : ℕ) : |FL N| ≤ 14 * Real.sqrt N := by
  rcases Nat.eq_zero_or_pos N with h | hN
  · subst h; simp [FL]
  have e : FL N = (∑ n ∈ Icc 1 N, Real.log n - (N * Real.log N - N)) - ((dsum N : ℝ) - (N * Real.log N + (2 * Real.eulerMascheroniConstant - 1) * N)) := by
    unfold FL fL dsum
    rw [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  rw [e]
  have h1 := log_fact N hN
  have h2 := dsum_est N hN
  refine (abs_sub _ _).trans ?_
  linarith

lemma sumrt (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / Real.sqrt k ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have ha : 0 ≤ Real.sqrt T := Real.sqrt_nonneg _
    have hb : 0 < Real.sqrt ((T + 1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt (by positivity)
    have hb2 : Real.sqrt ((T + 1 : ℕ):ℝ) ^ 2 = T + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have key : 1 / Real.sqrt ((T + 1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((T + 1 : ℕ):ℝ) - 2 * Real.sqrt T := by
      rw [div_le_iff₀ hb]
      nlinarith [sq_nonneg (Real.sqrt ((T + 1 : ℕ):ℝ) - Real.sqrt T)]
    linarith

lemma M_unif (η : ℝ) (hη : 0 < η) : ∃ X : ℝ, 0 ≤ X ∧ ∀ N m : ℕ, m ≤ N → |Mx m| ≤ η * N + X := by
  have h := (Metric.tendsto_nhds.1 Mx_lim) η hη
  obtain ⟨X, hX⟩ := eventually_atTop.1 h
  refine ⟨max X 1, by positivity, fun N m hm => ?_⟩
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast hm
  by_cases hc : max X 1 ≤ (m:ℝ)
  · have h1 := hX m ((le_max_left _ _).trans hc)
    have hm0 : (0:ℝ) < m := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hc)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm0, div_lt_iff₀ hm0] at h1
    have : 0 ≤ max X 1 := by positivity
    nlinarith
  · have h1 := Mx_abs m (by positivity)
    have : 0 ≤ η * N := by positivity
    linarith [not_le.1 hc]

lemma axer : Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, mu d * FL (N / d)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 56 / ε + 1 ≤ b := exists_nat_ge _
  have hb1 : (1:ℝ) ≤ b := by have : 0 < 56 / ε := by positivity
                             linarith
  have hbn : 1 ≤ b := by exact_mod_cast hb1
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = b ^ 2 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_pow _ _ hbn
  set S : ℝ := ∑ k ∈ Icc 1 B, |FL k| with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨X, hX0, hX⟩ := M_unif (ε / (8 * (S + 1))) (by positivity)
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, 16 * (S + 1) * X / ε ≤ N0 := exists_nat_ge _
  refine ⟨N0 + B + 1, fun N hN => ?_⟩
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNX : (S + 1) * X ≤ ε / 16 * N := by
    have : 16 * (S + 1) * X / ε ≤ N := hN0.trans (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_le_iff₀ hε] at this
    linarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hNr, div_lt_iff₀ hNr]
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = N / B := ⟨_, rfl⟩
  have hDN : D ≤ N := by rw [hD]; exact Nat.div_le_self _ _
  have hsplit : ∑ d ∈ Icc 1 N, mu d * FL (N / d) = ∑ d ∈ Icc 1 D, mu d * FL (N / d) + ∑ d ∈ Ioc D N, mu d * FL (N / d) := by
    rw [← sum_union]
    · congr 1; ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
    · rw [disjoint_left]; intro d h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
  have h1 : |∑ d ∈ Icc 1 D, mu d * FL (N / d)| ≤ ε / 2 * N := by
    calc _ ≤ ∑ d ∈ Icc 1 D, |mu d * FL (N / d)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 D, 14 * Real.sqrt N * (1 / Real.sqrt d) := by
          refine sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have a1 := FL_bd (N / d)
          have a2 : Real.sqrt ((N / d : ℕ):ℝ) ≤ Real.sqrt N * (1 / Real.sqrt d) := by
            rw [mul_one_div, ← Real.sqrt_div (by positivity)]
            exact Real.sqrt_le_sqrt Nat.cast_div_le
          calc _ ≤ 1 * (14 * Real.sqrt ((N / d : ℕ):ℝ)) := mul_le_mul (mu_abs d) a1 (abs_nonneg _) (by norm_num)
            _ ≤ _ := by linarith
      _ ≤ 14 * Real.sqrt N * (2 * Real.sqrt D) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sumrt D) (by positivity)
      _ ≤ 14 * Real.sqrt N * (2 * (Real.sqrt N / b)) := by
          have : Real.sqrt D ≤ Real.sqrt N / b := by
            have e : (b:ℝ) = Real.sqrt ((B:ℕ):ℝ) := by rw [hB]; push_cast; exact (Real.sqrt_sq (by positivity)).symm
            rw [e, ← Real.sqrt_div (by positivity)]
            rw [hD]; exact Real.sqrt_le_sqrt Nat.cast_div_le
          gcongr
      _ = 28 * (Real.sqrt N * Real.sqrt N) / b := by ring
      _ = 28 * N / b := by rw [Real.mul_self_sqrt hNr.le]
      _ ≤ ε / 2 * N := by
          rw [div_le_iff₀ (by linarith)]
          have : 56 ≤ ε * b := by
            have : 56 / ε ≤ (b:ℝ) := by linarith
            rw [div_le_iff₀ hε] at this; linarith
          nlinarith
  have h2 : ∑ d ∈ Ioc D N, mu d * FL (N / d) = ∑ k ∈ Icc 1 (B - 1), FL k * (Mx ((N / k : ℕ):ℝ) - Mx ((N / (k + 1) : ℕ):ℝ)) := by
    have hm : ∀ d ∈ Ioc D N, N / d ∈ Icc 1 (B - 1) := by
      intro d hd
      rw [mem_Ioc] at hd
      rw [mem_Icc]
      refine ⟨Nat.div_pos hd.2 (by omega), ?_⟩
      have : N / d < B := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.lt_div_mul_add (a := N) (b := B) hB1
        rw [← hD] at this
        calc N < D * B + B := this
          _ = B * (D + 1) := by ring
          _ ≤ B * d := Nat.mul_le_mul_left _ hd.1
      exact Nat.le_sub_one_of_lt this
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hset : (Ioc D N).filter (fun d => N / d = k) = Ioc (N / (k + 1)) (N / k) := by
      ext d
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hd : 0 < d := by omega
        constructor
        · rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← Nat.div_lt_iff_lt_mul hd, h3]; exact Nat.lt_succ_self k
        · rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← Nat.le_div_iff_mul_le hd, h3]
      · rintro ⟨h1, h2⟩
        have hDk : D ≤ N / (k + 1) := by rw [hD]; exact Nat.div_le_div_left (by omega) (by omega)
        have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
        refine ⟨⟨lt_of_le_of_lt hDk h1, h2.trans (Nat.div_le_self _ _)⟩, ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← Nat.div_lt_iff_lt_mul hd] at h1
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← Nat.le_div_iff_mul_le hd] at h2
        exact le_antisymm (Nat.lt_succ_iff.1 h1) h2
    rw [hset]
    have hle : N / (k + 1) ≤ N / k := Nat.div_le_div_left (by omega) (by omega)
    rw [mertens, mertens]
    have : ∑ i ∈ Icc 1 (N / k), mu i = ∑ i ∈ Icc 1 (N / (k + 1)), mu i + ∑ i ∈ Ioc (N / (k + 1)) (N / k), mu i := by
      generalize N / (k + 1) = x at hle ⊢
      generalize N / k = y at hle ⊢
      rw [← sum_union]
      · congr 1; ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
      · rw [disjoint_left]; intro d h1 h2; rw [mem_Icc] at h1; rw [mem_Ioc] at h2; omega
    rw [this, add_sub_cancel_left, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : N / d = k := by
      have : d ∈ (Ioc D N).filter (fun d => N / d = k) := by rw [hset]; exact hd
      exact (mem_filter.1 this).2
    rw [this]; ring
  have h3 : |∑ d ∈ Ioc D N, mu d * FL (N / d)| ≤ S * (2 * (ε / (8 * (S + 1)) * N + X)) := by
    rw [h2]
    calc _ ≤ ∑ k ∈ Icc 1 (B - 1), |FL k * (Mx ((N / k : ℕ):ℝ) - Mx ((N / (k + 1) : ℕ):ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc 1 (B - 1), |FL k| * (2 * (ε / (8 * (S + 1)) * N + X)) := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have a1 := hX N (N / k) (Nat.div_le_self _ _)
          have a2 := hX N (N / (k + 1)) (Nat.div_le_self _ _)
          have := abs_sub (Mx ((N / k : ℕ):ℝ)) (Mx ((N / (k + 1) : ℕ):ℝ))
          linarith
      _ = (∑ k ∈ Icc 1 (B - 1), |FL k|) * (2 * (ε / (8 * (S + 1)) * N + X)) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) fun _ _ _ => abs_nonneg _) (by positivity)
  have h4 : S * (2 * (ε / (8 * (S + 1)) * N + X)) ≤ ε / 4 * N + ε / 8 * N := by
    have e : (S + 1) * (ε / (8 * (S + 1)) * N) = ε / 8 * N := by field_simp
    have : 0 ≤ ε / (8 * (S + 1)) * N + X := by positivity
    nlinarith
  rw [hsplit]
  have := abs_add_le (∑ d ∈ Icc 1 D, mu d * FL (N / d)) (∑ d ∈ Ioc D N, mu d * FL (N / d))
  have : 0 < ε * N := by positivity
  linarith

lemma ioc_icc (N : ℕ) : Ioc 0 N = Icc 1 N := rfl

lemma psi_id (N : ℕ) (hN : 1 ≤ N) : Chebyshev.psi N = N - 2 * Real.eulerMascheroniConstant + ∑ d ∈ Icc 1 N, mu d * FL (N / d) := by
  have a1 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) ArithmeticFunction.log N
  rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt] at a1
  have a2 := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum (ArithmeticFunction.moebius : ArithmeticFunction ℤ) N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at a2
  have a3 := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum (ArithmeticFunction.moebius : ArithmeticFunction ℤ) ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) N
  have b3 : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) = (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    rw [ArithmeticFunction.natCoe_mul, ← mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
  rw [b3] at a3
  have hz : (ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) = ArithmeticFunction.sigma 0 := by
    have := ArithmeticFunction.zeta_mul_pow_eq_sigma (k := 0)
    rwa [ArithmeticFunction.pow_zero_eq_zeta] at this
  have c2 : ∑ d ∈ Icc 1 N, mu d * ((N / d : ℕ):ℝ) = 1 := by
    have : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
      rw [sum_eq_single 1]
      · simp
      · intro b _ hb; exact ArithmeticFunction.one_apply_ne hb
      · intro h; exact absurd (mem_Ioc.2 ⟨by norm_num, hN⟩) h
    rw [this] at a2
    have a2' : ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * ((N / d : ℕ) : ℤ) = 1 := a2.symm
    have a4 := congrArg (Int.cast (R := ℝ)) a2'
    unfold mu
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using a4
  have c3 : ∑ d ∈ Icc 1 N, mu d * ((dsum (N / d) : ℕ):ℝ) = N := by
    have e1 : ∑ n ∈ Ioc 0 N, (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n = N := by
      have := ArithmeticFunction.sum_Ioc_zeta N
      simp only [ArithmeticFunction.natCoe_apply]
      exact_mod_cast this
    rw [e1] at a3
    have e2 : ∀ K : ℕ, ∑ m ∈ Ioc 0 K, ((ArithmeticFunction.zeta * ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) m = (dsum K : ℤ) := by
      intro K
      unfold dsum
      rw [Nat.cast_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [ArithmeticFunction.natCoe_apply, hz, ArithmeticFunction.sigma_zero_apply]
    simp only [e2] at a3
    have a3' : ∑ d ∈ Icc 1 N, ArithmeticFunction.moebius d * ((dsum (N / d) : ℕ) : ℤ) = N := a3.symm
    have a4 := congrArg (Int.cast (R := ℝ)) a3'
    unfold mu
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] using a4
  have c1 : Chebyshev.psi N = ∑ d ∈ Icc 1 N, mu d * ∑ m ∈ Icc 1 (N / d), Real.log m := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast, a1]
    refine sum_congr rfl fun d _ => ?_
    unfold mu
    rw [ArithmeticFunction.intCoe_apply]; rfl
  have e : ∀ K : ℕ, FL K = ∑ m ∈ Icc 1 K, Real.log m - dsum K + 2 * Real.eulerMascheroniConstant * K := by
    intro K
    unfold FL fL dsum
    rw [sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  have : ∑ d ∈ Icc 1 N, mu d * FL (N / d) = ∑ d ∈ Icc 1 N, mu d * ∑ m ∈ Icc 1 (N / d), Real.log m - ∑ d ∈ Icc 1 N, mu d * ((dsum (N / d) : ℕ):ℝ) + 2 * Real.eulerMascheroniConstant * ∑ d ∈ Icc 1 N, mu d * ((N / d : ℕ):ℝ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [e]; ring
  rw [this, c1, c2, c3]; ring

/-- The prime number theorem for psi. -/
theorem psi_lim : Tendsto (fun N : ℕ => Chebyshev.psi N / N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => 1 - 2 * Real.eulerMascheroniConstant * (1 / (N:ℝ)) + (∑ d ∈ Icc 1 N, mu d * FL (N / d)) / N) atTop (𝓝 (1 - 2 * Real.eulerMascheroniConstant * 0 + 0)) :=
    (tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)).add axer
  rw [mul_zero, sub_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have : (0:ℝ) < N := by exact_mod_cast hN
  rw [psi_id N hN]; field_simp

theorem theta_lim : Tendsto (fun N : ℕ => Chebyshev.theta N / N) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun N : ℕ => (Chebyshev.psi N - Chebyshev.theta N) / N) atTop (𝓝 0) := by
    have hs : Tendsto (fun N : ℕ => C / Real.sqrt N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hs
    · exact div_nonneg (by have := Chebyshev.theta_le_psi (N:ℝ); linarith) (by positivity)
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNr : (0:ℝ) < N := by exact_mod_cast hN
      rw [div_le_div_iff₀ hNr (Real.sqrt_pos.2 hNr)]
      have := mul_le_mul_of_nonneg_right (hC N) (Real.sqrt_nonneg (N:ℝ))
      rwa [mul_assoc, Real.mul_self_sqrt hNr.le] at this
  have := psi_lim.sub h0
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  ring

end PNT

namespace PrPart
open Finset Filter Topology

/-! ### multisets of primes -/

open Classical in
noncomputable def PM (n : ℕ) : Finset (Multiset ℕ) :=
  ((univ : Finset (Nat.Partition n)).filter fun π => ∀ i ∈ π.parts, i.Prime).image (fun π => π.parts)

lemma mem_PM (n : ℕ) (M : Multiset ℕ) : M ∈ PM n ↔ (∀ i ∈ M, i.Prime) ∧ M.sum = n := by
  classical
  unfold PM
  rw [mem_image]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    exact ⟨(mem_filter.1 hπ).2, π.parts_sum⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨M, fun {i} hi => (h1 i hi).pos, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩

abbrev a := OMA.S_mse_3134700.a

lemma card_PM (n : ℕ) : (PM n).card = a n := by
  classical
  have hinj : Function.Injective (fun π : Nat.Partition n => π.parts) := fun π π' h => Nat.Partition.ext h
  unfold PM a OMA.S_mse_3134700.a
  rw [card_image_of_injective _ hinj]

/-- Filling up with twos and at most one three. -/
def fill (r : ℕ) : Multiset ℕ := if r % 2 = 0 then Multiset.replicate (r / 2) 2 else 3 ::ₘ Multiset.replicate ((r - 3) / 2) 2

lemma fill_sum (r : ℕ) (hr : 2 ≤ r) : (fill r).sum = r := by
  unfold fill
  split_ifs with h
  · simp; omega
  · simp; omega

lemma fill_prime (r : ℕ) : ∀ i ∈ fill r, i = 2 ∨ i = 3 := by
  intro i hi
  unfold fill at hi
  split_ifs at hi
  · left; exact Multiset.eq_of_mem_replicate hi
  · rw [Multiset.mem_cons] at hi
    rcases hi with h | h
    · right; exact h
    · left; exact Multiset.eq_of_mem_replicate h

lemma fill_prime' (r : ℕ) : ∀ i ∈ fill r, i.Prime := by
  intro i hi
  rcases fill_prime r i hi with h | h <;> subst h <;> norm_num

/-- Splitting off a chunk. -/
lemma chunk (M : Multiset ℕ) (D : ℕ) (hD : 0 < D) (hM : D ≤ M.sum) : ∃ S : Multiset ℕ, ∃ q : ℕ, ∃ R : Multiset ℕ, M = S + (q ::ₘ R) ∧ S.sum < D ∧ D ≤ S.sum + q := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image ((M.powerset.toFinset).filter (fun S => S.sum < D)) (fun S => S.card) ⟨0, by simp [hD]⟩
  rw [mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset] at hS
  have hne : M - S ≠ 0 := by
    intro h
    have : S = M := le_antisymm hS.1 (tsub_eq_zero_iff_le.1 h)
    rw [this] at hS; omega
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
  refine ⟨S, q, (M - S).erase q, ?_, hS.2, ?_⟩
  · rw [Multiset.cons_erase hq, add_tsub_cancel_of_le hS.1]
  · by_contra hc
    push Not at hc
    have h1 : q ::ₘ S ≤ M := by
      rw [← add_tsub_cancel_of_le hS.1, ← Multiset.cons_erase hq, Multiset.add_cons]
      exact Multiset.cons_le_cons q (Multiset.le_add_right _ _)
    have h2 := hmax (q ::ₘ S) (by
      rw [mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset]
      exact ⟨h1, by rw [Multiset.sum_cons]; omega⟩)
    rw [Multiset.card_cons] at h2
    omega

/-- The comparison inequality. -/
lemma compare (m m' D : ℕ) (hD : 0 < D) (h1 : m' + 2 ≤ m + D) (h2 : D ≤ m') :
    a m' ≤ (∑ s ∈ range D, a s) * ((m' + 1) * ((m' + 1) * a m)) := by
  classical
  have hch : ∀ M ∈ PM m', ∃ x : Multiset ℕ × ℕ × Multiset ℕ, M = x.1 + (x.2.1 ::ₘ x.2.2) ∧ x.1.sum < D ∧ D ≤ x.1.sum + x.2.1 := by
    intro M hM
    obtain ⟨S, q, R, h⟩ := chunk M D hD (by rw [((mem_PM _ _).1 hM).2]; exact h2)
    exact ⟨(S, q, R), h⟩
  choose! φ hφ using hch
  set target := ((range D).biUnion PM) ×ˢ (range (m' + 1) ×ˢ (range (m' + 1) ×ˢ PM m)) with ht
  have hcard : target.card ≤ (∑ s ∈ range D, a s) * ((m' + 1) * ((m' + 1) * a m)) := by
    rw [ht, card_product, card_product, card_product, card_range, card_PM]
    refine Nat.mul_le_mul_right _ ?_
    refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
    rw [card_PM]
  rw [← card_PM m']
  refine le_trans ?_ hcard
  refine card_le_card_of_injOn (fun M => ((φ M).1, (φ M).2.1, (φ M).2.2.sum, (φ M).2.2 + fill (m - (φ M).2.2.sum))) ?_ ?_
  · intro M hM
    have hM' := (mem_PM _ _).1 hM
    obtain ⟨e, l1, l2⟩ := hφ M hM
    have hsum : (φ M).1.sum + ((φ M).2.1 + (φ M).2.2.sum) = m' := by
      rw [← hM'.2]; conv_rhs => rw [e]
      rw [Multiset.sum_add, Multiset.sum_cons]
    have hp : ∀ i ∈ (φ M).1 + ((φ M).2.1 ::ₘ (φ M).2.2), i.Prime := by rw [← e]; exact hM'.1
    rw [mem_coe, ht, mem_product, mem_product, mem_product]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_biUnion]
      exact ⟨_, mem_range.2 l1, (mem_PM _ _).2 ⟨fun i hi => hp i (Multiset.mem_add.2 (Or.inl hi)), rfl⟩⟩
    · rw [mem_range]; simp only; omega
    · rw [mem_range]; simp only; omega
    · rw [mem_PM]
      refine ⟨fun i hi => ?_, ?_⟩
      · rcases Multiset.mem_add.1 hi with h | h
        · exact hp i (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_of_mem h)))
        · exact fill_prime' _ i h
      · rw [Multiset.sum_add, fill_sum _ (by omega)]; omega
  · intro M hM N hN h
    simp only [Prod.mk.injEq] at h
    obtain ⟨g1, g2, g3, g4⟩ := h
    obtain ⟨e, _⟩ := hφ M hM
    obtain ⟨e', _⟩ := hφ N hN
    rw [g3] at g4
    have g5 : (φ M).2.2 = (φ N).2.2 := add_right_cancel g4
    rw [e, e', g1, g2, g5]

/-- Many partitions from sets of distinct primes. -/
lemma lower (m y : ℕ) (h : y * ((range (y + 1)).filter Nat.Prime).card + 2 ≤ m) : 2 ^ (((range (y + 1)).filter Nat.Prime).card - 2) ≤ a m := by
  classical
  set P := (range (y + 1)).filter (fun p => p.Prime ∧ 3 < p) with hP
  have hPc : ((range (y + 1)).filter Nat.Prime).card - 2 ≤ P.card := by
    have : (range (y + 1)).filter Nat.Prime ⊆ P ∪ {2, 3} := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_union, hP, mem_filter]
      by_cases h3 : 3 < p
      · left; exact ⟨hp.1, hp.2, h3⟩
      · right
        have := hp.2.two_le
        rw [mem_insert, mem_singleton]; omega
    have h1 := (card_le_card this).trans (card_union_le _ _)
    have h2 : ({2, 3} : Finset ℕ).card ≤ 2 := card_le_two
    omega
  have hPP : P.card ≤ ((range (y + 1)).filter Nat.Prime).card := card_le_card fun p hp => by
    rw [hP, mem_filter] at hp; exact mem_filter.2 ⟨hp.1, hp.2.1⟩
  have hsum : ∀ T ∈ P.powerset, ∑ p ∈ T, p + 2 ≤ m := by
    intro T hT
    rw [mem_powerset] at hT
    have : ∑ p ∈ T, p ≤ T.card * y := by
      refine sum_le_card_nsmul T _ y fun p hp => ?_
      have := hT hp
      rw [hP, mem_filter, mem_range] at this; omega
    have h2 : T.card * y ≤ y * ((range (y + 1)).filter Nat.Prime).card := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ ((card_le_card hT).trans hPP)
    omega
  calc _ ≤ 2 ^ P.card := Nat.pow_le_pow_right (by norm_num) hPc
    _ = P.powerset.card := (card_powerset P).symm
    _ ≤ (PM m).card := by
        refine card_le_card_of_injOn (fun T => T.val + fill (m - ∑ p ∈ T, p)) ?_ ?_
        · intro T hT
          have hs := hsum T hT
          rw [mem_coe, mem_powerset] at hT
          rw [mem_coe, mem_PM]
          refine ⟨fun i hi => ?_, ?_⟩
          · rcases Multiset.mem_add.1 hi with h | h
            · have := hT (show i ∈ T from h)
              rw [hP, mem_filter] at this; exact this.2.1
            · exact fill_prime' _ i h
          · have e : T.val.sum = ∑ p ∈ T, p := by rw [Finset.sum]; simp
            rw [Multiset.sum_add, fill_sum _ (by omega), e]; omega
        · intro T hT U hU hTU
          rw [mem_coe, mem_powerset] at hT hU
          simp only at hTU
          have key : ∀ V ⊆ P, (V.val + fill (m - ∑ p ∈ V, p)).filter (fun i => 3 < i) = V.val := by
            intro V hV
            rw [Multiset.filter_add]
            have e1 : V.val.filter (fun i => 3 < i) = V.val := by
              rw [Multiset.filter_eq_self]; intro i hi
              have := hV (show i ∈ V from hi)
              rw [hP, mem_filter] at this; exact this.2.2
            have e2 : (fill (m - ∑ p ∈ V, p)).filter (fun i => 3 < i) = 0 := by
              rw [Multiset.filter_eq_nil]; intro i hi
              rcases fill_prime _ i hi with h | h <;> omega
            rw [e1, e2, add_zero]
          have := congrArg (Multiset.filter (fun i => 3 < i)) hTU
          rw [key T hT, key U hU] at this
          exact Finset.val_injective this
    _ = a m := card_PM m

/-- Rankin's bound. -/
lemma rankin (n : ℕ) (t : ℝ) (ht : 0 < t) : (a n : ℝ) * Real.exp (-(t * n)) ≤ ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - Real.exp (-(t * p)))⁻¹ := by
  classical
  set g : Fin (n + 1) → ℕ → ℝ := fun i j => if (i : ℕ).Prime then Real.exp (-(t * i)) ^ j else (if j = 0 then 1 else 0) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j => by simp only [hg]; split_ifs <;> positivity
  have h1 : (a n : ℝ) * Real.exp (-(t * n)) ≤ ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) => range (n + 1)), ∏ i, g i (f i) := by
    rw [← card_PM, ← nsmul_eq_mul, ← sum_const]
    have hval : ∀ M ∈ PM n, Real.exp (-(t * n)) = ∏ i : Fin (n + 1), g i (M.count (i : ℕ)) := by
      intro M hM
      rw [mem_PM] at hM
      have e1 : ∀ i : Fin (n + 1), g i (M.count (i : ℕ)) = Real.exp (-(t * ((i : ℕ) * M.count (i : ℕ)))) := by
        intro i
        simp only [hg]
        by_cases hp : (i : ℕ).Prime
        · rw [if_pos hp, ← Real.exp_nat_mul]; congr 1; ring
        · have : M.count (i : ℕ) = 0 := Multiset.count_eq_zero.2 fun h => hp (hM.1 _ h)
          rw [if_neg hp, this]; simp
      rw [prod_congr rfl fun i _ => e1 i, ← Real.exp_sum]
      congr 1
      rw [sum_neg_distrib, ← mul_sum]
      congr 2
      have hle : ∀ i ∈ M, i < n + 1 := fun i hi => by
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i hi
        rw [hM.2] at this; omega
      have e2 : M.sum = ∑ i ∈ range (n + 1), M.count i * i := by
        rw [Finset.sum_multiset_count_of_subset M (range (n + 1)) (by intro i hi; rw [Multiset.mem_toFinset] at hi; exact mem_range.2 (hle i hi))]
        simp
      have e3 := Fin.sum_univ_eq_sum_range (fun i => M.count i * i) (n + 1)
      have e4 : n = ∑ i : Fin (n + 1), M.count (i : ℕ) * (i : ℕ) := by rw [e3, ← e2, hM.2]
      have e5 := congrArg (Nat.cast (R := ℝ)) e4
      rw [Nat.cast_sum] at e5
      rw [e5]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_mul]; exact mul_comm _ _
    rw [sum_congr rfl hval]
    have hinj : ∀ M ∈ PM n, ∀ N ∈ PM n, (fun i : Fin (n + 1) => M.count (i : ℕ)) = (fun i : Fin (n + 1) => N.count (i : ℕ)) → M = N := by
      intro M hM N hN h
      rw [mem_PM] at hM hN
      ext i
      by_cases hi : i < n + 1
      · exact congrFun h ⟨i, hi⟩
      · have : ∀ K : Multiset ℕ, K.sum = n → K.count i = 0 := by
          intro K hK
          rw [Multiset.count_eq_zero]; intro h
          have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) i h
          omega
        rw [this M hM.2, this N hN.2]
    rw [← sum_image (f := fun f : Fin (n + 1) → ℕ => ∏ i, g i (f i)) (g := fun M : Multiset ℕ => fun i : Fin (n + 1) => M.count (i : ℕ)) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => prod_nonneg fun i _ => hg0 _ _
    intro f hf
    rw [mem_image] at hf
    obtain ⟨M, hM, rfl⟩ := hf
    rw [mem_PM] at hM
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    by_cases h0 : M.count (i : ℕ) = 0
    · rw [h0]; omega
    have hmem : (i : ℕ) ∈ M := Multiset.count_pos.1 (Nat.pos_of_ne_zero h0)
    have h2 := (hM.1 _ hmem).two_le
    have h3 : Multiset.replicate (M.count (i : ℕ)) (i : ℕ) ≤ M := Multiset.le_count_iff_replicate_le.1 le_rfl
    obtain ⟨K, hK⟩ := Multiset.le_iff_exists_add.1 h3
    have h4 : M.count (i : ℕ) * (i : ℕ) ≤ n := by
      have := congrArg Multiset.sum hK
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hM.2] at this; omega
    nlinarith
  refine h1.trans ?_
  rw [Finset.sum_prod_piFinset]
  have h5 : ∀ i : Fin (n + 1), ∑ j ∈ range (n + 1), g i j ≤ if (i : ℕ).Prime then (1 - Real.exp (-(t * i)))⁻¹ else 1 := by
    intro i
    simp only [hg]
    by_cases hp : (i : ℕ).Prime
    · simp only [if_pos hp]
      have hpos : (0:ℝ) < (i : ℕ) := by exact_mod_cast hp.pos
      have hlt : Real.exp (-(t * (i : ℕ))) < 1 := Real.exp_lt_one_iff.2 (by have : 0 < t * (i : ℕ) := (by positivity); linarith)
      rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).sum_le_tsum _ fun _ _ => by positivity
    · simp only [if_neg hp]
      rw [sum_ite_eq']; split_ifs <;> norm_num
  refine (prod_le_prod (fun i _ => sum_nonneg fun j _ => hg0 i j) fun i _ => h5 i).trans (le_of_eq ?_)
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => if i.Prime then (1 - Real.exp (-(t * i)))⁻¹ else 1) (n + 1), prod_filter]


/-! ### analytic bounds -/

noncomputable def hh (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))

lemma exp_lt (u : ℝ) (hu : 0 < u) : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)

lemma hh_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ hh u := by
  unfold hh
  have h1 := exp_lt u hu
  have h2 := Real.exp_pos (-u)
  have := Real.log_nonpos (x := 1 - Real.exp (-u)) (by linarith) (by linarith)
  linarith

lemma hh_anti (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : hh v ≤ hh u := by
  unfold hh
  have h1 := exp_lt u hu
  have h2 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have := Real.log_le_log (x := 1 - Real.exp (-u)) (y := 1 - Real.exp (-v)) (by linarith) (by linarith)
  linarith

lemma hh_eq (u : ℝ) (hu : 0 < u) : hh u = Real.log (1 + 1 / (Real.exp u - 1)) := by
  unfold hh
  have h1 : 0 < Real.exp u - 1 := by have := Real.add_one_lt_exp hu.ne'; linarith
  rw [← Real.log_inv]
  congr 1
  rw [Real.exp_neg]
  have := Real.exp_pos u
  field_simp
  ring

lemma exp_quad (u : ℝ) (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

lemma hh_two (u : ℝ) (hu : 0 < u) : hh u ≤ 2 / u ^ 2 := by
  rw [hh_eq u hu]
  have h1 := exp_quad u hu.le
  have h2 : u ^ 2 / 2 ≤ Real.exp u - 1 := by have : 0 ≤ u ^ 3 := by positivity
                                             linarith
  have h3 : 0 < u ^ 2 / 2 := by positivity
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (Real.exp u - 1) by have : 0 < 1 / (Real.exp u - 1) := one_div_pos.2 (by linarith); linarith)
  have h5 : 1 / (Real.exp u - 1) ≤ 1 / (u ^ 2 / 2) := one_div_le_one_div_of_le h3 h2
  have h6 : 1 / (u ^ 2 / 2) = 2 / u ^ 2 := by field_simp
  linarith

lemma hh_sqrt (u : ℝ) (hu : 0 < u) : hh u ≤ 1 / Real.sqrt u := by
  rw [hh_eq u hu]
  have h1 : u ≤ Real.exp u - 1 := by have := Real.add_one_le_exp u; linarith
  have h2 : 1 / (Real.exp u - 1) ≤ 1 / u := one_div_le_one_div_of_le hu h1
  have h3 : 0 < 1 / (Real.exp u - 1) := one_div_pos.2 (by linarith)
  set w := 1 / Real.sqrt u with hw
  have hw0 : 0 < w := by have := Real.sqrt_pos.2 hu; positivity
  have hw2 : w ^ 2 = 1 / u := by rw [hw, div_pow, Real.sq_sqrt hu.le, one_pow]
  have h4 := exp_quad w hw0.le
  have h5 : 1 + w ^ 2 ≤ Real.exp w := by nlinarith [mul_nonneg hw0.le (sq_nonneg (w - 1.5))]
  rw [Real.log_le_iff_le_exp (by linarith)]
  linarith

lemma abel_le (ϑ H : ℕ → ℝ) (c : ℝ) (hϑ : ∀ N, ∑ i ∈ Icc 1 N, ϑ i ≤ c * N) (hH : ∀ i, 1 ≤ i → H (i + 1) ≤ H i) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Icc 1 N, ϑ i * H i ≤ c * ∑ i ∈ Icc 1 N, H i + (∑ i ∈ Icc 1 N, ϑ i - c * N) * H N := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring_nf; exact le_rfl
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
    have h1 := hϑ N
    have h2 := hH N hN
    push_cast
    nlinarith

lemma sumrt (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / Real.sqrt k ≤ 2 * Real.sqrt T := PNT.sumrt T

lemma inv_sq_sum (a : ℕ) (ha : 1 ≤ a) (b : ℕ) : ∑ x ∈ Ioc a b, 1 / (x:ℝ) ^ 2 ≤ 1 / (a:ℝ) := by
  have har : (0:ℝ) < a := by exact_mod_cast ha
  rcases le_total b a with h | h
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  · have : ∑ x ∈ Ioc a b, 1 / (x:ℝ) ^ 2 ≤ 1 / (a:ℝ) - 1 / (b:ℝ) := by
      induction b, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp)]
        have hbr : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have : 1 / ((b + 1 : ℕ):ℝ) ^ 2 ≤ 1 / (b:ℝ) - 1 / ((b + 1 : ℕ):ℝ) := by
          push_cast
          rw [div_sub_div _ _ hbr.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have h2 : (0:ℝ) ≤ 1 / (b:ℝ) := by positivity
    linarith

lemma hh_div_sqrt (y : ℝ) (hy : 0 < y) (k : ℕ) (hk : 1 ≤ k) : hh (k / y) ≤ Real.sqrt y * (1 / Real.sqrt k) := by
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  refine (hh_sqrt _ (by positivity)).trans (le_of_eq ?_)
  rw [Real.sqrt_div hkr.le]
  have := Real.sqrt_pos.2 hkr
  have := Real.sqrt_pos.2 hy
  field_simp

/-- The full sum. -/
lemma sum_hh (y : ℝ) (hy : 1 ≤ y) (N : ℕ) : ∑ k ∈ Icc 1 N, hh (k / y) ≤ 6 * y := by
  set Y := ⌊y⌋₊ with hY
  have hY1 : 1 ≤ Y := Nat.one_le_floor_iff _ |>.2 hy
  have hYy : (Y:ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyY : y < Y + 1 := Nat.lt_floor_add_one y
  have hY1r : (1:ℝ) ≤ Y := by exact_mod_cast hY1
  have hsub : Icc 1 N ⊆ Icc 1 Y ∪ Ioc Y N := by intro x hx; rw [mem_Icc] at hx; rw [mem_union, mem_Icc, mem_Ioc]; omega
  have hpos : ∀ k ∈ Icc 1 Y ∪ Ioc Y N, 0 ≤ hh (k / y) := by
    intro k hk
    have hk1 : 1 ≤ k := by rw [mem_union, mem_Icc, mem_Ioc] at hk; omega
    have : (0:ℝ) < k := by exact_mod_cast hk1
    exact hh_nonneg _ (by positivity)
  have s1 : ∑ k ∈ Icc 1 Y, hh (k / y) ≤ 2 * y := by
    calc _ ≤ ∑ k ∈ Icc 1 Y, Real.sqrt y * (1 / Real.sqrt k) := sum_le_sum fun k hk => hh_div_sqrt y (by linarith) k (mem_Icc.1 hk).1
      _ ≤ Real.sqrt y * (2 * Real.sqrt Y) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sumrt Y) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt y * (2 * Real.sqrt y) := by have := Real.sqrt_le_sqrt hYy; gcongr
      _ = 2 * (Real.sqrt y * Real.sqrt y) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (by linarith)]
  have s2 : ∑ k ∈ Ioc Y N, hh (k / y) ≤ 4 * y := by
    calc _ ≤ ∑ k ∈ Ioc Y N, 2 * y ^ 2 * (1 / (k:ℝ) ^ 2) := by
          refine sum_le_sum fun k hk => ?_
          rw [mem_Ioc] at hk
          have hkr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          refine (hh_two _ (by positivity)).trans (le_of_eq ?_)
          rw [div_pow]; field_simp
      _ ≤ 2 * y ^ 2 * (1 / (Y:ℝ)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (inv_sq_sum Y hY1 N) (by positivity)
      _ ≤ _ := by rw [mul_one_div, div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ ∑ k ∈ Icc 1 Y ∪ Ioc Y N, hh (k / y) := sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hpos k hk
    _ ≤ ∑ k ∈ Icc 1 Y, hh (k / y) + ∑ k ∈ Ioc Y N, hh (k / y) := by
        rw [← sum_union_inter]
        refine le_add_of_nonneg_right (sum_nonneg fun k hk => hpos k (mem_union_left _ (mem_inter.1 hk).1))
    _ ≤ _ := by linarith

noncomputable def ϑ (i : ℕ) : ℝ := if i.Prime then Real.log i else 0

lemma ϑ_sum (N : ℕ) : ∑ i ∈ Icc 1 N, ϑ i ≤ Real.log 4 * N := by
  have := Chebyshev.theta_le_log4_mul_x (x := (N:ℝ)) (by positivity)
  unfold Chebyshev.theta at this
  rw [Nat.floor_natCast, sum_filter] at this
  exact this

lemma log4 : Real.log 4 ≤ 1.4 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast; linarith

/-- The sum over primes. -/
lemma sum_primes (y : ℝ) (hy : 4 ≤ y) (N : ℕ) : ∑ p ∈ (range (N + 1)).filter Nat.Prime, hh (p / y) ≤ 25 * y / Real.log y := by
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  set r := Real.sqrt y with hr
  have hr2 : r * r = y := Real.mul_self_sqrt hy0.le
  have hr0 : 0 < r := Real.sqrt_pos.2 hy0
  have hlr : Real.log r = Real.log y / 2 := Real.log_sqrt hy0.le
  set R := ⌊r⌋₊ with hR
  have hRr : (R:ℝ) ≤ r := Nat.floor_le hr0.le
  have hsub : (range (N + 1)).filter Nat.Prime ⊆ Icc 1 R ∪ ((Icc 1 N).filter (fun p => p.Prime ∧ R < p)) := by
    intro p hp
    rw [mem_filter, mem_range] at hp
    have := hp.2.one_lt
    rw [mem_union, mem_Icc, mem_filter, mem_Icc]
    by_cases h : p ≤ R
    · left; omega
    · right; exact ⟨by omega, hp.2, by omega⟩
  have hpos : ∀ k ∈ Icc 1 R ∪ ((Icc 1 N).filter (fun p => p.Prime ∧ R < p)), 0 ≤ hh (k / y) := by
    intro k hk
    have hk1 : 1 ≤ k := by rw [mem_union, mem_Icc, mem_filter, mem_Icc] at hk; omega
    have : (0:ℝ) < k := by exact_mod_cast hk1
    exact hh_nonneg _ (by positivity)
  have s1 : ∑ k ∈ Icc 1 R, hh (k / y) ≤ 2 * r * Real.sqrt r := by
    calc _ ≤ ∑ k ∈ Icc 1 R, r * (1 / Real.sqrt k) := sum_le_sum fun k hk => hh_div_sqrt y hy0 k (mem_Icc.1 hk).1
      _ ≤ r * (2 * Real.sqrt R) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sumrt R) hr0.le
      _ ≤ r * (2 * Real.sqrt r) := by have := Real.sqrt_le_sqrt hRr; gcongr
      _ = _ := by ring
  have s1' : 2 * r * Real.sqrt r ≤ 8 * y / Real.log y := by
    have hq0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
    have h1 : Real.log (Real.sqrt r) = Real.log y / 4 := by rw [Real.log_sqrt hr0.le, hlr]; ring
    have h2 : Real.log (Real.sqrt r) ≤ Real.sqrt r := (Real.log_le_sub_one_of_pos hq0).trans (by linarith)
    have h3 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    rw [le_div_iff₀ hly]
    have h4 : Real.log y ≤ 4 * Real.sqrt r := by linarith
    calc 2 * r * Real.sqrt r * Real.log y ≤ 2 * r * Real.sqrt r * (4 * Real.sqrt r) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 8 * r * (Real.sqrt r * Real.sqrt r) := by ring
      _ = 8 * y := by rw [h3, mul_assoc, hr2]
  have s2 : ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ R < p), hh (p / y) ≤ 17 * y / Real.log y := by
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · subst h0; simp; positivity
    have h1 : ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ R < p), hh (p / y) ≤ (2 / Real.log y) * ∑ i ∈ Icc 1 N, ϑ i * hh (i / y) := by
      rw [mul_sum]
      calc _ ≤ ∑ p ∈ (Icc 1 N).filter (fun p => p.Prime ∧ R < p), 2 / Real.log y * (ϑ p * hh (p / y)) := by
            refine sum_le_sum fun p hp => ?_
            rw [mem_filter, mem_Icc] at hp
            have hpr : (0:ℝ) < p := by exact_mod_cast hp.1.1
            have hrp : r ≤ p := by
              have : r < R + 1 := Nat.lt_floor_add_one r
              have : ((R + 1 : ℕ):ℝ) ≤ p := by exact_mod_cast hp.2.2
              push_cast at this; linarith
            have hl : Real.log y / 2 ≤ Real.log p := by rw [← hlr]; exact Real.log_le_log hr0 hrp
            have hn := hh_nonneg (p / y) (by positivity)
            unfold ϑ
            rw [if_pos hp.2.1, ← mul_assoc]
            refine le_mul_of_one_le_left hn ?_
            rw [div_mul_eq_mul_div, le_div_iff₀ hly]; linarith
        _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => ?_
            rw [mem_Icc] at hi
            have : (0:ℝ) < i := by exact_mod_cast hi.1
            have hn := hh_nonneg (i / y) (by positivity)
            have : 0 ≤ ϑ i := by unfold ϑ; split_ifs
                                 · exact Real.log_natCast_nonneg i
                                 · exact le_rfl
            positivity
    have h2 := abel_le ϑ (fun i => hh (i / y)) (Real.log 4) ϑ_sum (fun i hi => by
      have : (0:ℝ) < i := by exact_mod_cast hi
      refine hh_anti _ _ (by positivity) ?_
      push_cast; gcongr; linarith) N hN
    have h3 := ϑ_sum N
    have h4 : 0 ≤ hh (N / y) := hh_nonneg _ (by have : (0:ℝ) < N := by exact_mod_cast hN
                                                positivity)
    have h5 := sum_hh y (by linarith) N
    have h6 : 0 ≤ ∑ k ∈ Icc 1 N, hh (k / y) := sum_nonneg fun k hk => hh_nonneg _ (by
      have : (0:ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
      positivity)
    have h7 : ∑ i ∈ Icc 1 N, ϑ i * hh (i / y) ≤ 1.4 * (6 * y) := by
      have : (∑ i ∈ Icc 1 N, ϑ i - Real.log 4 * N) * hh (N / y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h4
      have h8 : Real.log 4 * ∑ i ∈ Icc 1 N, hh (i / y) ≤ 1.4 * (6 * y) := mul_le_mul log4 h5 h6 (by norm_num)
      linarith
    refine h1.trans ?_
    calc _ ≤ 2 / Real.log y * (1.4 * (6 * y)) := mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = 16.8 * y / Real.log y := by ring
      _ ≤ _ := by gcongr; norm_num
  calc _ ≤ ∑ k ∈ Icc 1 R ∪ ((Icc 1 N).filter (fun p => p.Prime ∧ R < p)), hh (k / y) := sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hpos k hk
    _ ≤ ∑ k ∈ Icc 1 R, hh (k / y) + ∑ k ∈ (Icc 1 N).filter (fun p => p.Prime ∧ R < p), hh (k / y) := by
        rw [← sum_union_inter]
        refine le_add_of_nonneg_right (sum_nonneg fun k hk => hpos k (mem_union_left _ (mem_inter.1 hk).1))
    _ ≤ 8 * y / Real.log y + 17 * y / Real.log y := add_le_add (s1.trans s1') s2
    _ = _ := by ring

noncomputable def GG (x : ℝ) : ℝ := Real.sqrt (x / Real.log x)

/-- The upper bound for log a. -/
lemma a_upper (D s : ℕ) (hD : 16 ≤ D) (hs : s ≤ D) : (a s : ℝ) ≤ Real.exp (51 * GG D) := by
  have hDr : (16:ℝ) ≤ D := by exact_mod_cast hD
  have hlD : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  set y := Real.sqrt (D * Real.log D) with hy
  have hy2 : y * y = D * Real.log D := Real.mul_self_sqrt (by positivity)
  have hy4 : 4 ≤ y := by
    rw [hy]; refine Real.le_sqrt_of_sq_le ?_; nlinarith
  have hy0 : 0 < y := by linarith
  have hyD : Real.sqrt D ≤ y := Real.sqrt_le_sqrt (by nlinarith)
  have hly : Real.log D / 2 ≤ Real.log y := by
    rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hyD
  have hG : y / Real.log D = GG D := by
    unfold GG
    rw [Real.sqrt_div (by linarith), hy, Real.sqrt_mul (by linarith)]
    have h1 : Real.sqrt (Real.log D) * Real.sqrt (Real.log D) = Real.log D := Real.mul_self_sqrt (by linarith)
    have h2 : 0 < Real.sqrt (Real.log D) := Real.sqrt_pos.2 (by linarith)
    rw [div_eq_div_iff (by linarith) h2.ne', mul_assoc, h1]
  have hDy : (D:ℝ) / y = GG D := by
    rw [← hG, div_eq_div_iff hy0.ne' (by linarith), hy2]
  have h := rankin s (1 / y) (by positivity)
  have hprod : ∏ p ∈ (range (s + 1)).filter Nat.Prime, (1 - Real.exp (-(1 / y * p)))⁻¹ = Real.exp (∑ p ∈ (range (s + 1)).filter Nat.Prime, hh (p / y)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun p hp => ?_
    have hpr : (0:ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.pos
    have := exp_lt (p / y) (by positivity)
    unfold hh
    rw [Real.exp_neg (Real.log _), Real.exp_log (by linarith), one_div_mul_eq_div]
  rw [hprod] at h
  have hsum := sum_primes y hy4 s
  have h2 : (a s : ℝ) ≤ Real.exp (25 * y / Real.log y) * Real.exp (1 / y * s) := by
    have h3 := h.trans (Real.exp_le_exp.2 hsum)
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / y * s)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h4
  refine h2.trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have e1 : 25 * y / Real.log y ≤ 50 * GG D := by
    rw [← hG]
    calc 25 * y / Real.log y ≤ 25 * y / (Real.log D / 2) := by gcongr
      _ = _ := by field_simp; try norm_num
  have e2 : 1 / y * s ≤ GG D := by
    rw [← hDy, one_div_mul_eq_div]
    have : (s:ℝ) ≤ D := by exact_mod_cast hs
    gcongr
  linarith

lemma A_upper (D : ℕ) (hD : 16 ≤ D) : ((∑ s ∈ range D, a s : ℕ) : ℝ) ≤ D * Real.exp (51 * GG D) := by
  push_cast
  calc _ ≤ ∑ s ∈ range D, Real.exp (51 * GG D) := sum_le_sum fun s hs => a_upper D s hD (mem_range.1 hs).le
    _ = _ := by simp

/-! ### the lower bound -/

lemma card_pi (y : ℕ) : ((range (y + 1)).filter Nat.Prime).card = y.primeCounting := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma logdiv : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

lemma log_top : Tendsto (fun m : ℕ => Real.log m) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma ratio_top : Tendsto (fun m : ℕ => (m:ℝ) / Real.log m) atTop atTop := by
  have h : Tendsto (fun m : ℕ => Real.log m / m) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨logdiv, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with m hm
    have : (1:ℝ) < m := by exact_mod_cast hm
    exact div_pos (Real.log_pos this) (by linarith)
  refine (tendsto_inv_nhdsGT_zero.comp h).congr fun m => ?_
  simp only [Function.comp, inv_div]

lemma GG_top : Tendsto (fun m : ℕ => GG m) atTop atTop := Real.tendsto_sqrt_atTop.comp ratio_top

lemma log_small (y : ℝ) (hy : 300 ≤ y) : Real.log (y + 1) ≤ y / 8 := by
  have h4 : Real.log (y + 1) ≤ 2 * Real.sqrt (y + 1) := by
    have : Real.log (Real.sqrt (y + 1)) = Real.log (y + 1) / 2 := Real.log_sqrt (by linarith)
    have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ) < y + 1))
    linarith
  have : Real.sqrt (y + 1) ≤ y / 16 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

lemma fits (m l q y π : ℝ) (hl : 0 < l) (hq : q * q = m * l) (hq0 : 0 ≤ q) (hy0 : 0 ≤ y) (hy : y ≤ q / 4) (hπ : π ≤ 5 * y / l) (hm : 100 ≤ m) : y * π + 2 ≤ m := by
  have h1 : y * π ≤ y * (5 * y / l) := mul_le_mul_of_nonneg_left hπ hy0
  have h2 : y * (5 * y / l) ≤ 5 / 16 * m := by
    have : y * y ≤ (q / 4) * (q / 4) := mul_le_mul hy hy hy0 (by positivity)
    rw [show y * (5 * y / l) = 5 * (y * y) / l by ring, div_le_iff₀ hl]
    nlinarith
  linarith

lemma pi_enough (G l ly q y : ℝ) (hG : 0 ≤ G) (hGl : G * l = q) (h1 : ly ≤ l) (hq : q / 8 ≤ y) (hy : 300 ≤ y) : G / 16 * ly ≤ y * Real.log 2 - Real.log (y + 1) := by
  have h2 : G / 16 * ly ≤ q / 16 := by
    rw [← hGl]; nlinarith
  have h3 := log_small y hy
  have h7 := Real.log_two_gt_d9
  nlinarith

lemma a_lower : ∀ᶠ m : ℕ in atTop, GG m / 64 ≤ Real.log (a m) := by
  have hpi := tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1/10 by norm_num))
  obtain ⟨Y0, hY0⟩ := eventually_atTop.1 hpi
  have hsq : Tendsto (fun m : ℕ => Real.sqrt m) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_top.eventually_ge_atTop 400, GG_top.eventually_ge_atTop 200, hsq.eventually_ge_atTop (Y0 + 100), eventually_ge_atTop 100] with m hlm hG hsm hm
  have hmr : (100:ℝ) ≤ m := by exact_mod_cast hm
  set q := Real.sqrt (m * Real.log m) with hq
  have hq2 : q * q = m * Real.log m := Real.mul_self_sqrt (by positivity)
  have hsm2 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
  have hsl2 : Real.sqrt (Real.log m) * Real.sqrt (Real.log m) = Real.log m := Real.mul_self_sqrt (by linarith)
  have hsl : 20 ≤ Real.sqrt (Real.log m) := Real.le_sqrt_of_sq_le (by linarith)
  have hqe : q = Real.sqrt m * Real.sqrt (Real.log m) := Real.sqrt_mul (by linarith) _
  have hqs : 20 * Real.sqrt m ≤ q := by rw [hqe]; nlinarith [Real.sqrt_nonneg (m:ℝ)]
  have hY0' : (0:ℝ) ≤ Y0 := by positivity
  set y := ⌊q / 4⌋₊ with hy
  have hyu : (y:ℝ) ≤ q / 4 := Nat.floor_le (by positivity)
  have hyl : q / 4 - 1 < y := by have := Nat.lt_floor_add_one (q / 4); linarith
  have hyl2 : q / 8 ≤ y := by linarith
  have hys : Real.sqrt m ≤ y := by linarith
  have hy1 : (1:ℝ) < y := by linarith
  have hyY : Y0 ≤ y := by have : (Y0:ℝ) ≤ y := by linarith
                          exact_mod_cast this
  have hly : Real.log m / 2 ≤ Real.log y := by
    rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log (by linarith) hys
  have hqm : q ≤ m := by
    have h1 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [hq, Real.sqrt_le_left (by linarith)]; nlinarith
  have hlyu : Real.log y ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  have hpiy := hY0 y hyY
  rw [Nat.floor_natCast] at hpiy
  have hpiy2 : (y.primeCounting : ℝ) ≤ 5 * y / Real.log m := by
    refine hpiy.trans ?_
    have h4 := log4
    calc (Real.log 4 + 1/10) * y / Real.log y ≤ 2.5 * y / (Real.log m / 2) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have hmain : y * ((range (y + 1)).filter Nat.Prime).card + 2 ≤ m := by
    rw [card_pi]
    have : (y:ℝ) * y.primeCounting + 2 ≤ m := fits m (Real.log m) q y _ (by linarith) hq2 (by positivity) (by linarith) hyu hpiy2 hmr
    exact_mod_cast this
  have hlow := lower m y hmain
  rw [card_pi] at hlow
  have hge := Chebyshev.pi_ge y
  have hpl : GG m / 16 ≤ y.primeCounting := by
    refine le_trans ?_ hge
    have hly0 : 0 < Real.log y := Real.log_pos hy1
    rw [le_div_iff₀ hly0]
    have h1 : GG m * Real.log m = q := by
      unfold GG
      rw [Real.sqrt_div (by linarith), hqe, div_mul_eq_mul_div, div_eq_iff (by linarith)]
      rw [mul_assoc, hsl2]
    exact pi_enough _ _ _ _ _ (Real.sqrt_nonneg _) h1 hlyu hyl2 (by linarith)
  have hc : (2:ℝ) ^ (y.primeCounting - 2) ≤ a m := by exact_mod_cast hlow
  have h8 := Real.log_le_log (by positivity) hc
  rw [Real.log_pow] at h8
  refine le_trans ?_ h8
  have h9 : (y.primeCounting : ℝ) - 2 ≤ ((y.primeCounting - 2 : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : y.primeCounting ≤ y.primeCounting - 2 + 2)
  have h7 := Real.log_two_gt_d9
  nlinarith

/-! ### assembly -/

lemma logs_bd (A' A D E M : ℝ) (hA' : 0 < A') (hA : 0 < A) (hD : 0 < D) (hM : 0 < M) (h : A' ≤ (D * Real.exp E) * (M * (M * A))) : Real.log A' ≤ Real.log D + E + 2 * Real.log M + Real.log A := by
  have h3 := Real.log_le_log hA' h
  have hMA : M * A ≠ 0 := by positivity
  have hMMA : M * (M * A) ≠ 0 := by positivity
  have hDE : D * Real.exp E ≠ 0 := by positivity
  rw [Real.log_mul hDE hMMA, Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul hM.ne' hMA, Real.log_mul hM.ne' hA.ne'] at h3
  linarith

lemma final_bd (ε y z d : ℝ) (hε : 0 < ε) (hy : 1 ≤ y) (hz : z ≤ (1 + ε / 2) * y) (hd : y ≤ d) : z / d < 1 + ε := by
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

lemma hlz_lim : Tendsto (fun m : ℕ => 64 * (3 * Real.log m + 4) / GG m) atTop (𝓝 0) := by
  have hz : Tendsto (fun m : ℕ => Real.log m / GG m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.sqrt (Real.log m ^ 3 / m)) atTop (𝓝 (Real.sqrt 0)) := by
      refine (Real.continuous_sqrt.tendsto _).comp ?_
      have := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have h2 := this.comp tendsto_natCast_atTop_atTop
      refine h2.congr fun m => ?_
      simp only [Function.comp, Real.rpow_one]
      norm_cast
    rw [Real.sqrt_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hl : 0 < Real.log m := Real.log_pos (by linarith)
    unfold GG
    rw [eq_div_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity)]
    have : Real.log m ^ 3 / m * (m / Real.log m) = Real.log m ^ 2 := by field_simp
    rw [this, Real.sqrt_sq hl.le]
  have h1 := hz.const_mul 192
  have h2 := (tendsto_const_nhds (x := (256:ℝ))).div_atTop GG_top
  have := h1.add h2
  rw [mul_zero, add_zero] at this
  refine this.congr fun m => ?_
  ring

lemma step_fin (la' la lD GD lm' lm G δ s : ℝ) (hla : 0 ≤ la) (hs : 0 ≤ s) (hδ : 0 < δ) (h1 : la' ≤ lD + 51 * GD + 2 * lm' + la) (h2 : lD ≤ lm) (h3 : lm' ≤ lm + 2)
    (h4 : 3 * lm + 4 ≤ δ * (G / 64)) (h5 : G / 64 ≤ la) (h6 : GD ≤ s * G) : la' ≤ (1 + 64 * (2 * (51 * s)) + δ) * la := by
  have a1 : δ * (G / 64) ≤ δ * la := mul_le_mul_of_nonneg_left h5 hδ.le
  have a2 : s * G ≤ s * (64 * la) := mul_le_mul_of_nonneg_left (by linarith) hs
  have a3 : 0 ≤ s * la := mul_nonneg hs hla
  nlinarith

lemma GD_bd (δ m D : ℝ) (hδ : 0 < δ) (hm : 100 ≤ m) (hD : δ * m ≤ D) (hD2 : D ≤ 2 * δ * m) (hl : 2 * Real.log (1/δ) + 2 ≤ Real.log m) : GG D ≤ Real.sqrt (2 * (2 * δ)) * GG m := by
  have hlogδ : Real.log (1/δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hlD : Real.log m / 2 ≤ Real.log D := by
    have h3 : Real.log (δ * m) ≤ Real.log D := Real.log_le_log (by positivity) hD
    rw [Real.log_mul hδ.ne' (by linarith)] at h3
    rw [hlogδ] at hl
    linarith
  have hlm0 : 0 < Real.log m := Real.log_pos (by linarith)
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hD
  unfold GG
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc D / Real.log D ≤ (2 * δ * m) / (Real.log m / 2) := by gcongr
    _ = _ := by field_simp

lemma lm_bd (m m' : ℝ) (hm : 100 ≤ m) (h0 : 0 ≤ m') (h : m' ≤ 2 * m) : Real.log (m' + 1) ≤ Real.log m + 2 := by
  have h3 : m' + 1 ≤ m * Real.exp 2 := by
    have : (2:ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
    nlinarith
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h4
  exact h4

lemma logs_all (m m' D : ℕ) (hD : 16 ≤ D) (hA : 0 < a m) (hcmp : a m' ≤ (∑ s ∈ range D, a s) * ((m' + 1) * ((m' + 1) * a m))) (h1 : 0 ≤ Real.log (a m)) :
    Real.log (a m') ≤ Real.log D + 51 * GG D + 2 * Real.log ((m':ℝ) + 1) + Real.log (a m) := by
  have hcr : (a m' : ℝ) ≤ (D * Real.exp (51 * GG D)) * (((m':ℝ) + 1) * (((m':ℝ) + 1) * a m)) := by
    have h3 : (a m' : ℝ) ≤ ((∑ s ∈ range D, a s : ℕ) : ℝ) * (((m':ℝ) + 1) * (((m':ℝ) + 1) * a m)) := by exact_mod_cast hcmp
    exact h3.trans (mul_le_mul_of_nonneg_right (A_upper D hD) (by positivity))
  rcases eq_or_lt_of_le (Nat.zero_le (a m')) with h0 | h0
  · have e : Real.log ((a m' : ℕ) : ℝ) = 0 := by rw [← h0]; simp
    rw [e]
    have : 0 ≤ Real.log D := Real.log_natCast_nonneg D
    have h5 : 0 ≤ GG D := Real.sqrt_nonneg _
    have h6 : 0 ≤ Real.log ((m':ℝ) + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ m' := (by positivity); linarith)
    linarith
  · have hDp : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    exact logs_bd _ _ _ _ _ (by exact_mod_cast h0) (by exact_mod_cast hA) hDp (by positivity) hcr

lemma step (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/4) : ∀ᶠ m : ℕ in atTop, ∀ m' : ℕ, m ≤ m' → (m':ℝ) ≤ (1 + δ / 2) * m →
    Real.log (a m') ≤ (1 + 64 * (2 * (51 * Real.sqrt (2 * (2 * δ)))) + δ) * Real.log (a m) := by
  have hlz := hlz_lim
  filter_upwards [a_lower, hlz.eventually (gt_mem_nhds hδ), log_top.eventually_ge_atTop (2 * Real.log (1/δ) + 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop (100 / δ), GG_top.eventually_ge_atTop 1, eventually_ge_atTop 100] with m hlow hlz' hl hbig hG1 hm m' h1 h2
  have hmr : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hδm : 100 ≤ δ * m := by rw [div_le_iff₀ hδ] at hbig; linarith
  set D := ⌈δ * m⌉₊ with hD
  have hDl : δ * m ≤ D := Nat.le_ceil _
  have hDu : (D:ℝ) < δ * m + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD16 : 16 ≤ D := by
    have : (16:ℝ) ≤ D := by linarith
    exact_mod_cast this
  have hDm : D ≤ m' := by
    have : (D:ℝ) ≤ m := by nlinarith
    have : D ≤ m := by exact_mod_cast this
    omega
  have hgap : m' + 2 ≤ m + D := by
    have : (m':ℝ) + 2 ≤ m + D := by nlinarith
    exact_mod_cast this
  have hcmp := compare m m' D (by omega) hgap hDm
  have hGpos : 0 ≤ GG m := by linarith
  have ham1 : 0 < Real.log (a m) := lt_of_lt_of_le (by linarith) hlow
  have ham : 0 < a m := by
    by_contra hc
    have h0 : a m = 0 := by omega
    rw [h0] at ham1; simp at ham1
  have hGD : GG D ≤ Real.sqrt (2 * (2 * δ)) * GG m := GD_bd δ m D hδ hmr hDl (by linarith) hl
  have hlogs := logs_all m m' D hD16 ham hcmp ham1.le
  have hlD2 : Real.log D ≤ Real.log m := Real.log_le_log (by linarith) (by nlinarith)
  have hlm' : Real.log ((m':ℝ) + 1) ≤ Real.log m + 2 := lm_bd m m' hmr (by positivity) (by nlinarith)
  have hfin : 3 * Real.log m + 4 ≤ δ * (GG m / 64) := by
    rw [div_lt_iff₀ (by linarith)] at hlz'
    linarith
  exact step_fin _ _ _ _ _ _ _ _ _ ham1.le (Real.sqrt_nonneg _) hδ hlogs hlD2 hlm' hfin hlow hGD

lemma step_eps (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, ∀ m' : ℕ, m ≤ m' → (m':ℝ) ≤ (1 + δ) * m → Real.log (a m') ≤ (1 + ε) * Real.log (a m) := by
  set c : ℝ := min (1/4) (min (ε / 2) ((ε / 40000) ^ 2)) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 : c ≤ 1/4 := min_le_left _ _
  have h2 : c ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : c ≤ (ε / 40000) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [step c hc0 h1, a_lower, GG_top.eventually_ge_atTop 1] with m hm hlow hG m' h4 h5
  refine (hm m' h4 h5).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h6 : Real.sqrt (2 * (2 * c)) ≤ 2 * (ε / 40000) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

/-- Gaps between consecutive primes. -/
lemma gap (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ (1 + δ) * Nat.nth Nat.Prime k := by
  set η : ℝ := min (δ / 16) (1/16) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ δ / 16 := min_le_left _ _
  have hη2 : η ≤ 1 / 16 := min_le_right _ _
  set d : ℝ := min δ 1 with hd
  have hd0 : 0 < d := by rw [hd]; positivity
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  have hηd : η ≤ d / 16 := by
    rw [hη, hd]
    rcases le_total δ 1 with h | h
    · rw [min_eq_left h]; exact min_le_left _ _
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by norm_num)
  have hθ := Metric.tendsto_atTop.1 PNT.theta_lim η hη0
  obtain ⟨N0, hN0⟩ := hθ
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  filter_upwards [eventually_ge_atTop (N0 + 1), tendsto_natCast_atTop_atTop.eventually_ge_atTop (16 / d)] with k hk hk2
  set m := Nat.nth Nat.Prime k with hm
  have hmk : k ≤ m := hmono.le_apply
  have hmr : (k:ℝ) ≤ m := by exact_mod_cast hmk
  have hdm : 16 ≤ d * m := by rw [div_le_iff₀ hd0] at hk2; nlinarith
  set M := ⌊(1 + d) * m⌋₊ with hM
  have hMu : (M:ℝ) ≤ (1 + d) * m := Nat.floor_le (by positivity)
  have hMl : (1 + d) * m - 1 < M := by have := Nat.lt_floor_add_one ((1 + d) * (m:ℝ)); linarith
  have hmp : (0:ℝ) < m := by nlinarith
  have hMm : m ≤ M := by
    have : (m:ℝ) ≤ M := by nlinarith
    exact_mod_cast this
  have t1 := hN0 m (by omega)
  have t2 := hN0 M (by omega)
  rw [Real.dist_eq, abs_lt] at t1 t2
  have hMp : (0:ℝ) < M := by linarith [(by exact_mod_cast hMm : (m:ℝ) ≤ M)]
  have u1 : Chebyshev.theta m < (1 + η) * m := by
    have : Chebyshev.theta m / m < 1 + η := by linarith
    rwa [div_lt_iff₀ hmp] at this
  have u2 : (1 - η) * M < Chebyshev.theta M := by
    have : 1 - η < Chebyshev.theta M / M := by linarith
    rwa [lt_div_iff₀ hMp] at this
  have hlt : Chebyshev.theta m < Chebyshev.theta M := by nlinarith
  have hex : ∃ p, p.Prime ∧ m < p ∧ p ≤ M := by
    by_contra hc
    push Not at hc
    have : Chebyshev.theta M ≤ Chebyshev.theta m := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => Real.log_natCast_nonneg p
      intro p hp
      rw [mem_filter, mem_Ioc] at hp ⊢
      refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
      by_contra h
      have := hc p hp.2 (not_le.1 h)
      omega
    linarith
  obtain ⟨p, hp, hp1, hp2⟩ := hex
  have hle : Nat.nth Nat.Prime (k + 1) ≤ p := by
    have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have h2 : k < Nat.count Nat.Prime p := by
      rw [← hmono.lt_iff_lt, h1]; exact hp1
    rw [← h1]
    exact hmono.monotone h2
  calc (Nat.nth Nat.Prime (k + 1) : ℝ) ≤ p := by exact_mod_cast hle
    _ ≤ M := by exact_mod_cast hp2
    _ ≤ (1 + d) * m := hMu
    _ ≤ _ := by gcongr

lemma a_mono_two (n j : ℕ) : a n ≤ a (n + 2 * j) := by
  classical
  rw [← card_PM, ← card_PM]
  refine card_le_card_of_injOn (fun M => M + Multiset.replicate j 2) ?_ ?_
  · intro M hM
    rw [mem_coe, mem_PM] at hM ⊢
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hi with h | h
      · exact hM.1 i h
      · rw [Multiset.eq_of_mem_replicate h]; exact Nat.prime_two
    · rw [Multiset.sum_add, hM.2, Multiset.sum_replicate, smul_eq_mul]; ring
  · intro M _ N _ h; exact add_right_cancel h

lemma a_mono_prime (k l : ℕ) (hk : 1 ≤ k) (hkl : k ≤ l) : a (Nat.nth Nat.Prime k) ≤ a (Nat.nth Nat.Prime l) := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hodd : ∀ j, 1 ≤ j → Odd (Nat.nth Nat.Prime j) := by
    intro j hj
    have hp := Nat.prime_nth_prime j
    refine hp.odd_of_ne_two ?_
    have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    have := hmono (show 0 < j by omega)
    omega
  obtain ⟨x, hx⟩ := hodd k hk
  obtain ⟨y, hy⟩ := hodd l (by omega)
  have hle := hmono.monotone hkl
  have : Nat.nth Nat.Prime l = Nat.nth Nat.Prime k + 2 * (y - x) := by omega
  rw [this]
  exact a_mono_two _ _

end PrPart

open PrPart Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mse_3134700.main := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp1 : Tendsto (fun n : ℕ => Nat.nth Nat.Prime (n + 1)) atTop atTop := hmono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hp2 : Tendsto (fun n : ℕ => Nat.nth Nat.Prime (n + 2)) atTop atTop := hmono.tendsto_atTop.comp (tendsto_add_atTop_nat 2)
  have hltop : Tendsto (fun n : ℕ => Real.log (a (Nat.nth Nat.Prime (n + 2)))) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ => Real.log (a m)) atTop atTop := by
      refine tendsto_atTop_mono' _ a_lower ?_
      exact GG_top.atTop_div_const (by norm_num)
    exact h1.comp hp2
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hst⟩ := step_eps (ε / 2) (by positivity)
  have e1 := hp1.eventually hst
  have e2 := (gap δ hδ)
  have e3 : ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime (n + 1 + 1) : ℝ) ≤ (1 + δ) * Nat.nth Nat.Prime (n + 1) := (tendsto_add_atTop_nat 1).eventually e2
  have e4 := hp1.eventually a_lower
  have e5 := (GG_top.comp hp1).eventually_ge_atTop 64
  have e6 := hltop.eventually_ge_atTop (2 * Real.log 2 / ε + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and (e3.and (e4.and (e5.and e6))))
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨s1, s3, s4, s5, s6⟩ := hN n (by omega)
  simp only [Function.comp] at s5
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x := a (Nat.nth Nat.Prime n) with hx
  set y := a (Nat.nth Nat.Prime (n + 1)) with hy
  set z := a (Nat.nth Nat.Prime (n + 2)) with hz
  have hxy : x ≤ y := a_mono_prime _ _ (by omega) (by omega)
  have hyz : y ≤ z := a_mono_prime _ _ (by omega) (by omega)
  have hlz : Real.log z ≤ (1 + ε / 2) * Real.log y := s1 _ (hmono.monotone (by omega)) s3
  have hly : 1 ≤ Real.log y := by linarith
  have hy1 : (1:ℝ) < y := by
    by_contra hc
    push Not at hc
    have := Real.log_nonpos (by positivity) hc
    linarith
  have hz1 : (1:ℝ) < z := lt_of_lt_of_le hy1 (by exact_mod_cast hyz)
  have hlzpos : 0 < Real.log z := Real.log_pos hz1
  have hd1 : Real.log y ≤ Real.log ((x + y : ℕ) : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_add_left y x)
  have hd2 : Real.log ((x + y : ℕ) : ℝ) ≤ Real.log 2 + Real.log z := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast (by have : 0 < y := by exact_mod_cast (by linarith : (0:ℝ) < y)
                         omega : 0 < x + y)
    · exact_mod_cast (by omega : x + y ≤ 2 * z)
  set d := Real.log ((x + y : ℕ) : ℝ) with hd
  have hdpos : 0 < d := by linarith
  change dist (Real.log z / d) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : 1 - ε < Real.log z / d := by
      rw [lt_div_iff₀ hdpos]
      rcases le_or_gt 1 ε with h1 | h1
      · have : (1 - ε) * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hdpos.le
        linarith
      · have h2 : 2 * Real.log 2 ≤ ε * Real.log z := by
          have : 2 * Real.log 2 / ε ≤ Real.log z := by linarith
          rw [div_le_iff₀ hε] at this; linarith
        have h3 : (1 - ε) * d ≤ (1 - ε) * (Real.log 2 + Real.log z) := mul_le_mul_of_nonneg_left hd2 (by linarith)
        nlinarith
    linarith
  · have := final_bd ε (Real.log y) (Real.log z) d hε hly hlz hd1
    linarith
