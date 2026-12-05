import OMAStatements.S_oeis_a082300
import Mathlib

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

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### a Tauberian theorem for bounded coefficients -/

section taub
variable (c : ℕ → ℂ) (hc1 : ∀ n, ‖c n‖ ≤ 1) (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 ≤ s.re → ContinuousAt g s)
  (hL : ∀ s : ℂ, 1 < s.re → LSeries c s = g s)

noncomputable def Gz (p : ℝ × ℝ) : ℂ := g (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

include hg in
lemma Gz_cont : Continuous (Gz g) := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (hg _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

noncomputable def Mx (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, c k

include hc1 in
lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : ‖Mx c x‖ ≤ x := by
  unfold Mx
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

include hc1 in
lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : ‖Mx c y - Mx c x‖ ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx c y - Mx c x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, c k := by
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
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℂ := Mx c (Real.exp u) * (Real.exp (-u) : ℝ)

include hc1 in
lemma hh_abs (u : ℝ) : ‖hh c u‖ ≤ 1 := by
  unfold hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_right (Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh c u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

include hc1 in
lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : ‖hh c t - hh c u‖ ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh c t - hh c u = (Mx c (Real.exp t) - Mx c (Real.exp u)) * (Real.exp (-t) : ℝ) - Mx c (Real.exp u) * ((Real.exp (-u) - Real.exp (-t) : ℝ) : ℂ) := by
    unfold hh; push_cast; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff c hc1 (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.norm_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

include hc1 in
lemma hh_osc (u t : ℝ) : ‖hh c t - hh c u‖ ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 c hc1 u t h
  · have := hh_osc1 c hc1 t u h
    rw [norm_sub_rev, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable (hh c) := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, c k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

include hc1 hL in
lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => hh c u * (Real.exp (-(σ * u)) : ℝ)) w = Gz g (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => hc1 k).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' c zero_le_one hs1 hO
  rw [hL s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg c v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) = Mx c (Real.exp v) := rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (Mx c (Real.exp v) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        Mx c (Real.exp v) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (Mx c (Real.exp v) * Complex.exp (v * (-(s + 1)))) = Mx c (Real.exp v) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs, h1]
  field_simp

include hc1 hg hL in
lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, hh c u * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz g (0, w)) (-t) := by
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
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, (hh c u * (Real.exp (-(σ * u)) : ℝ)) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) := by
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs c hc1 u)
        · rw [hh_neg c u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • (hh c u * (Real.exp (-(σ * u)) : ℝ)) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace c hc1 g hL σ _ hσ] at hflip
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
    have L1 : Tendsto (fun n => ∫ u : ℝ, (hh c u * (Real.exp (-(sg n * u)) : ℝ)) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, hh c u * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs c hc1 u) (Real.exp_pos _).le this
        · rw [hh_neg c u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        have h9 : Tendsto (fun n => Real.exp (-(sg n * u))) atTop (𝓝 (Real.exp (-(0 * u)))) := (hsg0.mul_const u).neg.rexp
        rw [zero_mul, neg_zero, Real.exp_zero] at h9
        have := ((Complex.continuous_ofReal.tendsto _).comp h9).const_mul (hh c u)
        rw [Complex.ofReal_one, mul_one] at this
        exact this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz g (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz g (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn (Gz_cont g hg).continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul ((Gz_cont g hg).comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact ((Gz_cont g hg).tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz g (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

include hc1 hg hL in
theorem hh_lim : Tendsto (hh c) atTop (𝓝 0) := by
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
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, hh c (t + v / L) * K v) atTop (𝓝 0) := by
    intro L hLp
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hLp, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hLp.ne').const_mul _
    have h := smooth c hc1 g hg hL ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => hh c (t + v) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, hh c u * (L * K (L * (u - t))) = ∫ v : ℝ, hh c (t + v) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => hh c (t + v) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hLp, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
    have e3 : ∫ x : ℝ, hh c (t + x / L) * (L * K (L * (x / L))) = L * ∫ x : ℝ, hh c (t + x / L) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hLp.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hLp, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hLp).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right]
  have hhi : Integrable (fun v : ℝ => hh c (t + v / L) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact ((hh_meas c).comp (by fun_prop)).aestronglyMeasurable
    · exact hh_abs c hc1 _
  have e : hh c t = ∫ v : ℝ, hh c t * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul]
    have := hh_osc c hc1 (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hLp]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖hh c t‖ ≤ ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ + ‖∫ v : ℝ, hh c (t + v / L) * K v‖ := by
    have := norm_add_le (hh c t - ∫ v : ℝ, hh c (t + v / L) * K v) (∫ v : ℝ, hh c (t + v / L) * K v)
    rwa [sub_add_cancel] at this
  linarith


include hc1 hg hL in
theorem Mx_lim : Tendsto (fun x : ℝ => Mx c x / x) atTop (𝓝 0) := by
  have h := (hh_lim c hc1 g hg hL).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx, Complex.ofReal_inv]; rfl

include hc1 hg hL in
theorem A_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, c k‖ / N) atTop (𝓝 0) := by
  have h := ((Mx_lim c hc1 g hg hL).comp tendsto_natCast_atTop_atTop (α := ℕ)).norm
  rw [norm_zero] at h
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [norm_div, Complex.norm_real, Real.norm_natCast]
  unfold Mx
  rw [Nat.floor_natCast]

end taub
end PNTg

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### Abel summation -/

lemma abelC (a : ℕ → ℂ) (g : ℕ → ℂ) (D : ℝ) (x : ℕ) : ∀ b, x < b → (∀ n, n ≤ b → ‖∑ k ∈ Icc 1 n, a k‖ ≤ D) →
    ‖∑ n ∈ Ioc x b, a n * g n‖ ≤ D * (‖g (x+1)‖ + ‖g b‖ + ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖) := by
  intro b hb hA
  set A : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, a k with hAd
  have key : ∀ b, x < b → ∑ n ∈ Ioc x b, a n * g n = A b * g b - A x * g (x+1) - ∑ n ∈ Ioo x b, A n * (g (n+1) - g n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo x (x+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty, Nat.Ioc_succ_singleton, sum_singleton]
      simp only [hAd]
      rw [sum_Icc_succ_top (by omega)]; ring
    | succ b hb ih =>
      have h1 : Ioc x (b+1) = insert (b+1) (Ioc x b) := by ext y; simp only [mem_Ioc, mem_insert]; omega
      have h2 : Ioo x (b+1) = insert b (Ioo x b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih]
      have : A (b+1) = A b + a (b+1) := by simp only [hAd]; rw [sum_Icc_succ_top (by omega)]
      rw [this]; ring
  rw [key b hb]
  have t1 : ‖A b * g b‖ ≤ D * ‖g b‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA b le_rfl) (norm_nonneg _)
  have t2 : ‖A x * g (x+1)‖ ≤ D * ‖g (x+1)‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA x hb.le) (norm_nonneg _)
  have t3 : ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ ≤ D * ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA n (mem_Ioo.1 hn).2.le) (norm_nonneg _)
  calc _ ≤ ‖A b * g b‖ + ‖A x * g (x+1)‖ + ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma inner_sumC (h : ℕ → ℂ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma inv_sqrt_sum (a : ℕ) : ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ 2 * Real.sqrt a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have h1 : 0 < Real.sqrt ((a+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have e0 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
    have e1 : Real.sqrt ((a+1 : ℕ):ℝ) ^ 2 = a + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have : 1 / Real.sqrt ((a+1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((a+1 : ℕ):ℝ) - 2 * Real.sqrt a := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((a+1 : ℕ):ℝ) - Real.sqrt a)]
    linarith

lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have e : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
  rw [e]; linarith

section chars
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)

noncomputable def cχ (n : ℕ) : ℂ := χ n * (ArithmeticFunction.moebius n : ℂ)

lemma chi_norm (n : ℕ) : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _

lemma c_norm (n : ℕ) : ‖cχ χ n‖ ≤ 1 := by
  unfold cχ
  rw [norm_mul, Complex.norm_intCast]
  refine mul_le_one₀ (chi_norm χ n) (abs_nonneg _) ?_
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

include hχ in
lemma c_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, cχ χ k‖ / N) atTop (𝓝 0) := by
  refine A_lim (cχ χ) (c_norm χ) (fun s => (DirichletCharacter.LFunction χ s)⁻¹) (fun s hs => ?_) (fun s hs => ?_)
  · exact ((DirichletCharacter.differentiable_LFunction hχ) s).continuousAt.inv₀ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
  · have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    show LSeries (cχ χ) s = (DirichletCharacter.LFunction χ s)⁻¹
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact eq_inv_of_mul_eq_one_right h

include hχ in
lemma c_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ ε * N := by
  obtain ⟨K, hK⟩ := ((c_lim χ hχ).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun N : ℕ => ε * (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h1.eventually_ge_atTop (K:ℝ)] with N hN n hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
  by_cases h : n ≤ K
  · have h2 : (n:ℝ) ≤ K := by exact_mod_cast h
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => c_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp; linarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := hK n (by omega)
    rw [div_lt_iff₀ hn0] at h2
    nlinarith

/-! ### character sums -/

lemma range_chi : ∑ m ∈ range q, χ (m : ZMod q) = ∑ x : ZMod q, χ x := by
  refine sum_nbij' (fun m => (m : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro m hm; exact ZMod.val_cast_of_lt (mem_range.1 hm)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro m _; rfl

include hχ in
lemma period (a : ℕ) : ∑ m ∈ range (q * a), χ (m : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    have : ∀ m ∈ range q, χ ((q * a + m : ℕ) : ZMod q) = χ (m : ZMod q) := by
      intro m _; push_cast; simp
    rw [sum_congr rfl this, range_chi, MulChar.sum_eq_zero_of_ne_one hχ]

include hχ in
lemma char_sum (K : ℕ) : ‖∑ m ∈ Icc 1 K, χ (m : ZMod q)‖ ≤ q + 1 := by
  have h1 : ∑ m ∈ range (K+1), χ (m : ZMod q) = ∑ m ∈ Icc 1 K, χ (m : ZMod q) + χ ((0:ℕ) : ZMod q) := by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (fun m : ℕ => χ (m : ZMod q)) 0 K 1]
    congr 1
  have h2 : ‖∑ m ∈ range (K+1), χ (m : ZMod q)‖ ≤ q := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hle : q * ((K+1) / q) ≤ K + 1 := Nat.mul_div_le _ _
    rw [← sum_range_add_sum_Ico _ hle, period χ hχ, zero_add]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => chi_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have := Nat.mod_lt (K+1) hq
    have h3 := Nat.div_add_mod (K+1) q
    exact_mod_cast (by omega : K + 1 - q * ((K+1) / q) ≤ q)
  have h3 : ∑ m ∈ Icc 1 K, χ (m : ZMod q) = ∑ m ∈ range (K+1), χ (m : ZMod q) - χ ((0:ℕ) : ZMod q) := by rw [h1]; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have := chi_norm χ 0
  linarith

noncomputable def Bc (K : ℕ) : ℂ := ∑ m ∈ Icc 1 K, χ (m : ZMod q) * (Real.log m : ℂ)
noncomputable def Wl (K : ℕ) : ℝ := ∑ m ∈ Icc 1 K, Real.log m

lemma Wl_mono : Monotone Wl := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) fun m _ _ => Real.log_natCast_nonneg m

lemma Wl_le (K : ℕ) : Wl K ≤ (K:ℝ) ^ 2 := by
  unfold Wl
  have : ∀ m ∈ Icc 1 K, Real.log m ≤ K := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    have h3 : (m:ℝ) ≤ K := by exact_mod_cast h2
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by exact_mod_cast h1)
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; nlinarith

lemma Bc_le_W (K : ℕ) : ‖Bc χ K‖ ≤ Wl K := by
  unfold Bc Wl
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

lemma Bc_diff (u v : ℕ) (huv : u ≤ v) : ‖Bc χ u - Bc χ v‖ ≤ Wl v - Wl u := by
  have hs : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 u) (Ioc u v) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have e1 : Bc χ v = Bc χ u + ∑ m ∈ Ioc u v, χ (m : ZMod q) * (Real.log m : ℂ) := by unfold Bc; rw [hs, sum_union hd]
  have e2 : Wl v = Wl u + ∑ m ∈ Ioc u v, Real.log m := by unfold Wl; rw [hs, sum_union hd]
  rw [e1, e2, sub_add_cancel_left, norm_neg, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

include hχ in
lemma Bc_log (K : ℕ) (hK : 1 ≤ K) : ‖Bc χ K‖ ≤ (q + 1) * (2 * Real.log K) := by
  have h := abelC (fun m => χ (m : ZMod q)) (fun m => (Real.log m : ℂ)) (q+1) 0 K hK (fun n _ => char_sum χ hχ n)
  have e : Ioc 0 K = Icc 1 K := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : ∀ b, 0 < b → ∑ n ∈ Ioo 0 b, ‖((Real.log ((n+1 : ℕ):ℝ) : ℝ) : ℂ) - ((Real.log (n:ℝ) : ℝ) : ℂ)‖ ≤ Real.log b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo 0 1 = (∅ : Finset ℕ) := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo 0 (b+1) = insert b (Ioo 0 b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have hb0 : (0:ℝ) < b := by exact_mod_cast hb
      have hm : Real.log b ≤ Real.log ((b+1 : ℕ):ℝ) := Real.log_le_log hb0 (by push_cast; linarith)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have h3 := hv K hK
  have h4 : ‖((Real.log ((0 + 1 : ℕ):ℝ) : ℝ) : ℂ)‖ = 0 := by simp
  have h5 : ‖((Real.log (K:ℝ) : ℝ) : ℂ)‖ = Real.log K := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg K)]
  rw [h4, h5]
  linarith

/-! ### `ψ(x, χ) = o(x)` -/

noncomputable def Ps (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma Ps_eq (N : ℕ) : Ps χ N = ∑ d ∈ Icc 1 N, cχ χ d * Bc χ (N / d) := by
  have h1 : ∀ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then cχ χ d * (χ ((n / d : ℕ) : ZMod q) * (Real.log ((n / d : ℕ):ℝ) : ℂ)) else 0 := by
    intro n hn
    obtain ⟨n1, n2⟩ := mem_Icc.1 hn
    have h : (ArithmeticFunction.vonMangoldt n : ℝ) = (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
      rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)] at h
    have hset : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h n1, (Nat.le_of_dvd n1 h).trans n2⟩, h⟩
    rw [← sum_filter, hset, h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdn := (Nat.mem_divisors.1 hd).1
    have e : χ (n : ZMod q) = χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdn]
    rw [e]
    unfold cχ
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    push_cast
    ring
  unfold Ps
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h2 := inner_sumC (fun k => cχ χ d * (χ (k : ZMod q) * (Real.log (k:ℝ) : ℂ))) N d (mem_Icc.1 hd).1
  rw [sum_filter] at h2
  rw [h2, ← mul_sum]; rfl

lemma tail_bd (N a : ℕ) (ha : 1 ≤ a) (haN : a < N) (D : ℝ) (hD : 0 ≤ D) (hA : ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ D) :
    ‖∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d)‖ ≤ D * (3 * Wl (N / a)) := by
  refine (abelC (cχ χ) (fun d => Bc χ (N / d)) D a N haN hA).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have m1 : N / (a+1) ≤ N / a := Nat.div_le_div_left (by omega) (by omega)
  have m2 : N / N ≤ N / a := Nat.div_le_div_left haN.le (by omega)
  have e1 := (Bc_le_W χ (N / (a+1))).trans (Wl_mono m1)
  have e2 := (Bc_le_W χ (N / N)).trans (Wl_mono m2)
  have hv : ∀ b, a < b → ∑ d ∈ Ioo a b, ‖Bc χ (N / (d+1)) - Bc χ (N / d)‖ ≤ Wl (N / (a+1)) - Wl (N / b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have := Bc_diff χ (N / (b+1)) (N / b) (Nat.div_le_div_left (by omega) (by omega))
      linarith
  have e3 := hv N haN
  have e4 : 0 ≤ Wl (N / N) := sum_nonneg fun m _ => Real.log_natCast_nonneg m
  have e5 := Wl_mono m1
  linarith

include hχ in
lemma head_bd (N a : ℕ) (haN : a ≤ N) : ‖∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (8 * (Real.sqrt N * Real.sqrt a)) := by
  have hterm : ∀ d ∈ Icc 1 a, ‖cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) := by
    intro d hd
    obtain ⟨d1, d2⟩ := mem_Icc.1 hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast d1
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk : 1 ≤ N / d := Nat.div_pos (by omega) d1
    have hk0 : (0:ℝ) < ((N / d : ℕ):ℝ) := by exact_mod_cast hk
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (c_norm χ d)).trans ((Bc_log χ hχ _ hk).trans ?_)
    have h1 : Real.log ((N / d : ℕ):ℝ) ≤ Real.log ((N:ℝ) / d) := Real.log_le_log hk0 Nat.cast_div_le
    have h2 := log_le_sqrt ((N:ℝ) / d) (by positivity)
    rw [Real.sqrt_div hN0.le] at h2
    have h3 : (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) = ((q:ℝ)+1) * (2 * (2 * (Real.sqrt N / Real.sqrt d))) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc (q+1) * (4 * Real.sqrt N) * ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ (q+1) * (4 * Real.sqrt N) * (2 * Real.sqrt a) := mul_le_mul_of_nonneg_left (inv_sqrt_sum a) (by positivity)
    _ = _ := by ring

include hχ in
lemma Ps_lim : Tendsto (fun N : ℕ => ‖Ps χ N‖ / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- choose K with 8(q+1)/√K < ε/4
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((32 * ((q:ℝ)+1) / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hK2 : 2 < K := by exact_mod_cast hK2r
  have hKr : (0:ℝ) < K := by linarith
  have hKs : 32 * ((q:ℝ)+1) / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  set η : ℝ := ε / (4 * (3 * (2 * K) ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := ((c_unif χ hχ η hη0).and (eventually_ge_atTop (2 * K + 2))).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := N / K with ha
  have ha1 : 1 ≤ a := Nat.div_pos (by omega) (by omega)
  have haN : a < N := Nat.div_lt_self (by omega) (by omega)
  have ha2 : (a:ℝ) ≤ N / K := Nat.cast_div_le
  have hdiv : N / a ≤ 2 * K := by
    have h := Nat.lt_div_mul_add (a := N) (b := K) (by omega)
    rw [← ha] at h
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    nlinarith
  have hsplit : Ps χ N = ∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d) + ∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d) := by
    rw [Ps_eq]
    have : Icc 1 N = Icc 1 a ∪ Ioc a N := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have hh := head_bd χ hχ N a haN.le
  have ht := tail_bd χ N a ha1 haN (η * N) (by positivity) h1
  have b1 : ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ε / 4 * N := by
    have h3 : Real.sqrt a ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt a ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt a ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ((q:ℝ)+1) * (8 * (N / Real.sqrt K)) := by gcongr
      _ = 32 * ((q:ℝ)+1) * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : η * N * (3 * Wl (N / a)) ≤ ε / 4 * N := by
    have h3 : Wl (N / a) ≤ (2 * (K:ℝ)) ^ 2 := by
      refine (Wl_mono hdiv).trans ((Wl_le _).trans (le_of_eq ?_))
      push_cast; ring
    calc η * N * (3 * Wl (N / a)) ≤ η * N * (3 * (2 * (K:ℝ)) ^ 2) := by gcongr
      _ = ε / 4 * N := by rw [hη]; field_simp
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_natCast, div_lt_iff₀ hNr, hsplit]
  have := norm_add_le (∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)) (∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d))
  have : 0 < ε * N := by positivity
  linarith

/-! ### primes -/

noncomputable def Tp (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)
noncomputable def Np (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)

lemma Ps_Tp (N : ℕ) : ‖Ps χ N - Tp χ N‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have e : Ps χ N - Tp χ N = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    unfold Ps Tp
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
    have : ∑ n ∈ (Icc 1 N).filter Nat.Prime, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) :=
      sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
    rw [this]; ring
  have hs : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi_norm χ n)

include hχ in
lemma Tp_lim : Tendsto (fun N : ℕ => ‖Tp χ N‖ / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : Tendsto (fun N : ℕ => C * (1 / Real.sqrt N)) atTop (𝓝 (C * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  have h := (Ps_lim χ hχ).add hb
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h1 := (Ps_Tp χ N).trans (hC N)
  have h2 : ‖Tp χ N‖ ≤ ‖Ps χ N‖ + C * Real.sqrt N := by
    have := norm_sub_norm_le (Tp χ N) (Ps χ N)
    rw [norm_sub_rev] at this
    linarith
  have e : C * (1 / Real.sqrt N) = C * Real.sqrt N / N := by
    have := Real.mul_self_sqrt hN0.le
    rw [mul_one_div, div_eq_div_iff hs.ne' hN0.ne']
    rw [mul_assoc, this]
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right h2 hN0.le

end chars

noncomputable def pc (N : ℕ) : ℝ := (((Icc 1 N).filter Nat.Prime).card : ℝ)

lemma pc_eq (N : ℕ) : pc N = Nat.primeCounting N := by
  unfold pc
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩

lemma pc_small : Tendsto (fun N : ℕ => pc N / N) atTop (𝓝 0) := by
  have h1 := (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : Tendsto (fun N : ℕ => (Real.log 4 + 1) * (1 / Real.log N)) atTop (𝓝 ((Real.log 4 + 1) * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun N => by unfold pc; positivity) ?_ h2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1, eventually_gt_atTop 0] with N h3 hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_natCast] at h3
  rw [pc_eq, div_le_iff₀ hN0]
  refine h3.trans (le_of_eq (by ring))

lemma pc_big : ∀ᶠ N : ℕ in atTop, (N:ℝ) / 2 ≤ pc N * Real.log N := by
  have h1 : Tendsto (fun N : ℕ => Real.log ((N:ℝ) + 1) / ((N:ℝ) + 1)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)), eventually_ge_atTop 1] with N h2 hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  rw [← pc_eq] at h3
  have := Real.log_two_gt_d9
  nlinarith

lemma Q_lim : Tendsto (fun N : ℕ => (∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((16 / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hKr : (0:ℝ) < K := by linarith
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hKs : 16 / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  obtain ⟨N0, hN0⟩ := ((pc_small.eventually (gt_mem_nhds (show 0 < ε / (4 * Real.log K) by positivity))).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hNr] at h1
  have hterm0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ Real.log N - Real.log p := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
  have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime, Real.log N - Real.log p ≤ (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) + Real.log K := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast p1
    rw [← Real.log_div hNr.ne' hp0.ne']
    split_ifs with h
    · have := log_le_sqrt ((N:ℝ) / p) (by positivity)
      rw [Real.sqrt_div hNr.le] at this
      have e : 2 * Real.sqrt N * (1 / Real.sqrt p) = 2 * (Real.sqrt N / Real.sqrt p) := by ring
      rw [e]; linarith
    · rw [zero_add]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hp0]
      have h3 : N < K * p := by
        have := Nat.lt_of_not_le h
        rw [Nat.div_lt_iff_lt_mul hK0] at this
        rw [mul_comm]; exact this
      exact_mod_cast h3.le
  have hsum : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) ≤ 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) + pc N * Real.log K := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have hsub : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) ≤ ∑ p ∈ Icc 1 (N / K), 2 * Real.sqrt N * (1 / Real.sqrt p) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h3).1).1, h4⟩
    refine hsub.trans ?_
    rw [← mul_sum]
    calc 2 * Real.sqrt N * ∑ d ∈ Icc 1 (N / K), 1 / Real.sqrt d ≤ 2 * Real.sqrt N * (2 * Real.sqrt ((N / K : ℕ):ℝ)) := mul_le_mul_of_nonneg_left (inv_sqrt_sum _) (by positivity)
      _ = _ := by ring
  have b1 : 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ ε / 4 * N := by
    have ha2 : ((N / K : ℕ):ℝ) ≤ N / K := Nat.cast_div_le
    have h3 : Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ 4 * (N / Real.sqrt K) := by gcongr
      _ = 16 * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : pc N * Real.log K ≤ ε / 4 * N := by
    have := mul_le_mul_of_nonneg_right h1.le hlK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [dist_zero_right, norm_div, Real.norm_natCast, Real.norm_of_nonneg (sum_nonneg hterm0), div_lt_iff₀ hNr]
  have : 0 < ε * N := by positivity
  linarith

lemma Np_lim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : Tendsto (fun N : ℕ => Np χ N / pc N) atTop (𝓝 0) := by
  have h := ((Tp_lim χ hχ).add Q_lim).const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [pc_big, eventually_ge_atTop 2] with N h1 hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0:ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hpc : 0 < pc N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hl.le
    linarith
  have e : (Real.log N : ℂ) * Np χ N = Tp χ N + ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * ((Real.log N - Real.log p : ℝ) : ℂ) := by
    unfold Np Tp
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    push_cast; ring
  have h2 : Real.log N * ‖Np χ N‖ ≤ ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) := by
    have e2 : Real.log N * ‖Np χ N‖ = ‖(Real.log N : ℂ) * Np χ N‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    rw [e2, e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)))
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have h3 : 0 ≤ Real.log N - Real.log p := sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact mul_le_of_le_one_left h3 (chi_norm χ p)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpc.le, div_le_iff₀ hpc, ← add_div]
  set R := ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) with hR
  have hR0 : 0 ≤ R := le_trans (mul_nonneg hl.le (norm_nonneg _)) h2
  have h4 : R ≤ 2 * (R / N) * (pc N * Real.log N) := by
    calc R = 2 * (R / N) * (N / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Real.log N * ‖Np χ N‖ ≤ Real.log N * (2 * (R / N) * pc N) := by
    refine h2.trans (h4.trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h5 hl

/-- the prime number theorem in arithmetic progressions, relative form -/
theorem pnt_ap (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) / pc N) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi.ne'
  have e : ∀ N : ℕ, (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℂ) = (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * Np χ N := by
    intro N
    unfold Np
    simp only [mul_sum]
    rw [sum_comm]
    have h1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ∑ χ : DirichletCharacter ℂ q, 1 / (q.totient : ℂ) * (χ (a : ZMod q)⁻¹ * χ (p : ZMod q)) = if (p : ZMod q) = a then 1 else 0 := by
      intro p _
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      by_cases h : (p : ZMod q) = a
      · rw [if_pos h.symm, if_pos h]; field_simp
      · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]
    rw [sum_congr rfl h1, sum_boole, filter_filter]
  have hone : Tendsto (fun N : ℕ => Np (1 : DirichletCharacter ℂ q) N / pc N) atTop (𝓝 1) := by
    have hpctop : Tendsto pc atTop atTop := by
      have h2 := Nat.tendsto_primeCounting
      refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2).congr fun N => (pc_eq N).symm
    have hb : Tendsto (fun N : ℕ => ((q:ℝ) + 1) / pc N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpctop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hpctop.eventually_gt_atTop 0] with N hN
    have hNC : (pc N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_sub_one hNC, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have e2 : Np (1 : DirichletCharacter ℂ q) N - (pc N : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((1 : DirichletCharacter ℂ q) (p : ZMod q) - 1) := by
      unfold Np pc
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [e2]
    have h3 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) - 1‖ ≤ if p ≤ q then 1 else 0 := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      by_cases hc : Nat.Coprime p q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 hc), sub_self, norm_zero]
        split_ifs <;> norm_num
      · have hdvd : p ∣ q := by
          by_contra h
          exact hc ((Nat.Prime.coprime_iff_not_dvd hpp).2 h)
        rw [if_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd), MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime p q).1 h))]
        norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans ?_)
    rw [sum_boole]
    have : (((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card ≤ q := by
      have hsub : ((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q) ⊆ Icc 1 q := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h1).1).1, h2⟩
      have := card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have : ((((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hall : Tendsto (fun N : ℕ => (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N)) atTop
      (𝓝 ((1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun χ _ => Tendsto.const_mul _ ?_)
    by_cases h : χ = 1
    · rw [if_pos h, h]; exact hone
    · rw [if_neg h]; exact Np_lim χ h
  have hval : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0) = ((1 / (q.totient : ℝ) : ℝ) : ℂ) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    have hu' : IsUnit (a : ZMod q)⁻¹ := by
      rw [isUnit_iff_exists_inv]
      exact ⟨(a : ZMod q), ZMod.inv_mul_of_unit _ hu⟩
    rw [MulChar.one_apply hu']
    push_cast; ring
  rw [hval] at hall
  have hre := (Complex.continuous_re.tendsto _).comp hall
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun N => ?_
  simp only [Function.comp]
  have e3 : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N) =
      ((((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card / pc N : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, e N, mul_div_assoc, sum_div]
    congr 1
    exact sum_congr rfl fun χ _ => by rw [mul_div_assoc]
  rw [e3, Complex.ofReal_re]

end PNTg

namespace SPB
open Finset Filter
open scoped Topology ArithmeticFunction

lemma conv_sum (F : ℕ → ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2 = ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), F d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => ⟨a.2.2, a.2.1⟩) (fun b _ => ⟨b.2 * b.1, (b.2, b.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d, m⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at h3; omega)
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h3; omega)
    refine ⟨⟨hm, ?_⟩, hd, ?_⟩
    · calc m ≤ d * m := Nat.le_mul_of_pos_left _ hd
        _ ≤ N := by omega
    · rw [Nat.le_div_iff_mul_le hm]; omega
  · rintro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [Nat.le_div_iff_mul_le h1] at h4
    have : 1 ≤ d * m := Nat.mul_pos h3 h1
    exact ⟨⟨this, h4⟩, trivial, by omega⟩
  · rintro ⟨n, d, m⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [h3]
  · rintro ⟨m, d⟩ h; rfl
  · rintro ⟨n, d, m⟩ h; rfl

lemma sum_inv_le (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : ∑ n ∈ Ioc a b, 1 / (n:ℝ) ≤ Real.log b - Real.log a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp)]
    have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have h1 : 1 / ((b+1 : ℕ):ℝ) ≤ Real.log ((b+1:ℕ):ℝ) - Real.log b := by
      rw [← Real.log_div (by positivity) hb0.ne']
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < ((b+1:ℕ):ℝ) / b by positivity)
      refine le_trans (le_of_eq ?_) this
      push_cast; field_simp; ring
    linarith

lemma sum_inv_ge (a b : ℕ) (hab : a ≤ b) : Real.log (b + 2) - Real.log (a + 2) ≤ ∑ n ∈ Ioc a b, 1 / ((n:ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp)]
    have h1 : Real.log ((b+1:ℕ) + 2 : ℝ) - Real.log (b + 2) ≤ 1 / (((b+1 : ℕ):ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    linarith

lemma sum_inv_one (b : ℕ) (hb : 1 ≤ b) : ∑ n ∈ Icc 1 b, 1 / (n:ℝ) ≤ 1 + Real.log b := by
  have : Icc 1 b = insert 1 (Ioc 1 b) := by
    ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [this, sum_insert (by simp)]
  have := sum_inv_le 1 b le_rfl hb
  simp at this ⊢
  linarith

lemma log_sum (N : ℕ) : (N:ℝ) * Real.log N - N ≤ ∑ n ∈ Icc 1 N, Real.log n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have h1 : Real.log ((N+1:ℕ):ℝ) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) hN0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    have h2 : (N:ℝ) * (Real.log ((N+1:ℕ):ℝ) - Real.log N) ≤ 1 := by
      calc _ ≤ (N:ℝ) * (1 / N) := mul_le_mul_of_nonneg_left h1 hN0.le
        _ = 1 := by field_simp
    push_cast at *
    nlinarith

section mv
variable (f : ℕ → ℂ) (h1 : ∀ n, ‖f n‖ ≤ 1) (hm : ∀ m n, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) (c : ℂ) (hc : c.re < 1) (hcn : ‖c‖ ≤ 1)

noncomputable def Sf (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, f n
noncomputable def Lg (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, f n / n
noncomputable def Gf (N : ℕ) : ℂ := ∑ d ∈ Icc 1 N, (Λ d : ℂ) * f d

include h1 in
lemma Sf_le (N : ℕ) : ‖Sf f N‖ ≤ N := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => h1 n).trans ?_)
  simp

include hm in
lemma logid (N : ℕ) : ∑ n ∈ Icc 1 N, f n * (Real.log n : ℂ) = ∑ m ∈ Icc 1 N, f m * Gf f (N / m) := by
  have e1 : ∀ n ∈ Icc 1 N, f n * (Real.log n : ℂ) = ∑ x ∈ n.divisorsAntidiagonal, (Λ x.1 : ℂ) * f x.1 * f x.2 := by
    intro n hn
    have h2 := ArithmeticFunction.vonMangoldt_sum (n := n)
    rw [← h2, Complex.ofReal_sum, mul_sum, Nat.sum_divisorsAntidiagonal (f := fun a b => (Λ a : ℂ) * f a * f b)]
    refine sum_congr rfl fun d hd => ?_
    have hd' := Nat.dvd_of_mem_divisors hd
    have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
    have : f n = f d * f (n / d) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd']
      exact hm _ _ (Nat.pos_of_dvd_of_pos hd' hn1) (Nat.div_pos (Nat.le_of_dvd hn1 hd') (Nat.pos_of_dvd_of_pos hd' hn1))
    rw [this]; ring
  rw [sum_congr rfl e1, conv_sum (fun a b => (Λ a : ℂ) * f a * f b)]
  refine sum_congr rfl fun m _ => ?_
  unfold Gf
  rw [mul_sum]
  exact sum_congr rfl fun d _ => by ring

include h1 hm hcn in
lemma B2 (hG : Tendsto (fun N : ℕ => Gf f N / N) atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖Sf f N * (Real.log N : ℂ) - c * N * Lg f N‖ ≤ ε * (N * Real.log N) := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hG (ε/4) (by positivity)
  set K : ℝ := ∑ M ∈ range (N0 + 1), ‖Gf f M - c * M‖ with hK
  have hK0 : 0 ≤ K := sum_nonneg fun _ _ => norm_nonneg _
  have hb : ∀ M : ℕ, ‖Gf f M - c * M‖ ≤ ε/4 * M + K := by
    intro M
    by_cases h : M ≤ N0
    · have : ‖Gf f M - c * M‖ ≤ K := single_le_sum (f := fun M : ℕ => ‖Gf f M - c * M‖) (fun _ _ => norm_nonneg _) (mem_range.2 (by omega))
      have : 0 ≤ ε/4 * M := by positivity
      linarith
    · have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have h2 := hN0 M (by omega)
      rw [dist_eq_norm] at h2
      have e : Gf f M - c * M = (Gf f M / M - c) * M := by
        have : (M:ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
        field_simp
      rw [e, norm_mul, Complex.norm_natCast]
      have := mul_le_mul_of_nonneg_right h2.le hM0.le
      linarith
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop ((ε/4 + K + 2) * (4 / ε)), eventually_ge_atTop 1] with N hN hN1
  have hN0' : (0:ℝ) < N := by exact_mod_cast hN1
  have hlo : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have e1 : Sf f N * (Real.log N : ℂ) - c * N * Lg f N
      = ∑ n ∈ Icc 1 N, f n * ((Real.log N - Real.log n : ℝ) : ℂ) + ∑ m ∈ Icc 1 N, f m * (Gf f (N / m) - c * (N / m : ℕ)) + c * ∑ m ∈ Icc 1 N, f m * ((N / m : ℕ) - (N:ℂ) / m) := by
    have h3 : ∑ n ∈ Icc 1 N, f n * ((Real.log N - Real.log n : ℝ) : ℂ) = Sf f N * (Real.log N : ℂ) - ∑ m ∈ Icc 1 N, f m * Gf f (N / m) := by
      rw [← logid f hm, Sf, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [h3]
    simp only [mul_sub, sum_sub_distrib, Lg, mul_sum]
    have h4 : ∀ m ∈ Icc 1 N, c * (f m * ((N:ℂ) / m)) = c * N * (f m / m) := fun m _ => by ring
    have h5 : ∀ m ∈ Icc 1 N, f m * (c * ((N / m : ℕ):ℂ)) = c * (f m * ((N / m : ℕ):ℂ)) := fun m _ => by ring
    rw [sum_congr rfl h4, sum_congr rfl h5]
    ring
  rw [e1]
  have b1 : ‖∑ n ∈ Icc 1 N, f n * ((Real.log N - Real.log n : ℝ) : ℂ)‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Icc 1 N, ‖f n * ((Real.log N - Real.log n : ℝ) : ℂ)‖ ≤ Real.log N - Real.log n := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
      have h0 : 0 ≤ Real.log N - Real.log n := by
        have := Real.log_le_log (by exact_mod_cast hn1) (show (n:ℝ) ≤ N by exact_mod_cast hn2)
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_left h0 (h1 n)
    refine (sum_le_sum this).trans ?_
    rw [sum_sub_distrib]
    have := log_sum N
    simp
    linarith
  have hfl : ∀ m : ℕ, ((N / m : ℕ):ℝ) ≤ N / m := fun m => Nat.cast_div_le
  have b2 : ‖∑ m ∈ Icc 1 N, f m * (Gf f (N / m) - c * (N / m : ℕ))‖ ≤ ε/4 * (N * (1 + Real.log N)) + K * N := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Icc 1 N, ‖f m * (Gf f (N / m) - c * (N / m : ℕ))‖ ≤ ε/4 * (N * (1 / (m:ℝ))) + K := by
      intro m hm'
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (h1 m)).trans ((hb _).trans ?_)
      have := hfl m
      have h7 : ε/4 * ((N / m : ℕ):ℝ) ≤ ε/4 * (N / m) := by gcongr
      rw [show (N:ℝ) * (1 / (m:ℝ)) = N / m by ring]
      linarith
    refine (sum_le_sum this).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have := sum_inv_one N hN1
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
    have : ε/4 * ((N:ℝ) * ∑ n ∈ Icc 1 N, 1 / (n:ℝ)) ≤ ε/4 * (N * (1 + Real.log N)) := by gcongr
    push_cast [Nat.add_sub_cancel]
    linarith
  have b3 : ‖c * ∑ m ∈ Icc 1 N, f m * ((N / m : ℕ) - (N:ℂ) / m)‖ ≤ N := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hcn).trans ((norm_sum_le _ _).trans ?_)
    have : ∀ m ∈ Icc 1 N, ‖f m * ((N / m : ℕ) - (N:ℂ) / m)‖ ≤ 1 := by
      intro m hm'
      rw [norm_mul]
      refine mul_le_one₀ (h1 m) (norm_nonneg _) ?_
      have e : ((N / m : ℕ) - (N:ℂ) / m) = (((N / m : ℕ) - (N:ℝ) / m : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have h8 := hfl m
      have h9 : (N:ℝ) / m < (N / m : ℕ) + 1 := by
        rw [div_lt_iff₀ (by exact_mod_cast (mem_Icc.1 hm').1)]
        have := Nat.lt_div_mul_add (a := N) (mem_Icc.1 hm').1
        have h10 : N < (N / m + 1) * m := by rw [add_mul, one_mul]; exact this
        exact_mod_cast h10
      constructor <;> linarith
    refine (sum_le_sum this).trans ?_
    simp
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have hh : (ε/4 + K + 2) ≤ ε/4 * Real.log N := by
    have := mul_le_mul_of_nonneg_left hN (show 0 ≤ ε/4 by positivity)
    calc _ = ε/4 * ((ε/4 + K + 2) * (4 / ε)) := by field_simp
      _ ≤ _ := this
  have hh2 := mul_le_mul_of_nonneg_left hh hN0'.le
  nlinarith [mul_nonneg hN0'.le hlo]

lemma abel (a b : ℕ) (hab : a ≤ b) : ∑ n ∈ Ioc a b, f n / n = Sf f b / (b + 1) - Sf f a / (a + 1) + ∑ n ∈ Ioc a b, Sf f n / (n * (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp), sum_insert (by simp), ih]
    have e : Sf f (b+1) = Sf f b + f (b+1) := by
      unfold Sf; rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp), add_comm]
    rw [e]
    have h2 : (b:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    have h3 : (b:ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (b+1)
    push_cast
    field_simp
    ring

lemma Lg_sub (a b : ℕ) (hab : a ≤ b) : Lg f b - Lg f a = ∑ n ∈ Ioc a b, f n / n := by
  unfold Lg
  have : Icc 1 b = Icc 1 a ∪ Ioc a b := by ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  rw [this, sum_union (by rw [disjoint_left]; intro x; simp only [mem_Icc, mem_Ioc]; omega)]
  ring

include h1 in
lemma Lg_diff (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : ‖Lg f b - Lg f a‖ ≤ Real.log b - Real.log a := by
  rw [Lg_sub f a b hab]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => ?_).trans (sum_inv_le a b ha hab))
  rw [norm_div, Complex.norm_natCast]
  gcongr; exact h1 n

include h1 in
lemma Lg_le (b : ℕ) (hb : 1 ≤ b) : ‖Lg f b‖ ≤ 1 + Real.log b := by
  unfold Lg
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => ?_).trans (sum_inv_one b hb))
  rw [norm_div, Complex.norm_natCast]
  gcongr; exact h1 n

def PM (M : ℝ) : Prop := ∀ᶠ N : ℕ in atTop, ‖Lg f N‖ ≤ M * Real.log N

include h1 hc hcn in
lemma imp (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖Sf f N * (Real.log N : ℂ) - c * N * Lg f N‖ ≤ ε * (N * Real.log N))
    (M δ ε : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hε : 0 < ε) (hP : PM f M) (M' : ℝ)
    (hM' : (M * (1 - δ) + δ * (ε + 6 * δ)) / (1 - δ * c.re) < M') : PM f M' := by
  have hre : |c.re| ≤ 1 := (Complex.abs_re_le_norm c).trans hcn
  have hk : 0 < 1 - δ * c.re := by nlinarith [(abs_le.1 hre).2]
  set T := M * (1 - δ) + δ * (ε + 6 * δ) with hT
  set C := 2 + 2 * (ε + 6 * δ) with hC
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 ((hB ε hε).and hP)
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNt : Tendsto (fun N : ℕ => ⌊(N:ℝ) ^ (1 - δ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop)
  rw [div_lt_iff₀ hk] at hM'
  filter_upwards [hNt.eventually_ge_atTop (n0 + 3), hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop ((C + 4) / (M' * (1 - δ * c.re) - T)), eventually_ge_atTop 3] with N hN1 hl1 hl2 hN3
  set N' := ⌊(N:ℝ) ^ (1 - δ)⌋₊ with hN'
  set l := Real.log N with hl
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow : Real.log ((N:ℝ) ^ (1 - δ)) = (1 - δ) * l := Real.log_rpow hNp _
  have hpp : (0:ℝ) < (N:ℝ) ^ (1 - δ) := by positivity
  have hN'le : (N':ℝ) ≤ (N:ℝ) ^ (1 - δ) := Nat.floor_le hpp.le
  have hN'lt : (N:ℝ) ^ (1 - δ) < N' + 1 := Nat.lt_floor_add_one _
  have hN'0 : (0:ℝ) < N' := by exact_mod_cast (by omega : 0 < N')
  have a1 : Real.log N' ≤ (1 - δ) * l := by rw [← hpow]; exact Real.log_le_log hN'0 hN'le
  have a2 : (1 - δ) * l ≤ Real.log (N' + 1) := by rw [← hpow]; exact Real.log_le_log hpp hN'lt.le
  have hN'N : N' ≤ N := by
    have : (N:ℝ) ^ (1 - δ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
    rw [Real.rpow_one] at this
    exact_mod_cast hN'le.trans this
  set H := ∑ n ∈ Ioc N' N, 1 / ((n:ℝ) + 1) with hH
  have hH0 : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have l3 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num)
    linarith
  have l2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9; linarith
  have H1 : δ * l - 2 ≤ H := by
    have h := sum_inv_ge N' N hN'N
    have h2 : l ≤ Real.log (N + 2) := Real.log_le_log hNp (by linarith)
    have h3 : Real.log (N' + 2) ≤ Real.log 3 + Real.log N' := by
      rw [← Real.log_mul (by norm_num) hN'0.ne']
      refine Real.log_le_log (by positivity) ?_
      have : (3:ℝ) ≤ N' := by exact_mod_cast (by omega : 3 ≤ N')
      linarith
    linarith
  have H2 : H ≤ δ * l + 2 := by
    have h : H ≤ ∑ n ∈ Ioc N' N, 1 / (n:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have : (0:ℝ) < n := by exact_mod_cast (by have := (mem_Ioc.1 hn).1; omega : 0 < n)
      gcongr; linarith
    have h' := sum_inv_le N' N (by omega) hN'N
    have h3 : Real.log (N' + 1) ≤ Real.log 2 + Real.log N' := by
      rw [← Real.log_mul (by norm_num) hN'0.ne']
      refine Real.log_le_log (by positivity) ?_
      have : (3:ℝ) ≤ N' := by exact_mod_cast (by omega : 3 ≤ N')
      linarith
    linarith
  set A : ℂ := Lg f N / (l : ℂ) with hA
  have hl0 : 0 < l := by linarith
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hAl : Lg f N = A * l := by rw [hA]; field_simp
  have hA2 : ‖A‖ ≤ 2 := by
    rw [hA, norm_div, Complex.norm_real, Real.norm_of_nonneg hl0.le, div_le_iff₀ hl0]
    have := Lg_le f h1 N (by omega)
    linarith
  have key : ∀ n ∈ Ioc N' N, ‖Sf f n / (n * (n + 1)) - c * A * ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)‖ ≤ (ε + 6 * δ) * (1 / ((n:ℝ) + 1)) := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Ioc.1 hn
    have hnp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
    have hnC1 : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hln1 : (1 - δ) * l ≤ Real.log n := a2.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn1))
    have hln2 : Real.log n ≤ l := Real.log_le_log hnp (by exact_mod_cast hn2)
    have hln0 : 0 < Real.log n := lt_of_lt_of_le (by nlinarith) hln1
    set m := Real.log n with hmm
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hln0.ne'
    have hr : (l - m) / m ≤ 2 * δ := by
      rw [div_le_iff₀ hln0]; nlinarith
    have hr0 : 0 ≤ (l - m) / m := div_nonneg (by linarith) hln0.le
    have k1 : ‖Sf f n / n - c * (Lg f n / m)‖ ≤ ε := by
      have h := (hn0 n (by omega)).1
      have e : Sf f n / n - c * (Lg f n / m) = (Sf f n * (m : ℂ) - c * n * Lg f n) / (n * m) := by field_simp
      rw [e, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hln0.le, div_le_iff₀ (by positivity)]
      exact h
    have k2 : ‖Lg f n / m - A‖ ≤ 6 * δ := by
      have e : Lg f n / m - A = -((Lg f N - Lg f n) / m) + Lg f N * (((1 / m - 1 / l : ℝ)) : ℂ) := by
        rw [hA]; push_cast; field_simp; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hln0.le]
      have q1 : ‖Lg f N - Lg f n‖ / m ≤ 2 * δ := (div_le_div_of_nonneg_right (Lg_diff f h1 n N (by omega) hn2) hln0.le).trans hr
      have q2 : 1 / m - 1 / l = (l - m) / m / l := by field_simp
      have q3 : 0 ≤ (l - m) / m / l := div_nonneg hr0 hl0.le
      rw [q2, Real.norm_of_nonneg q3]
      have q4 : ‖Lg f N‖ * ((l - m) / m / l) ≤ 4 * δ := by
        calc ‖Lg f N‖ * ((l - m) / m / l) ≤ (2 * l) * ((l - m) / m / l) := by
              refine mul_le_mul_of_nonneg_right ?_ q3
              have := Lg_le f h1 N (by omega); linarith
          _ = 2 * ((l - m) / m) := by field_simp
          _ ≤ 4 * δ := by linarith
      linarith
    have k3 : ‖Sf f n / n - c * A‖ ≤ ε + 6 * δ := by
      have e : Sf f n / n - c * A = (Sf f n / n - c * (Lg f n / m)) + c * (Lg f n / m - A) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add k1 ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hcn).trans k2
    have e : Sf f n / (n * (n + 1)) - c * A * ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) = (Sf f n / n - c * A) * ((1 / ((n:ℝ) + 1) : ℝ) : ℂ) := by
      push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right k3 (by positivity)
  have main : ‖Lg f N - H * (c * A)‖ ≤ ‖Lg f N'‖ + 2 + H * (ε + 6 * δ) := by
    have hs := Lg_sub f N' N hN'N
    rw [abel f N' N hN'N] at hs
    have e : Lg f N - H * (c * A) = Lg f N' + (Sf f N / (N + 1) - Sf f N' / (N' + 1)) + ∑ n ∈ Ioc N' N, (Sf f n / (n * (n + 1)) - c * A * ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) := by
      rw [sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, ← hH]
      linear_combination hs
    rw [e]
    have g1 : ∀ k : ℕ, ‖Sf f k / (k + 1)‖ ≤ 1 := by
      intro k
      have e2 : ((k:ℂ) + 1) = ((k + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [norm_div, e2, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      have := Sf_le f h1 k; linarith
    have g2 : ‖∑ n ∈ Ioc N' N, (Sf f n / (n * (n + 1)) - c * A * ((1 / ((n:ℝ) + 1) : ℝ) : ℂ))‖ ≤ H * (ε + 6 * δ) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum key).trans (le_of_eq ?_))
      rw [← mul_sum, mul_comm]
    have g3 := norm_sub_le (Sf f N / (N + 1)) (Sf f N' / (N' + 1))
    have g4 := g1 N
    have g5 := g1 N'
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by linarith)) g2)
  have hLN' : ‖Lg f N'‖ ≤ M * ((1 - δ) * l) := ((hn0 N' (by omega)).2).trans (mul_le_mul_of_nonneg_left a1 hM)
  have low : ‖A‖ * (l - H * c.re) ≤ ‖Lg f N - H * (c * A)‖ := by
    have e : Lg f N - H * (c * A) = A * ((l : ℂ) - H * c) := by rw [hAl]; ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
    simp
  have hHc : H * c.re ≤ δ * l * c.re + 2 := by
    have : (H - δ * l) * c.re ≤ 2 := by
      have h5 : |(H - δ * l) * c.re| ≤ 2 * 1 := by
        rw [abs_mul]
        exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) hre (abs_nonneg _) (by norm_num)
      linarith [(abs_le.1 h5).2]
    linarith
  have hpos : 0 < ε + 6 * δ := by linarith
  have f1 : ‖A‖ * (l * (1 - δ * c.re)) ≤ l * T + (C + 4) := by
    have : ‖A‖ * (l * (1 - δ * c.re) - 2) ≤ ‖A‖ * (l - H * c.re) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h6 : H * (ε + 6 * δ) ≤ (δ * l + 2) * (ε + 6 * δ) := mul_le_mul_of_nonneg_right H2 hpos.le
    have e1 : M * ((1 - δ) * l) + 2 + (δ * l + 2) * (ε + 6 * δ) = l * T + C := by rw [hT, hC]; ring
    have e2 : ‖A‖ * (l * (1 - δ * c.re)) = ‖A‖ * (l * (1 - δ * c.re) - 2) + 2 * ‖A‖ := by ring
    rw [e2]
    linarith
  rw [div_le_iff₀ (by linarith)] at hl2
  have f2 : ‖A‖ * (l * (1 - δ * c.re)) ≤ M' * (l * (1 - δ * c.re)) := by
    have : l * (M' * (1 - δ * c.re) - T) = M' * (l * (1 - δ * c.re)) - l * T := by ring
    linarith
  have f3 : ‖A‖ ≤ M' := le_of_mul_le_mul_right f2 (by positivity)
  rw [hAl, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
  exact mul_le_mul_of_nonneg_right f3 hl0.le

include h1 hc hcn in
lemma Lg_small (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ‖Sf f N * (Real.log N : ℂ) - c * N * Lg f N‖ ≤ ε * (N * Real.log N))
    (η : ℝ) (hη : 0 < η) : PM f η := by
  set s : Set ℝ := {M | 0 ≤ M ∧ PM f M} with hs
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hne : s.Nonempty := ⟨2, by norm_num, by
    unfold PM
    filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with N h2 h3
    have := Lg_le f h1 N h3; linarith⟩
  have hbd : BddBelow s := ⟨0, fun x hx => hx.1⟩
  set I := sInf s with hI
  have hI0 : 0 ≤ I := le_csInf hne fun x hx => hx.1
  have hre : |c.re| ≤ 1 := (Complex.abs_re_le_norm c).trans hcn
  have hIz : I = 0 := by
    by_contra hne0
    have hIp : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne0)
    set κ := 1 - c.re with hκ
    have hκ0 : 0 < κ := by linarith
    set δ := min (1/2) (I * κ / 24) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ ≤ 1/2 := min_le_left _ _
    have hδ2 : δ ≤ I * κ / 24 := min_le_right _ _
    have hIs : sInf s < I + I * δ * κ / 4 := by
      have : 0 < I * δ * κ / 4 := by positivity
      linarith
    obtain ⟨M, hMs, hMlt⟩ := exists_lt_of_csInf_lt hne hIs
    have hk : 0 < 1 - δ * c.re := by nlinarith [(abs_le.1 hre).2]
    have hlt : (M * (1 - δ) + δ * (I * κ / 4 + 6 * δ)) / (1 - δ * c.re) < I := by
      rw [div_lt_iff₀ hk]
      have e1 : M * (1 - δ) ≤ (I + I * δ * κ / 4) * (1 - δ) := mul_le_mul_of_nonneg_right hMlt.le (by linarith)
      have e2 : δ * (6 * δ) ≤ δ * (I * κ / 4) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      have e3 : c.re = 1 - κ := by rw [hκ]; ring
      rw [e3]
      have e4 : 0 < I * δ * κ := by positivity
      have e5 : 0 < I * δ * κ * δ := by positivity
      nlinarith
    obtain ⟨M', h6, h7⟩ := exists_between hlt
    have hP := imp f h1 c hc hcn hB M δ (I * κ / 4) hMs.1 hδ0 hδ1 (by positivity) hMs.2 M' h6
    have hP' : 0 ≤ M' := by
      refine le_trans (div_nonneg ?_ hk.le) h6.le
      have := hMs.1
      have : 0 ≤ M * (1 - δ) := mul_nonneg this (by linarith)
      positivity
    have := csInf_le hbd (show M' ∈ s from ⟨hP', hP⟩)
    linarith
  obtain ⟨M, hMs, hMlt⟩ := exists_lt_of_csInf_lt hne (show sInf s < η by rw [← hI, hIz]; exact hη)
  unfold PM
  have h := hMs.2
  unfold PM at h
  filter_upwards [h] with N h2
  exact h2.trans (mul_le_mul_of_nonneg_right hMlt.le (Real.log_natCast_nonneg N))

include h1 hm hc hcn in
theorem MV (hG : Tendsto (fun N : ℕ => Gf f N / N) atTop (𝓝 c)) : Tendsto (fun N : ℕ => ‖Sf f N‖ / N) atTop (𝓝 0) := by
  have hB := B2 f h1 hm c hcn hG
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := Lg_small f h1 c hc hcn hB (ε/4) (by positivity)
  unfold PM at hL
  obtain ⟨n0, h⟩ := eventually_atTop.1 ((hB (ε/4) (by positivity)).and (hL.and ((hlog.eventually_ge_atTop 1).and (eventually_ge_atTop 1))))
  refine ⟨n0, fun N hN => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := h N hN.le
  have hN0 : (0:ℝ) < N := by exact_mod_cast b4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hN0]
  set l := Real.log N
  have hl0 : 0 < l := by linarith
  have e : ‖Sf f N‖ * l ≤ ε/4 * (N * l) + N * (ε/4 * l) := by
    have e1 : ‖Sf f N * (l : ℂ)‖ ≤ ‖Sf f N * (l : ℂ) - c * N * Lg f N‖ + ‖c * N * Lg f N‖ := by
      have := norm_add_le (Sf f N * (l : ℂ) - c * N * Lg f N) (c * N * Lg f N)
      simpa using this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le] at e1
    have e2 : ‖c * N * Lg f N‖ ≤ N * (ε/4 * l) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      refine mul_le_mul (mul_le_of_le_one_left hN0.le hcn) b2 (norm_nonneg _) hN0.le
    linarith
  have e3 : ‖Sf f N‖ * l ≤ (ε/2 * N) * l := by linarith
  have e4 := le_of_mul_le_mul_right e3 hl0
  have : 0 < ε * N := by positivity
  linarith

end mv
end SPB

namespace SPC
open Finset Filter SPB
open scoped Topology ArithmeticFunction

def s (n : ℕ) : ℕ := n.primeFactorsList.sum

lemma s_mul (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : s (m * n) = s m + s n := by
  unfold s
  rw [(Nat.perm_primeFactorsList_mul (by omega) (by omega)).sum_eq, List.sum_append]

lemma s_prime (p : ℕ) (hp : p.Prime) : s p = p := by
  unfold s; rw [Nat.primeFactorsList_prime hp]; simp

section
variable (d : ℕ) [NeZero d]

noncomputable def tha (a : ZMod d) (N : ℕ) : ℝ := ∑ p ∈ (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a), Real.log p

lemma theta_eq (N : ℕ) : Chebyshev.theta N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Nat.floor_natCast]
  rfl

lemma pclog : Tendsto (fun N : ℕ => PNTg.pc N * Real.log N / N) atTop (𝓝 1) := by
  have h := PNT.theta_lim.add PNTg.Q_lim
  rw [add_zero] at h
  refine h.congr fun N => ?_
  rw [theta_eq, ← add_div, ← sum_add_distrib]
  simp [PNTg.pc]

lemma tha_unit (a : ZMod d) (ha : IsUnit a) : Tendsto (fun N : ℕ => tha d a N / N) atTop (𝓝 (1 / (d.totient : ℝ))) := by
  have hco : Nat.Coprime a.val d := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact ha
  have h1 := PNTg.pnt_ap d a.val hco
  rw [ZMod.natCast_zmod_val] at h1
  have h2 := h1.mul pclog
  rw [mul_one] at h2
  have h3 : Tendsto (fun N : ℕ => (∑ p ∈ (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a), (Real.log N - Real.log p)) / N) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_) PNTg.Q_lim
    · refine div_nonneg (sum_nonneg fun p hp => ?_) (by positivity)
      have hp' := mem_Icc.1 (mem_filter.1 hp).1
      have := Real.log_le_log (by exact_mod_cast hp'.1) (show (p:ℝ) ≤ N by exact_mod_cast hp'.2)
      linarith
    · refine div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_) (by positivity)
      · intro p hp; rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      · have hp' := mem_Icc.1 (mem_filter.1 hp).1
        have := Real.log_le_log (by exact_mod_cast hp'.1) (show (p:ℝ) ≤ N by exact_mod_cast hp'.2)
        linarith
  have h4 := h2.sub h3
  rw [sub_zero] at h4
  refine h4.congr fun N => ?_
  have e : ∑ p ∈ (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a), (Real.log N - Real.log p) = (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a)).card : ℝ) * Real.log N - tha d a N := by
    rw [sum_sub_distrib]; simp [tha]
  rw [e]
  have hK : PNTg.pc N = 0 → (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a)).card : ℝ) = 0 := by
    intro h
    unfold PNTg.pc at h
    have h' : ((Icc 1 N).filter Nat.Prime).card = 0 := by exact_mod_cast h
    have : ((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod d) = a)).card ≤ ((Icc 1 N).filter Nat.Prime).card :=
      card_le_card fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    exact_mod_cast (by omega)
  by_cases hp0 : PNTg.pc N = 0
  · rw [hK hp0, hp0]; ring
  · field_simp
    ring

lemma tha_nonunit (a : ZMod d) (ha : ¬ IsUnit a) : Tendsto (fun N : ℕ => tha d a N / N) atTop (𝓝 0) := by
  have hb : ∀ N, tha d a N ≤ ∑ p ∈ d.primeFactors, Real.log p := by
    intro N
    unfold tha
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
    rw [Nat.mem_primeFactors]
    refine ⟨h2, ?_, NeZero.ne d⟩
    by_contra hnd
    exact ha (h3 ▸ (ZMod.isUnit_iff_coprime p d).2 ((Nat.Prime.coprime_iff_not_dvd h2).2 hnd))
  refine squeeze_zero (fun N => ?_) (fun N => div_le_div_of_nonneg_right (hb N) (by positivity)) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  exact div_nonneg (sum_nonneg fun p _ => Real.log_natCast_nonneg p) (by positivity)

noncomputable def fk (k : ZMod d) (n : ℕ) : ℂ := ZMod.stdAddChar (k * (s n : ZMod d))

lemma fk_norm (k : ZMod d) (n : ℕ) : ‖fk d k n‖ ≤ 1 := by
  unfold fk; rw [AddChar.norm_apply]

lemma fk_mul (k : ZMod d) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) : fk d k (m * n) = fk d k m * fk d k n := by
  unfold fk
  rw [s_mul m n hm hn, ← AddChar.map_add_eq_mul]
  push_cast; rw [mul_add]

open Classical in
noncomputable def ck (k : ZMod d) : ℂ := ∑ a : ZMod d, (if IsUnit a then (1 / (d.totient : ℂ)) else 0) * ZMod.stdAddChar (k * a)

lemma ck_sum (k : ZMod d) : ck d k = ∑ u : (ZMod d)ˣ, (1 / (d.totient : ℂ)) * ZMod.stdAddChar (k * (u : ZMod d)) := by
  classical
  unfold ck
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => (u : ZMod d)) (fun u _ => by simp) (fun u _ v _ h => Units.ext h) (fun a ha => ?_) (fun _ _ => rfl)
  obtain ⟨u, rfl⟩ := (mem_filter.1 ha).2
  exact ⟨u, mem_univ _, rfl⟩

lemma phi_pos : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))

lemma ck_norm (k : ZMod d) : ‖ck d k‖ ≤ 1 := by
  rw [ck_sum]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ u ∈ (univ : Finset (ZMod d)ˣ), ‖(1 / (d.totient : ℂ)) * ZMod.stdAddChar (k * (u : ZMod d))‖ ≤ 1 / (d.totient : ℝ) := by
    intro u _
    rw [norm_mul, AddChar.norm_apply, mul_one, norm_div, norm_one, Complex.norm_natCast]
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  have := phi_pos d
  rw [mul_one_div, div_self this.ne']

lemma ck_re (k : ZMod d) (hk : k ≠ 0) : (ck d k).re < 1 := by
  classical
  have hp := phi_pos d
  rw [ck_sum, Complex.re_sum]
  have hle : ∀ z : ZMod d, (ZMod.stdAddChar z : ℂ).re ≤ 1 := fun z => by
    have := Complex.re_le_norm (ZMod.stdAddChar z : ℂ)
    rwa [AddChar.norm_apply] at this
  have hlt : (ZMod.stdAddChar k : ℂ).re < 1 := by
    refine lt_of_le_of_ne (hle k) fun h => hk ?_
    have hn : ‖(ZMod.stdAddChar k : ℂ)‖ = 1 := AddChar.norm_apply _ _
    have h2 : (ZMod.stdAddChar k : ℂ) = 1 := by
      have h3 : (ZMod.stdAddChar k : ℂ).im = 0 := by
        have := Complex.sq_norm_sub_sq_re (ZMod.stdAddChar k : ℂ)
        rw [hn, h] at this
        nlinarith
      exact Complex.ext h h3
    have h4 : (ZMod.stdAddChar k : ℂ) = ZMod.stdAddChar (0 : ZMod d) := by rw [h2, AddChar.map_zero_eq_one]
    exact ZMod.injective_stdAddChar h4
  have e : ∀ u : (ZMod d)ˣ, ((1 / (d.totient : ℂ)) * ZMod.stdAddChar (k * (u : ZMod d))).re = 1 / (d.totient : ℝ) * (ZMod.stdAddChar (k * (u : ZMod d)) : ℂ).re := by
    intro u
    have : (1 / (d.totient : ℂ)) = ((1 / (d.totient : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
  rw [sum_congr rfl fun u _ => e u]
  calc ∑ u : (ZMod d)ˣ, 1 / (d.totient : ℝ) * (ZMod.stdAddChar (k * (u : ZMod d)) : ℂ).re
      < ∑ u : (ZMod d)ˣ, 1 / (d.totient : ℝ) := by
        refine sum_lt_sum (fun u _ => mul_le_of_le_one_right (by positivity) (hle _)) ⟨1, mem_univ _, ?_⟩
        rw [Units.val_one, mul_one]
        exact mul_lt_of_lt_one_right (by positivity) hlt
    _ = 1 := by
        rw [sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one_div, div_self hp.ne']

lemma Gk_lim (k : ZMod d) : Tendsto (fun N : ℕ => Gf (fk d k) N / N) atTop (𝓝 (ck d k)) := by
  classical
  have hP : Tendsto (fun N : ℕ => ∑ a : ZMod d, ((tha d a N / N : ℝ) : ℂ) * ZMod.stdAddChar (k * a)) atTop (𝓝 (ck d k)) := by
    unfold ck
    refine tendsto_finsetSum _ fun a _ => ?_
    refine Tendsto.mul_const _ ?_
    by_cases ha : IsUnit a
    · rw [if_pos ha]
      have := (Complex.continuous_ofReal.tendsto _).comp (tha_unit d a ha)
      push_cast at this
      refine this.congr fun N => ?_
      simp [Function.comp]
    · rw [if_neg ha]
      have := (Complex.continuous_ofReal.tendsto _).comp (tha_nonunit d a ha)
      push_cast at this
      refine this.congr fun N => ?_
      simp [Function.comp]
  have hD : Tendsto (fun N : ℕ => Gf (fk d k) N / N - ∑ a : ZMod d, ((tha d a N / N : ℝ) : ℂ) * ZMod.stdAddChar (k * a)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have hb : Tendsto (fun N : ℕ => C * (1 / Real.sqrt N)) atTop (𝓝 (C * 0)) :=
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have hNC : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
    have e1 : ∑ a : ZMod d, ((tha d a N / N : ℝ) : ℂ) * ZMod.stdAddChar (k * a) = (∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log p : ℂ) * fk d k p) / N := by
      rw [← sum_fiberwise ((Icc 1 N).filter Nat.Prime) (fun p : ℕ => (p : ZMod d)), sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [filter_filter]
      unfold tha
      push_cast
      rw [div_mul_eq_mul_div, sum_mul]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨_, h2, h3⟩ := mem_filter.1 hp
      unfold fk
      rw [s_prime p h2, h3]
    rw [e1, ← sub_div, norm_div, Complex.norm_natCast]
    have e2 : Gf (fk d k) N - ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log p : ℂ) * fk d k p = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), (Λ n : ℂ) * fk d k n := by
      unfold Gf
      rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
      have : ∑ n ∈ (Icc 1 N).filter Nat.Prime, (Λ n : ℂ) * fk d k n = ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log p : ℂ) * fk d k p :=
        sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
      rw [this]; ring
    have e3 : ‖Gf (fk d k) N - ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log p : ℂ) * fk d k p‖ ≤ C * Real.sqrt N := by
      refine le_trans ?_ (hC N)
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, e2]
      have hs' : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
      rw [hs']
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (fk_norm d k n)
    have e : C * (1 / Real.sqrt N) = C * Real.sqrt N / N := by
      have := Real.mul_self_sqrt hN0.le
      rw [mul_one_div, div_eq_div_iff hs.ne' hN0.ne', mul_assoc, this]
    rw [e]
    exact div_le_div_of_nonneg_right e3 hN0.le
  have := hD.add hP
  rw [zero_add] at this
  refine this.congr fun N => ?_
  ring

/-- the sum of prime factors is equidistributed modulo `d` -/
theorem equi (r : ℕ) : Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => d ∣ s n + r)).card : ℝ) / N) atTop (𝓝 (1 / (d:ℝ))) := by
  classical
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have e : ∀ N : ℕ, (((Icc 1 N).filter (fun n => d ∣ s n + r)).card : ℂ) = (1 / (d:ℂ)) * ∑ k : ZMod d, ZMod.stdAddChar (k * (r : ZMod d)) * Sf (fk d k) N := by
    intro N
    have h1 : ∀ n, (if d ∣ s n + r then (1:ℂ) else 0) = (1 / (d:ℂ)) * ∑ k : ZMod d, ZMod.stdAddChar (k * (r : ZMod d)) * fk d k n := by
      intro n
      have h2 := AddChar.sum_mulShift (R := ZMod d) (R' := ℂ) ((s n + r : ℕ) : ZMod d) (ZMod.isPrimitive_stdAddChar d)
      have h3 : ∀ k : ZMod d, ZMod.stdAddChar (k * (r : ZMod d)) * fk d k n = (ZMod.stdAddChar (k * ((s n + r : ℕ) : ZMod d)) : ℂ) := by
        intro k
        unfold fk
        rw [← AddChar.map_add_eq_mul]
        congr 1; push_cast; ring
      rw [sum_congr rfl fun k _ => h3 k, h2, ZMod.card]
      by_cases h : d ∣ s n + r
      · rw [if_pos h, if_pos ((ZMod.natCast_eq_zero_iff _ _).2 h)]
        field_simp
      · rw [if_neg h, if_neg (fun h' => h ((ZMod.natCast_eq_zero_iff _ _).1 h'))]
        simp
    rw [card_filter]
    push_cast
    rw [sum_congr rfl fun n _ => h1 n, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, Sf]
  have hlim : Tendsto (fun N : ℕ => (1 / (d:ℂ)) * ∑ k : ZMod d, ZMod.stdAddChar (k * (r : ZMod d)) * (Sf (fk d k) N / N)) atTop (𝓝 ((1 / (d:ℂ)) * ∑ k : ZMod d, if k = 0 then 1 else 0)) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_)
    by_cases hk : k = 0
    · rw [if_pos hk, hk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hNC : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have : Sf (fk d 0) N = N := by simp [Sf, fk]
      rw [this, zero_mul, AddChar.map_zero_eq_one, div_self hNC, one_mul]
    · rw [if_neg hk]
      have h := SPB.MV (fk d k) (fk_norm d k) (fk_mul d k) (ck d k) (ck_re d k hk) (ck_norm d k) (Gk_lim d k)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine h.congr fun N => ?_
      rw [norm_mul, AddChar.norm_apply, one_mul, norm_div, Complex.norm_natCast]
  rw [sum_ite_eq' univ (0 : ZMod d) (fun _ => (1:ℂ)), if_pos (mem_univ _), mul_one] at hlim
  have h := (Complex.continuous_re.tendsto _).comp hlim
  have e2 : (1 / (d:ℂ)).re = 1 / (d:ℝ) := by
    have : (1 / (d:ℂ)) = ((1 / (d:ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [e2] at h
  refine h.congr fun N => ?_
  simp only [Function.comp]
  have e3 : (1 / (d:ℂ)) * ∑ k : ZMod d, ZMod.stdAddChar (k * (r : ZMod d)) * (Sf (fk d k) N / N) = (((((Icc 1 N).filter (fun n => d ∣ s n + r)).card : ℝ) / N : ℝ) : ℂ) := by
    push_cast
    rw [e, mul_div_assoc, sum_div]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  rw [e3, Complex.ofReal_re]
end
end SPC

namespace SPD
open Finset Filter SPC
open scoped Topology

/-! ### reciprocals of primes -/
lemma dyad : ∃ j0 : ℕ, ∀ j ≥ j0, 1 / (4 * ((j:ℝ) + 1)) ≤ ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, 1 / (p:ℝ) := by
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 PNT.theta_lim (1/8) (by norm_num)
  refine ⟨N0, fun j hj => ?_⟩
  have hb : ∀ i, N0 ≤ i → |Chebyshev.theta ((2^i : ℕ):ℝ) - (2:ℝ)^i| ≤ 1/8 * 2^i := by
    intro i hi
    have h := hN0 (2^i) (hi.trans Nat.lt_two_pow_self.le)
    rw [Real.dist_eq] at h
    have hp : (0:ℝ) < ((2^i : ℕ):ℝ) := by positivity
    have e : Chebyshev.theta ((2^i : ℕ):ℝ) - (2:ℝ)^i = (Chebyshev.theta ((2^i : ℕ):ℝ) / ((2^i : ℕ):ℝ) - 1) * (2:ℝ)^i := by
      push_cast; field_simp
    rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^i by positivity)]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)
  have h1 := abs_le.1 (hb j hj)
  have h2 := abs_le.1 (hb (j+1) (by omega))
  have hth : ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, Real.log p = Chebyshev.theta ((2^(j+1) : ℕ):ℝ) - Chebyshev.theta ((2^j : ℕ):ℝ) := by
    rw [theta_eq, theta_eq, eq_sub_iff_add_eq, ← sum_union]
    · congr 1
      ext p
      simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      have : 2^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2^j := Nat.one_le_two_pow
      constructor
      · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩)
        · exact ⟨⟨by omega, b⟩, c⟩
        · exact ⟨⟨a, by omega⟩, c⟩
      · rintro ⟨⟨a, b⟩, c⟩
        by_cases h : p ≤ 2^j
        · exact Or.inr ⟨⟨a, h⟩, c⟩
        · exact Or.inl ⟨⟨by omega, b⟩, c⟩
    · rw [disjoint_left]
      intro p hp hq
      simp only [mem_filter, mem_Ioc, mem_Icc] at hp hq
      omega
  have hle : ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, Real.log p ≤ ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, (2^(j+1) * (j+1) : ℝ) * (1 / (p:ℝ)) := by
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have hp3 := (mem_Ioc.1 hp1).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp2.pos
    have hp4 : (p:ℝ) ≤ 2^(j+1) := by exact_mod_cast hp3
    have hl : Real.log p ≤ j + 1 := by
      have := Real.log_le_log hp0 hp4
      rw [Real.log_pow] at this
      have l2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
      push_cast at this
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have : (1:ℝ) ≤ 2^(j+1) * (1 / (p:ℝ)) := by rw [mul_one_div, le_div_iff₀ hp0]; linarith
    calc Real.log p ≤ (j+1) * 1 := by linarith
      _ ≤ (j+1) * (2^(j+1) * (1 / (p:ℝ))) := by gcongr
      _ = _ := by ring
  rw [← mul_sum] at hle
  have h3 : (2:ℝ)^j / 2 ≤ (2^(j+1) * (j+1) : ℝ) * ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, 1 / (p:ℝ) := by
    refine le_trans ?_ hle
    rw [hth]
    rw [pow_succ] at h2
    nlinarith [h1.2, h2.1]
  set Z := ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, 1 / (p:ℝ)
  rw [div_le_iff₀ (by positivity)]
  have hp : (0:ℝ) < 2^j := by positivity
  rw [pow_succ] at h3
  have : (2:ℝ)^j * 1 ≤ 2^j * (Z * (4 * (j+1))) := by nlinarith
  exact le_of_mul_le_mul_left this hp

lemma log_lower (a b : ℕ) (hab : a ≤ b) : Real.log (b+1) - Real.log (a+1) ≤ ∑ j ∈ Ico a b, 1 / ((j:ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have h1 : Real.log ((b+1:ℕ) + 1 : ℝ) - Real.log (b + 1) ≤ 1 / ((b:ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    linarith

def Jq (q : ℕ) : ℕ := Nat.sqrt (Nat.sqrt q)
def Qq (q : ℕ) : Finset ℕ := (Ioc (q^2) (2^(Jq q))).filter Nat.Prime
noncomputable def Eq' (q : ℕ) : ℝ := ∑ p ∈ Qq q, 1 / (p:ℝ)

lemma E_low : ∃ q0 : ℕ, 2 ≤ q0 ∧ ∀ q ≥ q0, 1/32 * Real.log q ≤ Eq' q := by
  obtain ⟨j0, hj0⟩ := dyad
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ q : ℕ in atTop, Real.log (4 * Real.log q + 3) ≤ 1/8 * Real.log q := by
    have h := Real.isLittleO_log_id_atTop.def (show (0:ℝ) < 1/64 by norm_num)
    have h2 : Tendsto (fun q : ℕ => 4 * Real.log q + 3) atTop atTop := tendsto_atTop_add_const_right _ _ (hlog.const_mul_atTop (by norm_num))
    filter_upwards [h2.eventually h, hlog.eventually_ge_atTop 1] with q hq hl
    simp only [id, Real.norm_eq_abs] at hq
    have := le_abs_self (Real.log (4 * Real.log q + 3))
    rw [abs_of_pos (show 0 < 4 * Real.log q + 3 by linarith)] at hq
    linarith
  have h2 : ∀ᶠ q : ℕ in atTop, j0 ≤ 2 * (Nat.log 2 q + 1) := by
    filter_upwards [eventually_ge_atTop (2^j0)] with q hq
    have := Nat.log_mono_right (b := 2) hq
    rw [Nat.log_pow (by norm_num)] at this
    omega
  obtain ⟨q1, hq1⟩ := eventually_atTop.1 (h1.and (h2.and (hlog.eventually_ge_atTop 1)))
  refine ⟨max q1 3, by omega, fun q hq => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hq1 q (by omega)
  set a := 2 * (Nat.log 2 q + 1) with ha
  set J := Jq q with hJ
  have hq0 : 0 < q := by omega
  have hJ4 : (q:ℝ) ≤ ((J:ℝ) + 1)^4 := by
    have e1 : q < (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := Nat.lt_succ_sqrt q
    have e2 : Nat.sqrt q < (J + 1) * (J + 1) := Nat.lt_succ_sqrt _
    have e3 : q ≤ (J+1)^4 := by
      have : Nat.sqrt q + 1 ≤ (J+1)*(J+1) := e2
      calc q ≤ (Nat.sqrt q + 1) * (Nat.sqrt q + 1) := e1.le
        _ ≤ ((J+1)*(J+1)) * ((J+1)*(J+1)) := Nat.mul_le_mul this this
        _ = _ := by ring
    exact_mod_cast e3
  have hJl : 1/4 * Real.log q ≤ Real.log (J+1) := by
    have := Real.log_le_log (by exact_mod_cast hq0) hJ4
    rw [Real.log_pow] at this
    push_cast at this; linarith
  have hal : Real.log (a+1) ≤ 1/8 * Real.log q := by
    refine le_trans (Real.log_le_log (by positivity) ?_) g1
    have h := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
    have h' : ((2:ℝ))^(Nat.log 2 q) ≤ q := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at this
    have l2 : 1/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    rw [ha]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 q)]
  by_cases haJ : a ≤ J
  swap
  · have : Real.log (J+1) ≤ Real.log (a+1) := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : J + 1 ≤ a + 1))
    linarith
  have hsub : (Ico a J).biUnion (fun j => (Ioc (2^j) (2^(j+1))).filter Nat.Prime) ⊆ Qq q := by
    intro p hp
    rw [mem_biUnion] at hp
    obtain ⟨j, hj, hp⟩ := hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    rw [mem_Ico] at hj; rw [mem_Ioc] at hp1
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, hp2⟩
    · have e1 : q < 2^(Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
      have e2 : 2^a ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj.1
      have e3 : 2^a = (2^(Nat.log 2 q + 1))^2 := by rw [ha, ← pow_mul, mul_comm]
      have e4 : q^2 < (2^(Nat.log 2 q + 1))^2 := Nat.pow_lt_pow_left e1 (by norm_num)
      omega
    · exact hp1.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdis : ∀ i ∈ Ico a J, ∀ j ∈ Ico a J, i ≠ j → Disjoint ((Ioc (2^i) (2^(i+1))).filter Nat.Prime) ((Ioc (2^j) (2^(j+1))).filter Nat.Prime) := by
    intro i _ j _ hij
    rw [disjoint_left]
    intro p hp hq
    simp only [mem_filter, mem_Ioc] at hp hq
    rcases lt_or_gt_of_ne hij with h | h
    · have : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) h
      omega
  have h4 : ∑ j ∈ Ico a J, 1 / (4 * ((j:ℝ) + 1)) ≤ Eq' q := by
    unfold Eq'
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity)
    rw [sum_biUnion hdis]
    exact sum_le_sum fun j hj => hj0 j (g2.trans (mem_Ico.1 hj).1)
  have h5 : ∑ j ∈ Ico a J, 1 / (4 * ((j:ℝ) + 1)) = 1/4 * ∑ j ∈ Ico a J, 1 / ((j:ℝ) + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by field_simp
  have h6 := log_lower a J haJ
  linarith

/-! ### a Turan-Kubilius inequality -/
lemma card_dvd (X p : ℕ) : ((Icc 1 X).filter (fun n => p ∣ n)).card = X / p := Nat.Ioc_filter_dvd_card_eq_div X p

lemma TK (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (X : ℕ) (hX : Q.card ≤ X) :
    (((Icc 1 X).filter (fun n => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) * (∑ p ∈ Q, 1 / (p:ℝ)) ≤ 3 * X := by
  set E := ∑ p ∈ Q, 1 / (p:ℝ) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  set om : ℕ → ℝ := fun n => ∑ p ∈ Q, if p ∣ n then (1:ℝ) else 0 with hom
  have s1 : ∑ n ∈ Icc 1 X, om n = ∑ p ∈ Q, ((X / p : ℕ):ℝ) := by
    rw [hom, sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← card_dvd, card_filter]; push_cast; rfl
  have s1' : X * E - Q.card ≤ ∑ n ∈ Icc 1 X, om n := by
    rw [s1, hE, mul_sum, card_eq_sum_ones]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp0 := (hQ p hp).pos
    have h := Nat.lt_div_mul_add (a := X) hp0
    have h2 : (X:ℝ) / p < (X / p : ℕ) + 1 := by
      rw [div_lt_iff₀ (by exact_mod_cast hp0)]
      have h10 : X < (X / p + 1) * p := by rw [add_mul, one_mul]; exact h
      exact_mod_cast h10
    rw [mul_one_div]; linarith
  have s2 : ∑ n ∈ Icc 1 X, om n ^ 2 ≤ X * E^2 + X * E := by
    have e : ∑ n ∈ Icc 1 X, om n ^ 2 = ∑ p ∈ Q, ∑ p' ∈ Q, ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) := by
      simp only [hom, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
    rw [e]
    have hb : ∀ p ∈ Q, ∀ p' ∈ Q, ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) ≤ X * (1 / (p:ℝ) * (1 / (p':ℝ))) + if p = p' then X * (1 / (p:ℝ)) else 0 := by
      intro p hp p' hp'
      by_cases h : p = p'
      · subst h
        rw [if_pos rfl]
        have : ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p ∣ n then (1:ℝ) else 0) = ((X / p : ℕ) : ℝ) := by
          rw [← card_dvd, card_filter]; push_cast
          exact sum_congr rfl fun n _ => by split_ifs <;> simp
        rw [this]
        have h1 : ((X / p : ℕ) : ℝ) ≤ X / p := Nat.cast_div_le
        have : 0 ≤ X * (1 / (p:ℝ) * (1 / (p:ℝ))) := by positivity
        have e9 : (X:ℝ) * (1 / (p:ℝ)) = X / p := by ring
        rw [e9]; linarith
      · rw [if_neg h, add_zero]
        have : ∑ n ∈ Icc 1 X, (if p ∣ n then (1:ℝ) else 0) * (if p' ∣ n then (1:ℝ) else 0) = ((X / (p * p') : ℕ) : ℝ) := by
          rw [← card_dvd, card_filter]; push_cast
          refine sum_congr rfl fun n _ => ?_
          have hco : Nat.Coprime p p' := (Nat.coprime_primes (hQ p hp) (hQ p' hp')).2 h
          by_cases h1 : p ∣ n <;> by_cases h2 : p' ∣ n
          · rw [if_pos h1, if_pos h2, if_pos (hco.mul_dvd_of_dvd_of_dvd h1 h2)]; norm_num
          · rw [if_neg h2, if_neg (fun h' => h2 ((Dvd.intro_left p rfl).trans h'))]; ring
          · rw [if_neg h1, if_neg (fun h' => h1 ((Dvd.intro p' rfl).trans h'))]; ring
          · rw [if_neg h1, if_neg (fun h' => h1 ((Dvd.intro p' rfl).trans h'))]; ring
        rw [this]
        have h1 : ((X / (p * p') : ℕ) : ℝ) ≤ X / ((p * p' : ℕ):ℝ) := Nat.cast_div_le
        refine h1.trans (le_of_eq ?_)
        push_cast; field_simp
    refine (sum_le_sum fun p hp => sum_le_sum fun p' hp' => hb p hp p' hp').trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    congr 1
    · rw [hE, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun p _ => by rw [mul_sum]
    · rw [hE, mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_ite_eq Q p, if_pos hp]
  have s3 : ∑ n ∈ Icc 1 X, (om n - E)^2 ≤ 3 * X * E := by
    have e : ∑ n ∈ Icc 1 X, (om n - E)^2 = ∑ n ∈ Icc 1 X, om n ^ 2 - 2 * E * ∑ n ∈ Icc 1 X, om n + X * E^2 := by
      rw [mul_sum, ← sum_sub_distrib]
      have : (X:ℝ) * E^2 = ∑ n ∈ Icc 1 X, E^2 := by simp
      rw [this, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by ring
    rw [e]
    have : (Q.card : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith [mul_le_mul_of_nonneg_left s1' hE0, mul_le_mul_of_nonneg_left this hE0]
  have s4 : (((Icc 1 X).filter (fun n => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) * E^2 ≤ ∑ n ∈ Icc 1 X, (om n - E)^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => sq_nonneg _)
    have hn2 := (mem_filter.1 hn).2
    have : om n = 0 := sum_eq_zero fun p hp => if_neg (hn2 p hp)
    rw [this]; simp
  rcases hE0.eq_or_lt with h | h
  · rw [← h]; simp
  · have h5 := s4.trans s3
    have : (((Icc 1 X).filter (fun n => ∀ p ∈ Q, ¬ p ∣ n)).card : ℝ) * E * E ≤ 3 * X * E := by nlinarith
    exact le_of_mul_le_mul_right this h

/-! ### pairs -/
lemma ap_count (q r Y : ℕ) (hq : 0 < q) : ((Icc 1 Y).filter (fun m => q ∣ r + m)).card ≤ Y / q + 2 := by
  have h : ((Icc 1 Y).filter (fun m => q ∣ r + m)).card ≤ (Icc (r / q) ((r + Y) / q)).card := by
    refine card_le_card_of_injOn (fun m => (r + m) / q) ?_ ?_
    · intro m hm
      have hm' := mem_filter.1 (mem_coe.1 hm)
      have h2 := mem_Icc.1 hm'.1
      exact mem_coe.2 (mem_Icc.2 ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩)
    · intro m hm m' hm' he
      have h1 := (mem_filter.1 (mem_coe.1 hm)).2
      have h2 := (mem_filter.1 (mem_coe.1 hm')).2
      have e1 := Nat.div_mul_cancel h1
      have e2 := Nat.div_mul_cancel h2
      simp only at he
      rw [he] at e1
      omega
  refine h.trans ?_
  rw [Nat.card_Icc]
  have : (r + Y) / q ≤ r / q + Y / q + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hq]
    have h1 := Nat.lt_div_mul_add (a := r) hq
    have h2 := Nat.lt_div_mul_add (a := Y) hq
    have h3 : q * (r / q + Y / q + 1) = r / q * q + Y / q * q + q := by ring
    omega
  generalize (r + Y) / q = x at *
  generalize r / q = y at *
  generalize Y / q = z at *
  omega

lemma pairs (q w X : ℕ) (hq : 2 ≤ q) (hw : 1 ≤ w) (hwX : w ≤ X) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ q^2 < p ∧ p ≤ w) :
    (((Icc 1 X).filter (fun n => (∃ p ∈ Q, p ∣ n) ∧ q ∣ s n)).card : ℝ) ≤ X * (1 + Real.log (2 * w)) / q + 2 * X / q^2 := by
  classical
  set L := Icc 1 (X / q^2) with hL
  have hsub : (Icc 1 X).filter (fun n => (∃ p ∈ Q, p ∣ n) ∧ q ∣ s n) ⊆
      (L.sigma (fun l => (Icc 1 (min w (X / l))).filter (fun m => q ∣ s l + m))).image (fun x => x.1 * x.2) := by
    intro n hn
    obtain ⟨hn1, ⟨p, hp, hpn⟩, hq'⟩ := mem_filter.1 hn
    obtain ⟨hn2, hn3⟩ := mem_Icc.1 hn1
    obtain ⟨hpp, hpq, hpw⟩ := hQ p hp
    obtain ⟨l, rfl⟩ := hpn
    have hl : 1 ≤ l := Nat.pos_of_ne_zero (by rintro rfl; simp at hn2)
    rw [mem_image]
    refine ⟨⟨l, p⟩, ?_, mul_comm _ _⟩
    rw [mem_sigma]
    refine ⟨mem_Icc.2 ⟨hl, ?_⟩, mem_filter.2 ⟨mem_Icc.2 ⟨hpp.one_lt.le, le_min hpw ?_⟩, ?_⟩⟩
    · rw [Nat.le_div_iff_mul_le (by positivity)]
      calc l * q^2 ≤ l * p := Nat.mul_le_mul_left _ hpq.le
        _ ≤ X := by rw [mul_comm]; exact hn3
    · rw [Nat.le_div_iff_mul_le hl]; exact hn3
    · rw [s_mul p l hpp.one_lt.le hl, s_prime p hpp, add_comm] at hq'
      exact hq'
  have hq0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h1 : (((Icc 1 X).filter (fun n => (∃ p ∈ Q, p ∣ n) ∧ q ∣ s n)).card : ℝ) ≤ ∑ l ∈ L, ((min w (X / l) / q + 2 : ℕ) : ℝ) := by
    have := (card_le_card hsub).trans card_image_le
    rw [card_sigma] at this
    have h2 := this.trans (sum_le_sum fun l _ => ap_count q (s l) (min w (X / l)) (by omega))
    exact_mod_cast h2
  refine h1.trans ?_
  have h2 : ∀ l ∈ L, ((min w (X / l) / q + 2 : ℕ) : ℝ) ≤ (1 / (q:ℝ)) * ((min w (X / l) : ℕ) : ℝ) + 2 := by
    intro l _
    push_cast [Nat.cast_add]
    have : ((min w (X / l) / q : ℕ) : ℝ) ≤ ((min w (X / l) : ℕ):ℝ) / q := Nat.cast_div_le
    have e : (1 / (q:ℝ)) * ((min w (X / l) : ℕ) : ℝ) = ((min w (X / l) : ℕ):ℝ) / q := by ring
    push_cast at this e
    linarith
  refine (sum_le_sum h2).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have h3 : ∑ l ∈ L, (2:ℝ) ≤ 2 * X / q^2 := by
    rw [sum_const, hL, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    have : ((X / q^2 : ℕ):ℝ) ≤ X / ((q^2 : ℕ):ℝ) := Nat.cast_div_le
    push_cast at this
    calc ((X / q^2 : ℕ):ℝ) * 2 ≤ (X / q^2) * 2 := by linarith
      _ = _ := by ring
  have h4 : ∑ l ∈ L, ((min w (X / l) : ℕ) : ℝ) ≤ X * (1 + Real.log (2 * w)) := by
    have hLX : L ⊆ Icc 1 X := Icc_subset_Icc le_rfl (Nat.div_le_self _ _)
    refine (sum_le_sum_of_subset_of_nonneg hLX fun _ _ _ => by positivity).trans ?_
    set a := X / w with ha
    have ha1 : 1 ≤ a := (Nat.one_le_div_iff hw).2 hwX
    have haX : a ≤ X := Nat.div_le_self _ _
    have hu : Icc 1 X = Icc 1 a ∪ Ioc a X := by ext x; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [hu, sum_union (by rw [disjoint_left]; intro x; simp only [mem_Icc, mem_Ioc]; omega)]
    have b1 : ∑ l ∈ Icc 1 a, ((min w (X / l) : ℕ) : ℝ) ≤ X := by
      calc ∑ l ∈ Icc 1 a, ((min w (X / l) : ℕ) : ℝ) ≤ ∑ l ∈ Icc 1 a, (w:ℝ) := sum_le_sum fun l _ => by exact_mod_cast min_le_left _ _
        _ = a * w := by simp
        _ ≤ X := by exact_mod_cast Nat.div_mul_le_self X w
    have b2 : ∑ l ∈ Ioc a X, ((min w (X / l) : ℕ) : ℝ) ≤ X * (Real.log X - Real.log a) := by
      calc ∑ l ∈ Ioc a X, ((min w (X / l) : ℕ) : ℝ) ≤ ∑ l ∈ Ioc a X, (X:ℝ) * (1 / (l:ℝ)) := by
            refine sum_le_sum fun l _ => ?_
            have e1 : ((min w (X / l) : ℕ) : ℝ) ≤ ((X / l : ℕ):ℝ) := by exact_mod_cast min_le_right _ _
            have e2 : ((X / l : ℕ):ℝ) ≤ X / l := Nat.cast_div_le
            rw [mul_one_div]; linarith
        _ = X * ∑ l ∈ Ioc a X, 1 / (l:ℝ) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (SPB.sum_inv_le a X ha1 haX) (by positivity)
    have b3 : Real.log X - Real.log a ≤ Real.log (2 * w) := by
      rw [← Real.log_div (by have : 0 < X := by omega
                             exact_mod_cast this.ne') (by exact_mod_cast (by omega : a ≠ 0))]
      refine Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < X)) (by exact_mod_cast ha1)) ?_
      rw [div_le_iff₀ (by exact_mod_cast ha1)]
      have := Nat.lt_div_mul_add (a := X) (show 0 < w by omega)
      have h6 : X ≤ 2 * w * a := by
        have : X < a * w + w := this
        nlinarith
      exact_mod_cast h6
    have := mul_le_mul_of_nonneg_left b3 (Nat.cast_nonneg (α := ℝ) X)
    linarith
  have h5 : 1 / (q:ℝ) * ∑ l ∈ L, ((min w (X / l) : ℕ) : ℝ) ≤ X * (1 + Real.log (2 * w)) / q := by
    calc 1 / (q:ℝ) * ∑ l ∈ L, ((min w (X / l) : ℕ) : ℝ) ≤ 1 / (q:ℝ) * (X * (1 + Real.log (2 * w))) := by gcongr
      _ = _ := by ring
  linarith

/-- few integers have sum of prime factors divisible by `q` -/
theorem few : ∃ (C : ℝ) (q0 : ℕ), 0 < C ∧ 2 ≤ q0 ∧ ∀ q ≥ q0, ∀ X : ℕ, 2^(Jq q) ≤ X →
    (((Icc 1 X).filter (fun n => q ∣ s n)).card : ℝ) ≤ C * X / Real.log q := by
  classical
  obtain ⟨q0, hq0, hE⟩ := E_low
  refine ⟨108, q0, by norm_num, hq0, fun q hq X hX => ?_⟩
  have hq2 : 2 ≤ q := hq0.trans hq
  have hqr : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hl : 0 < Real.log q := Real.log_pos (by linarith)
  have hQ : ∀ p ∈ Qq q, p.Prime ∧ q^2 < p ∧ p ≤ 2^(Jq q) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact ⟨h2, (mem_Ioc.1 h1).1, (mem_Ioc.1 h1).2⟩
  have hcard : (Qq q).card ≤ X := by
    have : Qq q ⊆ Icc 1 (2^(Jq q)) := fun p hp => mem_Icc.2 ⟨(hQ p hp).1.one_lt.le, (hQ p hp).2.2⟩
    have := card_le_card this
    rw [Nat.card_Icc] at this; omega
  have t1 := TK (Qq q) (fun p hp => (hQ p hp).1) X hcard
  have t2 := pairs q (2^(Jq q)) X hq2 Nat.one_le_two_pow hX (Qq q) hQ
  have hsub : (Icc 1 X).filter (fun n => q ∣ s n) ⊆ (Icc 1 X).filter (fun n => ∀ p ∈ Qq q, ¬ p ∣ n) ∪ (Icc 1 X).filter (fun n => (∃ p ∈ Qq q, p ∣ n) ∧ q ∣ s n) := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    rw [mem_union]
    by_cases h : ∃ p ∈ Qq q, p ∣ n
    · exact Or.inr (mem_filter.2 ⟨h1, h, h2⟩)
    · push Not at h
      exact Or.inl (mem_filter.2 ⟨h1, h⟩)
  have hc : (((Icc 1 X).filter (fun n => q ∣ s n)).card : ℝ) ≤ (((Icc 1 X).filter (fun n => ∀ p ∈ Qq q, ¬ p ∣ n)).card : ℝ) + (((Icc 1 X).filter (fun n => (∃ p ∈ Qq q, p ∣ n) ∧ q ∣ s n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hE' := hE q hq
  have t1' : (((Icc 1 X).filter (fun n => ∀ p ∈ Qq q, ¬ p ∣ n)).card : ℝ) ≤ 96 * X / Real.log q := by
    rw [le_div_iff₀ hl]
    have : (((Icc 1 X).filter (fun n => ∀ p ∈ Qq q, ¬ p ∣ n)).card : ℝ) * (1/32 * Real.log q) ≤ 3 * X :=
      (mul_le_mul_of_nonneg_left hE' (by positivity)).trans t1
    linarith
  have hsq : Real.log q ≤ 2 * Real.sqrt q := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0:ℝ) < q by linarith))
    rw [Real.log_sqrt (by linarith)] at h
    linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; linarith
  have hJ : (Jq q : ℝ) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have a1 : Jq q * Jq q ≤ Nat.sqrt q := Nat.sqrt_le _
    have a2 : Nat.sqrt q ≤ q := Nat.sqrt_le_self q
    have : Jq q ^ 2 ≤ q := by rw [sq]; omega
    exact_mod_cast this
  have hlw : Real.log (2 * ((2^(Jq q) : ℕ):ℝ)) ≤ Jq q + 1 := by
    have : (2 * ((2^(Jq q) : ℕ):ℝ)) = 2^(Jq q + 1) := by push_cast; ring
    rw [this, Real.log_pow]
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (Jq q)]
  have t2' : (X:ℝ) * (1 + Real.log (2 * ((2^(Jq q) : ℕ):ℝ))) / q + 2 * X / q^2 ≤ 12 * X / Real.log q := by
    have c1 : (X:ℝ) * (1 + Real.log (2 * ((2^(Jq q) : ℕ):ℝ))) / q ≤ X * (3 * Real.sqrt q) / q := by
      gcongr; linarith
    have c2 : 2 * (X:ℝ) / q^2 ≤ X * (3 * Real.sqrt q) / q := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have : (1:ℝ) * 1 ≤ Real.sqrt q * q := mul_le_mul hs1 (by linarith) (by norm_num) hs0.le
      have h7 : 0 ≤ (X:ℝ) * q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h7]
    have c3 : X * (3 * Real.sqrt q) / q ≤ 6 * X / Real.log q := by
      rw [div_le_div_iff₀ (by linarith) hl]
      calc X * (3 * Real.sqrt q) * Real.log q ≤ X * (3 * Real.sqrt q) * (2 * Real.sqrt q) := by gcongr
        _ = 6 * X * (Real.sqrt q * Real.sqrt q) := by ring
        _ = _ := by rw [hss]
    have : 12 * (X:ℝ) / Real.log q = 6 * X / Real.log q + 6 * X / Real.log q := by ring
    linarith
  have : 108 * (X:ℝ) / Real.log q = 96 * X / Real.log q + 12 * X / Real.log q := by ring
  push_cast at t2 t2'
  linarith
end SPD

namespace SPE
open Finset Filter SPC
open scoped Topology

/-! ### tail of the sum of 1/(q log q) -/
noncomputable def gq (p : ℕ) : ℝ := 1 / ((p:ℝ) * Real.log p)

lemma gq_nonneg (p : ℕ) : 0 ≤ gq p := by
  unfold gq; have := Real.log_natCast_nonneg p; positivity

lemma dy_up (j : ℕ) (hj : 1 ≤ j) : ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, gq p ≤ 16 / (j:ℝ)^2 := by
  have hjr : (1:ℝ) ≤ j := by exact_mod_cast hj
  have l2 : 1/2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have l2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have hb : ∀ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, gq p ≤ (4 / (2^j * (j:ℝ)^2)) * Real.log p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have hp3 := (mem_Ioc.1 hp1).1
    have hp4 : (2:ℝ)^j ≤ p := by exact_mod_cast hp3.le
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp2.pos
    have hl : (j:ℝ) / 2 ≤ Real.log p := by
      have := Real.log_le_log (by positivity) hp4
      rw [Real.log_pow] at this
      nlinarith
    have hl0 : 0 < Real.log p := by linarith
    unfold gq
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (j:ℝ)^2 ≤ 4 * (Real.log p * Real.log p) := by nlinarith
    calc 1 * (2^j * (j:ℝ)^2) ≤ p * (4 * (Real.log p * Real.log p)) := by
          rw [one_mul]; exact mul_le_mul hp4 h1 (by positivity) hp0.le
      _ = _ := by ring
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum]
  have hth : ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, Real.log p ≤ 2 * (2 * 2^j) := by
    have h1 : ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, Real.log p ≤ Chebyshev.theta ((2^(j+1) : ℕ):ℝ) := by
      rw [theta_eq]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => Real.log_natCast_nonneg p
      intro p hp
      simp only [mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have h2 := Chebyshev.theta_le_log4_mul_x (x := ((2^(j+1) : ℕ):ℝ)) (by positivity)
    have l4 : Real.log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; linarith
    have e : (((2^(j+1) : ℕ):ℝ)) = 2 * 2^j := by push_cast; ring
    rw [e] at h1 h2
    have : Real.log 4 * (2 * 2^j) ≤ 2 * (2 * 2^j) := mul_le_mul_of_nonneg_right l4 (by positivity)
    linarith
  calc 4 / (2^j * (j:ℝ)^2) * ∑ p ∈ (Ioc (2^j) (2^(j+1))).filter Nat.Prime, Real.log p ≤ 4 / (2^j * (j:ℝ)^2) * (2 * (2 * 2^j)) := by gcongr
    _ = 16 / (j:ℝ)^2 := by field_simp; norm_num

lemma tel (a b : ℕ) (ha : 2 ≤ a) : ∑ j ∈ Ico a b, 16 / (j:ℝ)^2 ≤ 16 / ((a:ℝ) - 1) := by
  have har : (2:ℝ) ≤ a := by exact_mod_cast ha
  rcases le_total b a with h | h
  · rw [Ico_eq_empty_of_le h, sum_empty]; exact div_nonneg (by norm_num) (by linarith)
  suffices hs : ∑ j ∈ Ico a b, 16 / (j:ℝ)^2 ≤ 16 / ((a:ℝ) - 1) - 16 / ((b:ℝ) - 1) by
    have hbr : (a:ℝ) ≤ b := by exact_mod_cast h
    have : 0 ≤ 16 / ((b:ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have hbr : (a:ℝ) ≤ b := by exact_mod_cast hb
    have h1 : 16 / (b:ℝ)^2 ≤ 16 / ((b:ℝ) - 1) - 16 / (((b+1:ℕ):ℝ) - 1) := by
      push_cast
      rw [add_sub_cancel_right, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith) (mul_pos (by linarith) (by linarith))]
      nlinarith
    linarith

lemma tail (ε : ℝ) (hε : 0 < ε) : ∃ z0 : ℕ, ∀ z ≥ z0, ∀ Y, ∑ q ∈ (Ioc z Y).filter Nat.Prime, gq q ≤ ε := by
  obtain ⟨a, ha⟩ := exists_nat_gt (16 / ε + 2)
  have ha2 : 2 ≤ a := by
    have : 0 < 16 / ε := by positivity
    exact_mod_cast (by linarith : (2:ℝ) ≤ a)
  refine ⟨2^a, fun z hz Y => ?_⟩
  have hsub : (Ioc z Y).filter Nat.Prime ⊆ (Ico a (a + Y)).biUnion (fun j => (Ioc (2^j) (2^(j+1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_Ioc.1 h1
    rw [mem_biUnion]
    have hp1 : 1 ≤ p - 1 := by have := h2.two_le; omega
    set j := Nat.log 2 (p - 1) with hj
    have e1 : 2^j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have e2 : p - 1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have e3 : a ≤ j := by
      have := Nat.log_mono_right (b := 2) (show 2^a ≤ p - 1 by omega)
      rwa [Nat.log_pow (by norm_num)] at this
    have e4 : j < 2^j := Nat.lt_two_pow_self
    exact ⟨j, mem_Ico.2 ⟨e3, by omega⟩, mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, h2⟩⟩
  have hdis : ∀ i ∈ Ico a (a+Y), ∀ j ∈ Ico a (a+Y), i ≠ j → Disjoint ((Ioc (2^i) (2^(i+1))).filter Nat.Prime) ((Ioc (2^j) (2^(j+1))).filter Nat.Prime) := by
    intro i _ j _ hij
    rw [disjoint_left]
    intro p hp hq
    simp only [mem_filter, mem_Ioc] at hp hq
    rcases lt_or_gt_of_ne hij with h | h
    · have : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) h
      omega
    · have : 2^(j+1) ≤ 2^i := Nat.pow_le_pow_right (by norm_num) h
      omega
  refine (sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => gq_nonneg p).trans ?_
  rw [sum_biUnion hdis]
  refine (sum_le_sum fun j hj => dy_up j (by have := (mem_Ico.1 hj).1; omega)).trans ((tel a (a+Y) ha2).trans ?_)
  have h16 : 0 < 16 / ε := by positivity
  rw [div_le_iff₀ (by linarith)]
  have : 16 / ε < a - 1 := by linarith
  rw [div_lt_iff₀ hε] at this
  linarith

/-! ### the main term -/
noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)

lemma mu_div (g : ℕ) : ∑ d ∈ g.divisors, mu d = if g = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F g) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  unfold mu
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

def Good (z m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ≤ z → ¬ (q ∣ m ∧ q ∣ s m)

lemma prime_dvd_primorial (q z : ℕ) (hq : q.Prime) : q ∣ primorial z ↔ q ≤ z := by
  unfold primorial
  constructor
  · intro h
    rw [Prime.dvd_finsetProd_iff hq.prime] at h
    obtain ⟨p, hp, hqp⟩ := h
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    rw [(Nat.prime_dvd_prime_iff_eq hq h2).1 hqp]
    have := mem_range.1 h1; omega
  · intro h
    exact dvd_prod_of_mem (fun p => p) (mem_filter.2 ⟨mem_range.2 (by omega), hq⟩)

lemma good_iff (z m : ℕ) : Good z m ↔ Nat.gcd (Nat.gcd m (s m)) (primorial z) = 1 := by
  unfold Good
  constructor
  · intro h
    by_contra hne
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := Nat.dvd_gcd_iff.1 hd
    have h2 := Nat.dvd_gcd_iff.1 h1.1
    exact h q hq ((prime_dvd_primorial q z hq).1 h1.2) h2
  · intro h q hq hqz ⟨h1, h2⟩
    have : q ∣ 1 := h ▸ Nat.dvd_gcd (Nat.dvd_gcd h1 h2) ((prime_dvd_primorial q z hq).2 hqz)
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)

lemma prim_ne (z : ℕ) : primorial z ≠ 0 := (primorial_pos z).ne'

open Classical in
lemma good_ind (z m : ℕ) (hm : 1 ≤ m) : (if Good z m then (1:ℝ) else 0) = ∑ d ∈ (primorial z).divisors, if d ∣ m ∧ d ∣ s m then mu d else 0 := by
  rw [← sum_filter]
  have e : (primorial z).divisors.filter (fun d => d ∣ m ∧ d ∣ s m) = (Nat.gcd (Nat.gcd m (s m)) (primorial z)).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
    have : Nat.gcd (Nat.gcd m (s m)) (primorial z) ≠ 0 := Nat.gcd_ne_zero_right (prim_ne z)
    have h2 := prim_ne z
    tauto
  rw [e, mu_div]
  simp only [good_iff]

noncomputable def cE (z N : ℕ) : ℝ := by
  classical exact (((Icc 1 N).filter (fun m => Good z m)).card : ℝ)

noncomputable def sg (z : ℕ) : ℝ := ∑ d ∈ (primorial z).divisors, mu d / (d:ℝ)^2

lemma cnt_mult (d N : ℕ) (hd : 1 ≤ d) : ((Icc 1 N).filter (fun m => d ∣ m ∧ d ∣ s m)).card = ((Icc 1 (N / d)).filter (fun n => d ∣ s n + s d)).card := by
  symm
  refine card_bij (fun n _ => d * n) ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hd h3, ?_⟩, dvd_mul_right _ _, ?_⟩
    · rw [Nat.le_div_iff_mul_le hd] at h4; rw [mul_comm]; exact h4
    · rw [s_mul d n hd h3, add_comm]; exact h2
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    obtain ⟨h1, ⟨n, rfl⟩, h2⟩ := mem_filter.1 hm
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
    refine ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨hn, ?_⟩, ?_⟩, rfl⟩
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h4
    · rw [s_mul d n hd hn, add_comm] at h2; exact h2

lemma div_lim (d : ℕ) (hd : 1 ≤ d) : Tendsto (fun N : ℕ => ((N / d : ℕ):ℝ) / N) atTop (𝓝 (1 / (d:ℝ))) := by
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : Tendsto (fun N : ℕ => 1 / (d:ℝ) - 1 / (N:ℝ)) atTop (𝓝 (1 / (d:ℝ) - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    have h := Nat.lt_div_mul_add (a := N) hd
    have h2 : (N:ℝ) / d < (N / d : ℕ) + 1 := by
      rw [div_lt_iff₀ hdr]
      have h10 : N < (N / d + 1) * d := by rw [add_mul, one_mul]; exact h
      exact_mod_cast h10
    rw [le_div_iff₀ hN0, sub_mul, one_div_mul_cancel hN0.ne']
    have : 1 / (d:ℝ) * N = N / d := by ring
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0:ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN0]
    have : ((N / d : ℕ):ℝ) ≤ N / d := Nat.cast_div_le
    have e : 1 / (d:ℝ) * N = N / d := by ring
    linarith

lemma divtop (d : ℕ) (hd : 1 ≤ d) : Tendsto (fun N : ℕ => N / d) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b * d)] with N hN
  rw [Nat.le_div_iff_mul_le hd]; exact hN

lemma cE_lim (z : ℕ) : Tendsto (fun N : ℕ => cE z N / N) atTop (𝓝 (sg z)) := by
  classical
  have e : ∀ N : ℕ, cE z N / N = ∑ d ∈ (primorial z).divisors, mu d * ((((Icc 1 (N / d)).filter (fun n => d ∣ s n + s d)).card : ℝ) / N) := by
    intro N
    unfold cE
    rw [card_filter]
    push_cast
    rw [sum_congr rfl fun m hm => good_ind z m (mem_Icc.1 hm).1, sum_comm, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← cnt_mult d N hd1, card_filter, ← sum_filter, sum_const, nsmul_eq_mul, ← card_filter]
    ring
  simp only [e]
  unfold sg
  refine tendsto_finsetSum _ fun d hd => ?_
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  haveI : NeZero d := ⟨by omega⟩
  have h1 := (equi d (s d)).comp (divtop d hd1)
  have h2 := (h1.mul (div_lim d hd1)).const_mul (mu d)
  have e2 : mu d * (1 / (d:ℝ) * (1 / (d:ℝ))) = mu d / (d:ℝ)^2 := by ring
  rw [e2] at h2
  refine h2.congr fun N => ?_
  simp only [Function.comp]
  congr 1
  by_cases h0 : N / d = 0
  · rw [h0]; simp
  · have : ((N / d : ℕ):ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp

lemma mu_hasSum : HasSum (fun d : ℕ => mu d / (d:ℝ)^2) (6 / Real.pi ^ 2) := by
  have hl := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta (by norm_num), riemannZeta_two] at hl
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) := ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  have e : ∀ m : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 m = ((mu m / (m:ℝ)^2 : ℝ) : ℂ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [mu]
    · rw [LSeries.term_of_ne_zero (by omega)]
      unfold mu
      have : (m : ℂ) ^ (2:ℂ) = (m : ℂ) ^ 2 := Complex.cpow_ofNat _ 2
      rw [this]; push_cast; ring
  have h2 := hsum.hasSum
  have hpi : ((Real.pi:ℂ)) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e3 : ∑' n, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 n = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    change LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = _
    push_cast
    field_simp
    have h3 := hl
    field_simp at h3
    linear_combination h3
  rw [e3] at h2
  rw [funext e] at h2
  exact_mod_cast h2

lemma sf_dvd (d z : ℕ) (hd : Squarefree d) (hz : d ≤ z) : d ∣ primorial z := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  unfold primorial
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  have := Nat.le_of_mem_primeFactors hp
  exact mem_filter.2 ⟨mem_range.2 (by omega), Nat.prime_of_mem_primeFactors hp⟩

lemma sg_lim : Tendsto sg atTop (𝓝 (6 / Real.pi ^ 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h : ∀ᶠ F : Finset ℕ in atTop, dist (∑ d ∈ F, mu d / (d:ℝ)^2) (6 / Real.pi ^ 2) < ε := Metric.tendsto_nhds.1 mu_hasSum ε hε
  obtain ⟨F0, hF0⟩ := eventually_atTop.1 h
  refine ⟨F0.sup id, fun z hz => ?_⟩
  have h2 := hF0 ((primorial z).divisors ∪ F0) subset_union_right
  have e : ∑ d ∈ (primorial z).divisors ∪ F0, mu d / (d:ℝ)^2 = sg z := by
    unfold sg
    symm
    refine sum_subset subset_union_left fun d hd hnd => ?_
    have hdF : d ∈ F0 := by
      rcases mem_union.1 hd with h | h
      · exact absurd h hnd
      · exact h
    have hdz : d ≤ z := (Finset.le_sup (f := id) hdF).trans hz
    have hns : ¬ Squarefree d := fun hs => hnd (Nat.mem_divisors.2 ⟨sf_dvd d z hs hdz, prim_ne z⟩)
    unfold mu
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]; simp
  rwa [e] at h2

/-! ### the exceptional set -/
lemma s_le (n : ℕ) (hn : 1 ≤ n) : s n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with h | h
    · rw [← h]; simp [s]
    · have hp := Nat.minFac_prime (show n ≠ 1 by omega)
      obtain ⟨k, hk⟩ := Nat.minFac_dvd n
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
      have hs : s n = n.minFac + s k := by
        conv_lhs => rw [hk]
        rw [s_mul _ _ hp.one_lt.le hk1, s_prime _ hp]
      rcases eq_or_lt_of_le hk1 with h1 | h1
      · rw [hs, ← h1]
        have : s 1 = 0 := by simp [s]
        rw [this, add_zero]; exact Nat.minFac_le (by omega)
      · have h2 := hp.two_le
        have hlt : k < n := by rw [hk]; nlinarith
        have h3 := ih k hlt hk1
        rw [hs]
        have : n.minFac + k ≤ n.minFac * k := by nlinarith
        omega

lemma s_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ s n := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  rw [hk, s_mul _ _ hp.one_lt.le hk1, s_prime _ hp]
  have := hp.one_lt; omega

lemma card_pf (x : ℕ) (hx : 1 ≤ x) : x.primeFactors.card ≤ Nat.log 2 x := by
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  have h1 : 2 ^ x.primeFactors.card ≤ ∏ p ∈ x.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  exact h1.trans (Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x))

lemma big_room (L q : ℕ) (hL : 25 ≤ L) (hq : q ≤ L^2) (hq1 : 1 ≤ q) : 2^(SPD.Jq q) * q ≤ 2^L := by
  set r := Nat.sqrt L with hr
  have hr5 : 5 ≤ r := by rw [hr, Nat.le_sqrt]; omega
  have hJ : SPD.Jq q ≤ r := by
    unfold SPD.Jq
    have : Nat.sqrt q ≤ L := by
      calc Nat.sqrt q ≤ Nat.sqrt (L^2) := Nat.sqrt_le_sqrt hq
        _ = L := by rw [sq, Nat.sqrt_eq]
    exact Nat.sqrt_le_sqrt this
  have hL1 : L ≤ (r+1)^2 := by
    have := Nat.lt_succ_sqrt L
    rw [sq]; exact this.le
  have hr2 : r * r ≤ L := Nat.sqrt_le L
  have hq2 : q ≤ 2^(4*r) := by
    have : r + 1 ≤ 2^r := Nat.lt_two_pow_self
    calc q ≤ L^2 := hq
      _ ≤ ((r+1)^2)^2 := Nat.pow_le_pow_left hL1 2
      _ = (r+1)^4 := by ring
      _ ≤ (2^r)^4 := Nat.pow_le_pow_left this 4
      _ = 2^(4*r) := by rw [← pow_mul, mul_comm]
  calc 2^(SPD.Jq q) * q ≤ 2^r * 2^(4*r) := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hJ) hq2
    _ = 2^(5*r) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def PP (m : ℕ) : Prop := 2 ≤ m ∧ Nat.Coprime m (s m)

noncomputable def cP (N : ℕ) : ℝ := by
  classical exact (((Icc 1 N).filter (fun m => PP m)).card : ℝ)

lemma cP_le (z N : ℕ) : cP N ≤ cE z N := by
  classical
  unfold cP cE
  have : (Icc 1 N).filter (fun m => PP m) ⊆ (Icc 1 N).filter (fun m => Good z m) := by
    intro m hm
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 hm
    refine mem_filter.2 ⟨h1, fun q hq _ ⟨a, b⟩ => ?_⟩
    have := Nat.dvd_gcd a b
    rw [h3] at this
    exact hq.one_lt.ne' (Nat.dvd_one.1 this)
  exact_mod_cast card_le_card this

lemma bad_bound : ∃ (C : ℝ) (q0 : ℕ), 0 < C ∧ ∀ z ≥ q0, ∀ N : ℕ, 2^25 ≤ N →
    cE z N ≤ cP N + 1 + PNTg.pc N + C * N * ∑ q ∈ (Ioc z ((Nat.log 2 N)^2)).filter Nat.Prime, gq q + N / (Nat.log 2 N : ℝ) := by
  classical
  obtain ⟨C, q0, hC, hq0, hfew⟩ := SPD.few
  refine ⟨C, q0, hC, fun z hz N hN => ?_⟩
  set L := Nat.log 2 N with hL
  have hL25 : 25 ≤ L := by
    have := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by norm_num)] at this
  have hN0 : 0 < N := by have : 0 < 2^25 := by norm_num
                         omega
  have hLN : 2^L ≤ N := Nat.pow_log_le_self 2 (by omega)
  set A := (Icc 1 N).filter (fun m => PP m)
  set B1 := (Icc 1 N).filter Nat.Prime
  set B2 := ((Ioc z (L^2)).filter Nat.Prime).biUnion (fun q => ((Icc 1 (N / q)).filter (fun n => q ∣ s n)).image (fun n => q * n))
  set B3 := ((Icc 1 (N / L^2)).sigma (fun n => (s n).primeFactors)).image (fun x => x.2 * x.1)
  have hsub : (Icc 1 N).filter (fun m => Good z m) ⊆ A ∪ {1} ∪ B1 ∪ B2 ∪ B3 := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_filter.1 hm
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    simp only [mem_union, mem_singleton]
    by_cases hm1 : m = 1
    · left; left; left; right; exact hm1
    by_cases hco : Nat.Coprime m (s m)
    · left; left; left; left; exact mem_filter.2 ⟨h1, by omega, hco⟩
    obtain ⟨q, hq, hqm, hqs⟩ := Nat.Prime.not_coprime_iff_dvd.1 hco
    have hqz : z < q := by
      by_contra h
      exact h2 q hq (by omega) ⟨hqm, hqs⟩
    obtain ⟨n, rfl⟩ := hqm
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at h3)
    have hqs' : q ∣ s n := by
      rw [s_mul q n hq.one_lt.le hn, s_prime q hq] at hqs
      exact (Nat.dvd_add_right (dvd_refl q)).1 hqs
    by_cases hn1 : n = 1
    · left; left; right
      rw [hn1, mul_one] at h3 h4 ⊢
      exact mem_filter.2 ⟨mem_Icc.2 ⟨h3, h4⟩, hq⟩
    by_cases hqL : q ≤ L^2
    · left; right
      refine mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_Ioc.2 ⟨hqz, hqL⟩, hq⟩, mem_image.2 ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨hn, ?_⟩, hqs'⟩, rfl⟩⟩
      rw [Nat.le_div_iff_mul_le hq.pos, mul_comm]; exact h4
    · right
      refine mem_image.2 ⟨⟨n, q⟩, mem_sigma.2 ⟨mem_Icc.2 ⟨hn, ?_⟩, ?_⟩, rfl⟩
      · rw [Nat.le_div_iff_mul_le (by positivity)]
        calc n * L^2 ≤ n * q := Nat.mul_le_mul_left _ (by omega)
          _ ≤ N := by rw [mul_comm]; exact h4
      · have := s_pos n (by omega)
        exact Nat.mem_primeFactors.2 ⟨hq, hqs', Nat.one_le_iff_ne_zero.1 this⟩
  have hcard : (cE z N) ≤ cP N + 1 + PNTg.pc N + (B2.card : ℝ) + B3.card := by
    have h := card_le_card hsub
    have u1 := card_union_le (A ∪ {1} ∪ B1 ∪ B2) B3
    have u2 := card_union_le (A ∪ {1} ∪ B1) B2
    have u3 := card_union_le (A ∪ {1}) B1
    have u4 := card_union_le A {1}
    rw [card_singleton] at u4
    unfold cE cP PNTg.pc
    have : ((Icc 1 N).filter (fun m => Good z m)).card ≤ A.card + 1 + B1.card + B2.card + B3.card := by omega
    exact_mod_cast this
  have hB2 : (B2.card : ℝ) ≤ C * N * ∑ q ∈ (Ioc z (L^2)).filter Nat.Prime, gq q := by
    have h1 : (B2.card : ℝ) ≤ ∑ q ∈ (Ioc z (L^2)).filter Nat.Prime, (((Icc 1 (N / q)).filter (fun n => q ∣ s n)).card : ℝ) := by
      have := card_biUnion_le (s := (Ioc z (L^2)).filter Nat.Prime) (t := fun q => ((Icc 1 (N / q)).filter (fun n => q ∣ s n)).image (fun n => q * n))
      have h2 := this.trans (sum_le_sum fun q _ => card_image_le)
      exact_mod_cast h2
    refine h1.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨hq3, hq4⟩ := mem_Ioc.1 hq1
    have hroom : 2^(SPD.Jq q) ≤ N / q := by
      rw [Nat.le_div_iff_mul_le hq2.pos]
      exact (big_room L q hL25 hq4 hq2.one_lt.le).trans hLN
    have h3 := hfew q (by omega) (N / q) hroom
    have hl : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq2.one_lt)
    have hq0' : (0:ℝ) < q := by exact_mod_cast hq2.pos
    refine h3.trans ?_
    have h4 : ((N / q : ℕ):ℝ) ≤ N / q := Nat.cast_div_le
    calc C * ((N / q : ℕ):ℝ) / Real.log q ≤ C * (N / q) / Real.log q := by gcongr
      _ = C * N * gq q := by unfold gq; field_simp
  have hB3 : (B3.card : ℝ) ≤ N / (L:ℝ) := by
    have h1 : B3.card ≤ (N / L^2) * L := by
      refine card_image_le.trans ?_
      rw [card_sigma]
      have : ∀ n ∈ Icc 1 (N / L^2), (s n).primeFactors.card ≤ L := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := mem_Icc.1 hn
        rcases Nat.eq_zero_or_pos (s n) with h0 | h0
        · rw [h0]; simp
        · refine (card_pf _ h0).trans (Nat.log_mono_right ?_)
          exact (s_le n hn1).trans (hn2.trans (Nat.div_le_self _ _))
      refine (sum_le_sum this).trans ?_
      simp
    have hLr : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have h2 : ((N / L^2 : ℕ):ℝ) ≤ N / ((L^2 : ℕ):ℝ) := Nat.cast_div_le
    calc (B3.card : ℝ) ≤ ((N / L^2 : ℕ):ℝ) * L := by exact_mod_cast h1
      _ ≤ N / ((L^2 : ℕ):ℝ) * L := by gcongr
      _ = N / L := by push_cast; field_simp
  linarith

lemma loginv : Tendsto (fun N : ℕ => 1 / (Nat.log 2 N : ℝ)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2^b)] with N hN
  have := Nat.log_mono_right (b := 2) hN
  rwa [Nat.log_pow (by norm_num)] at this

theorem cP_lim : Tendsto (fun N : ℕ => cP N / N) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  obtain ⟨C, q0, hC, hbad⟩ := bad_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z1, hz1⟩ := tail (ε / (8 * C)) (by positivity)
  obtain ⟨z2, hz2⟩ := Metric.tendsto_atTop.1 sg_lim (ε/4) (by positivity)
  set z := max (max z1 z2) q0 with hz
  have g1 := hz2 z (by omega)
  have h1 := Metric.tendsto_atTop.1 (cE_lim z) (ε/8) (by positivity)
  obtain ⟨N1, hN1⟩ := h1
  have hsmall : Tendsto (fun N : ℕ => 1 / (N:ℝ) + PNTg.pc N / N + 1 / (Nat.log 2 N : ℝ)) atTop (𝓝 (0 + 0 + 0)) :=
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add PNTg.pc_small).add loginv
  rw [add_zero, add_zero] at hsmall
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hsmall (ε/4) (by positivity)
  refine ⟨max (max N1 N2) (2^25), fun N hN => ?_⟩
  have b1 := hN1 N (by omega)
  have b2 := hN2 N (by omega)
  have hN25 : 2^25 ≤ N := by omega
  have hNp : 0 < N := lt_of_lt_of_le (by norm_num) hN25
  have hN0 : (0:ℝ) < N := by exact_mod_cast hNp
  have b3 := hbad z (by omega) N hN25
  have b4 := hz1 z (by omega) ((Nat.log 2 N)^2)
  have b5 := cP_le z N
  rw [Real.dist_eq] at *
  rw [sub_zero] at b2
  have c1 := abs_lt.1 g1
  have c2 := abs_lt.1 b1
  have c3 := abs_lt.1 b2
  have u1 : cP N / N ≤ cE z N / N := div_le_div_of_nonneg_right b5 hN0.le
  have u2 : cE z N / N ≤ cP N / N + (1 / (N:ℝ) + PNTg.pc N / N + 1 / (Nat.log 2 N : ℝ)) + ε/8 := by
    have h5 : C * N * ∑ q ∈ (Ioc z ((Nat.log 2 N)^2)).filter Nat.Prime, gq q ≤ ε/8 * N := by
      calc C * N * ∑ q ∈ (Ioc z ((Nat.log 2 N)^2)).filter Nat.Prime, gq q ≤ C * N * (ε / (8 * C)) := by gcongr
        _ = ε/8 * N := by field_simp
    rw [div_le_iff₀ hN0]
    have e : (cP N / N + (1 / (N:ℝ) + PNTg.pc N / N + 1 / (Nat.log 2 N : ℝ)) + ε/8) * N = cP N + 1 + PNTg.pc N + N / (Nat.log 2 N : ℝ) + ε/8 * N := by
      field_simp
      ring
    rw [e]; linarith
  rw [abs_lt]
  constructor <;> linarith

open Asymptotics in
theorem nth_lim : (fun n : ℕ => (Nat.nth PP n : ℝ)) ~[atTop] fun n : ℕ => Real.pi ^ 2 / 6 * n := by
  classical
  have hpi := Real.pi_pos
  have hcnt : ∀ N, cP N = (Nat.count PP (N+1) : ℝ) := by
    intro N
    unfold cP
    rw [Nat.count_eq_card_filter_range]
    congr 2
    ext m
    simp only [mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, c⟩
    · rintro ⟨a, c⟩; exact ⟨⟨by have := c.1; omega, by omega⟩, c⟩
  have hinf : (setOf PP).Infinite := by
    intro hfin
    have hb : ∀ N, cP N ≤ (hfin.toFinset.card : ℝ) := by
      intro N
      unfold cP
      have : (Icc 1 N).filter (fun m => PP m) ⊆ hfin.toFinset := fun m hm => by
        rw [Set.Finite.mem_toFinset]; exact (mem_filter.1 hm).2
      exact_mod_cast card_le_card this
    have h0 : Tendsto (fun N : ℕ => cP N / N) atTop (𝓝 0) := by
      refine squeeze_zero (fun N => ?_) (fun N => div_le_div_of_nonneg_right (hb N) (by positivity)) (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      unfold cP; positivity
    have := tendsto_nhds_unique h0 cP_lim
    have : 0 < 6 / Real.pi ^ 2 := by positivity
    linarith
  have hmono := Nat.nth_strictMono hinf
  have htop : Tendsto (Nat.nth PP) atTop atTop := hmono.tendsto_atTop
  have h1 := cP_lim.comp htop
  have h2 : ∀ n, cP (Nat.nth PP n) = n + 1 := by
    intro n
    rw [hcnt, Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.nth_mem_of_infinite hinf n)]
    push_cast; ring
  have h3 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) / (Nat.nth PP n : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
    refine h1.congr fun n => ?_
    simp only [Function.comp]
    rw [h2]
  have h4 := h3.inv₀ (by positivity)
  have h5 : Tendsto (fun n : ℕ => ((n:ℝ) + 1) / n) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine isEquivalent_of_tendsto_one ?_
  have h6 := (h4.mul h5).mul_const (6 / Real.pi ^ 2)
  have e : (6 / Real.pi ^ 2)⁻¹ * 1 * (6 / Real.pi ^ 2) = 1 := by field_simp
  rw [e] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : (n:ℝ) + 1 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [inv_div]
  field_simp
end SPE

theorem OMA.solution : type_of% @OMA.S_oeis_a082300.main := SPE.nth_lim
