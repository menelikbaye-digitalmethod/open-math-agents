import OMAStatements.S_mo_481049

open OMA.S_mo_481049 Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory

namespace TimeInvertedGrowth

theorem inverted_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ → Ω → ℝ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : cov[B s⁻¹, B t⁻¹; μ] = min s⁻¹ t⁻¹) :
    cov[fun ω => s*B s⁻¹ ω, fun ω => t*B t⁻¹ ω; μ] = min s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right, h]
  rcases le_total s t with hst | hts
  · have hI : t⁻¹ ≤ s⁻¹ := inv_anti₀ hs hst
    rw [min_eq_right hI, min_eq_left hst]
    field_simp
  · have hI : s⁻¹ ≤ t⁻¹ := inv_anti₀ ht hts
    rw [min_eq_left hI, min_eq_right hts]
    field_simp

theorem restriction_reversal (W : ℝ → ℝ) (T rate : ℝ) (hT : 0 < T) :
    (∀ s : ℝ, 0 < s → s ≤ T → rate*s ≤ W s) ↔
      ∀ t : ℝ, T⁻¹ ≤ t → rate ≤ t*W t⁻¹ := by
  constructor
  · intro h t ht
    have ht0 : 0 < t := (inv_pos.mpr hT).trans_le ht
    have hle : t⁻¹ ≤ T := by
      simpa using inv_anti₀ (inv_pos.mpr hT) ht
    have H := mul_le_mul_of_nonneg_left (h t⁻¹ (inv_pos.mpr ht0) hle) ht0.le
    rwa [show t*(rate*t⁻¹) = rate by field_simp] at H
  · intro h s hs hST
    have hinv : T⁻¹ ≤ s⁻¹ := inv_anti₀ hs hST
    have H := mul_le_mul_of_nonneg_left (h s⁻¹ hinv) hs.le
    rwa [inv_inv, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm s rate] at H

theorem tilted_tail (k a : ℝ) (hk : 0 < k) (ha : 0 < a) :
    (∫ u in Ioi a, tiltedKernel k a u) / Gamma (k+1) =
      (∫ u in Ioi a, exp (-u)*u^(k-1)) / Gamma k := by
  let F := fun u : ℝ => exp (-u)*(u^k-a^k)
  let pl := fun u : ℝ => k*(exp (-u)*u^(k-1))
  let g := fun u : ℝ => exp (-u)*u^k - a^k*exp (-u)
  have he (u : ℝ) (hu : 0 < u) : tiltedKernel k a u = g u := by
    unfold tiltedKernel
    dsimp [g]
    rw [div_rpow ha.le hu.le]
    field_simp [(rpow_pos_of_pos hu k).ne']
  have hExp : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi a) := by
    have hbase := (GammaIntegral_convergent (s := 1) (by norm_num)).mono_set
      (show Ioi a ⊆ Ioi (0:ℝ) from fun u hu => ha.trans hu)
    simpa using hbase
  have hg1 : IntegrableOn (fun u : ℝ => exp (-u)*u^k) (Ioi a) := by
    have hbase := (GammaIntegral_convergent (s := k+1) (by linarith : 0 < k+1)).mono_set
      (show Ioi a ⊆ Ioi (0:ℝ) from fun u hu => ha.trans hu)
    simpa using hbase
  have hg : IntegrableOn g (Ioi a) := hg1.sub (hExp.const_mul (a^k))
  have hp1 : IntegrableOn (fun u : ℝ => exp (-u)*u^(k-1)) (Ioi a) :=
    (GammaIntegral_convergent hk).mono_set (fun u hu => ha.trans hu)
  have hp : IntegrableOn pl (Ioi a) := hp1.const_mul k
  have hDer (u : ℝ) (hu : u ∈ Ici a) : HasDerivAt F (pl u-g u) u := by
    have huz : u ≠ 0 := (ha.trans_le hu).ne'
    have hneg : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-u)) u := by
      convert ((hasDerivAt_id u).neg.exp) using 1 <;> simp [id]
    have hpow := (hasDerivAt_rpow_const (p := k) (Or.inl huz)).sub_const (a^k)
    have h := hneg.mul hpow
    convert h using 1 <;> first | rfl | (dsimp [pl,g]; ring)
  have ht1 : Tendsto (fun u : ℝ => exp (-u)*u^k) atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k 1 zero_lt_one
  have ht2 : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ht : Tendsto F atTop (𝓝 0) := by
    have H := ht1.sub (tendsto_const_nhds.mul ht2 : Tendsto
      (fun u : ℝ => a^k*exp (-u)) atTop (𝓝 (a^k*0)))
    convert H using 1 <;> first | rfl | (ext u; dsimp [F]; ring) | ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hDer (hp.sub hg) ht
  change (∫ u, pl u-g u ∂volume.restrict (Ioi a)) = 0-F a at hI
  rw [integral_sub hp hg] at hI
  have hf0 : F a = 0 := by simp [F]
  rw [hf0, sub_zero, sub_eq_zero] at hI
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => he u (ha.trans hu)), ← hI]
  rw [show (∫ u in Ioi a, pl u) = k*(∫ u in Ioi a, exp (-u)*u^(k-1)) from
    integral_const_mul k _]
  rw [Gamma_add_one hk.ne']
  have hG := (Gamma_pos_of_pos hk).ne'
  field_simp

end TimeInvertedGrowth

theorem OMA.solution : type_of% @OMA.S_mo_481049.main := by
  refine ⟨?_, TimeInvertedGrowth.restriction_reversal, TimeInvertedGrowth.tilted_tail⟩
  intro Ω _ μ B s t hs ht h
  exact TimeInvertedGrowth.inverted_covariance μ B s t hs ht h
