import OMAStatements.S_mo_37658
import Mathlib

open MeasureTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37658.main) := by
  rintro ⟨ψ, h⟩
  set μ : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hμ
  set g : ℝ → ℂ := fun t => ψ t / ((t:ℂ) + 1) with hgdef
  have hg : Integrable g μ := by
    by_contra hni
    have h1 := h 1 one_pos
    simp only [Complex.ofReal_one] at h1
    rw [integral_undef hni] at h1
    exact Complex.exp_ne_zero _ h1.symm
  set F : ℂ → ℝ → ℂ := fun z t => g t * ((t:ℂ) + 1) * ((t:ℂ) + z)⁻¹ with hF
  set S : ℂ → ℂ := fun z => ∫ t, F z t ∂μ with hS
  have hFm : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    (hg.1.mul (by fun_prop : Measurable fun t:ℝ => ((t:ℂ)+1)).aestronglyMeasurable).mul
      (by fun_prop : Measurable fun t:ℝ => ((t:ℂ)+z)⁻¹).aestronglyMeasurable
  have hSy : ∀ y : ℝ, 0 < y → S y = Complex.exp (-(y:ℂ)) := by
    intro y hy
    rw [← h y hy]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht' : (0:ℝ) < t := ht
    have h1 : (t:ℂ) + 1 ≠ 0 := by
      have : ((t + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    have h2 : (t:ℂ) + y ≠ 0 := by
      have : ((t + y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
      simpa using this
    simp only [hF, hgdef]
    field_simp
  have n1 : ∀ t : ℝ, 0 < t → ‖(t:ℂ) + 1‖ = t + 1 := by
    intro t ht
    have : (t:ℂ) + 1 = ((t+1:ℝ):ℂ) := by push_cast <;> ring
    rw [this, Complex.norm_of_nonneg (by linarith)]
  have nre : ∀ (z : ℂ) (t : ℝ), t + z.re ≤ ‖(t:ℂ) + z‖ := by
    intro z t
    have := Complex.abs_re_le_norm ((t:ℂ) + z)
    have h' : ((t:ℂ) + z).re = t + z.re := by simp
    rw [h'] at this
    exact (le_abs_self _).trans this
  have nim : ∀ (z : ℂ) (t : ℝ), |z.im| ≤ ‖(t:ℂ) + z‖ := by
    intro z t
    have := Complex.abs_im_le_norm ((t:ℂ) + z)
    have h' : ((t:ℂ) + z).im = z.im := by simp
    rwa [h'] at this
  have nF : ∀ z t, 0 < t → ‖F z t‖ = ‖g t‖ * (t + 1) / ‖(t:ℂ) + z‖ := by
    intro z t ht
    simp only [hF, norm_mul, norm_inv, n1 t ht] <;> ring
  have hFb : ∀ z : ℂ, ∀ c : ℝ, 0 < c → c ≤ z.re → ∀ t : ℝ, 0 < t →
      ‖F z t‖ ≤ ‖g t‖ * (1 + 1 / c) := by
    intro z c hc hz t ht
    rw [nF z t ht]
    have hN : t + c ≤ ‖(t:ℂ) + z‖ := (nre z t).trans' (by linarith)
    have hq : (t + 1) / ‖(t:ℂ) + z‖ ≤ 1 + 1 / c := by
      rw [div_le_iff₀ (by linarith)]
      have : (t + 1) ≤ (1 + 1/c) * (t + c) := by
        rw [add_mul, one_div, inv_mul_eq_div, add_div, div_self hc.ne']
        have : 0 ≤ t / c := by positivity
        nlinarith
      nlinarith [div_pos one_pos hc]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have aeIoi : ∀ᵐ t ∂μ, 0 < t := by
    rw [hμ]; exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ht
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hSd : DifferentiableOn ℂ S U := by
    intro z0 hz0
    have hz0' : 0 < z0.re := hz0
    set c := z0.re / 2 with hc
    have hcpos : 0 < c := by positivity
    set K := (c + 1) / c ^ 2 with hK
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := z0)
      (F := F) (F' := fun z t => g t * ((t:ℂ) + 1) * (-1 / ((t:ℂ) + z) ^ 2))
      (bound := fun t => ‖g t‖ * K) (Metric.ball_mem_nhds z0 hcpos)
      (Eventually.of_forall fun z => hFm z) ?_ ?_ ?_ ?_ ?_
    · exact key.2.differentiableAt.differentiableWithinAt
    · exact Integrable.mono' (hg.norm.mul_const (1 + 1 / z0.re)) (hFm z0)
        (aeIoi.mono fun t ht => hFb z0 z0.re hz0' le_rfl t ht)
    · exact (hg.1.mul (by fun_prop : Measurable fun t:ℝ => ((t:ℂ)+1)).aestronglyMeasurable).mul
        (by fun_prop : Measurable fun t:ℝ => (-1:ℂ) / ((t:ℂ)+z0)^2).aestronglyMeasurable
    · refine aeIoi.mono fun t ht z hz => ?_
      have hzre : c ≤ z.re := by
        have h1 : ‖z - z0‖ < c := by simpa [dist_eq_norm] using hz
        have h2 := Complex.abs_re_le_norm (z - z0)
        rw [Complex.sub_re] at h2
        have := neg_abs_le (z.re - z0.re)
        linarith
      have hN : t + c ≤ ‖(t:ℂ) + z‖ := (nre z t).trans' (by linarith)
      have hNp : 0 < ‖(t:ℂ) + z‖ := by linarith
      simp only [norm_mul, norm_div, norm_neg, norm_one, norm_pow, n1 t ht]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [hK, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (t + c) ^ 2 ≤ ‖(t:ℂ) + z‖ ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
      have : (t + 1) * c ^ 2 ≤ (c + 1) * (t + c) ^ 2 := by nlinarith [mul_pos ht hcpos]
      nlinarith
    · exact hg.norm.mul_const _
    · refine aeIoi.mono fun t ht z hz => ?_
      have hzre : 0 < z.re := by
        have h1 : ‖z - z0‖ < c := by simpa [dist_eq_norm] using hz
        have h2 := Complex.abs_re_le_norm (z - z0)
        rw [Complex.sub_re] at h2
        have := neg_abs_le (z.re - z0.re)
        linarith
      have hne : (t:ℂ) + z ≠ 0 := by
        intro h0
        have := nre z t
        rw [h0, norm_zero] at this
        linarith
      have := (((hasDerivAt_id' z).const_add (t:ℂ)).inv hne).const_mul (g t * ((t:ℂ) + 1))
      exact this
  have hEd : DifferentiableOn ℂ (fun z => Complex.exp (-z)) U :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hEq : EqOn S (fun z => Complex.exp (-z)) U := by
    refine (hSd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
      (hEd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (0:ℝ) < (1:ℂ).re by simp) ?_
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1:ℝ)}ᶜ))
        simpa using this
      · simp only [mem_compl_iff, mem_singleton_iff] at hx ⊢
        exact_mod_cast hx
    refine ht.frequently ?_
    have : ∀ᶠ x : ℝ in 𝓝[≠] (1:ℝ), S (x:ℂ) = Complex.exp (-(x:ℂ)) := by
      have : ∀ᶠ x in 𝓝 (1:ℝ), 0 < x := Ioi_mem_nhds one_pos
      exact (eventually_nhdsWithin_of_eventually_nhds this).mono fun x hx => hSy x hx
    exact this.frequently
  -- limit along 1 + n i
  have hlim : Tendsto (fun n : ℕ => S (1 + (n:ℂ) * Complex.I)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n : ℕ => F (1 + (n:ℂ) * Complex.I)) (f := fun _ => (0:ℂ))
      (fun t => ‖g t‖ * (1 + 1 / 1)) (fun n => hFm _) (hg.norm.mul_const _)
      (fun n => aeIoi.mono fun t ht => hFb _ 1 one_pos (by simp) t ht) (aeIoi.mono fun t ht => ?_)
    · rw [integral_zero] at this
      exact this
    · refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (‖g t‖ * (t + 1)))
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [nF _ t ht]
      have him : (n:ℝ) ≤ ‖(t:ℂ) + (1 + (n:ℂ) * Complex.I)‖ := by
        have := nim (1 + (n:ℂ) * Complex.I) t
        simpa using this
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) him
  have hval : ∀ n : ℕ, ‖S (1 + (n:ℂ) * Complex.I)‖ = Real.exp (-1) := by
    intro n
    rw [hEq (show (0:ℝ) < (1 + (n:ℂ) * Complex.I).re by simp)]
    simp [Complex.norm_exp]
  have h2 := hlim.norm
  simp only [hval, norm_zero] at h2
  exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique tendsto_const_nhds h2)
