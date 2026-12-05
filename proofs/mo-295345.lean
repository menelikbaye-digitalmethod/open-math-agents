import OMAStatements.S_mo_295345

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_295345

/-- The rate `c (1 + t)^2 / t` of the exponential in the `y`-Gamma integral. -/
noncomputable def rr (c t : ℝ) : ℝ := c * (1 + t) ^ 2 / t

/-- The combined integrand of the double integral (complex exponent `s`). -/
noncomputable def GC (c : ℝ) (s : ℂ) (y t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 3 / 2) *
    ((y : ℂ) ^ (s + 1 / 2 - 1) * Complex.exp (-(((rr c t : ℝ) : ℂ) * (y : ℂ))))

/-- The real majorant: the same integrand with the real exponent `σ`. -/
noncomputable def gR (c σ : ℝ) (y t : ℝ) : ℝ :=
  t ^ (σ - 3 / 2) * (y ^ (σ + 1 / 2 - 1) * Real.exp (-(rr c t * y)))

lemma cp (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp (z * ((Real.log x : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le, mul_comm]

lemma rp (x : ℝ) (hx : 0 < x) (z : ℝ) : x ^ z = Real.exp (z * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

lemma tendsto_q : Tendsto (fun t : ℝ => t / (1 + t)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ => 1 - 1 / (1 + t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id))
  rw [sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have h1t : (1:ℝ) + t ≠ 0 := (by linarith : (0:ℝ) < 1 + t).ne'
  field_simp
  ring

/-- Real Beta-type integrand is integrable: antiderivative `(t/(1+t))^(2σ)/(2σ)`. -/
lemma betaR (σ : ℝ) (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => 1 / (1 + t) ^ 2 * (t / (1 + t)) ^ (2 * σ - 1)) (Ioi 0) := by
  have h2 : (0:ℝ) < 2 * σ := by positivity
  have h2' : (2 * σ) ≠ 0 := h2.ne'
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => (t / (1 + t)) ^ (2 * σ) / (2 * σ))
      (1 / (1 + x) ^ 2 * (x / (1 + x)) ^ (2 * σ - 1)) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have h1x : (0:ℝ) < 1 + x := by linarith
    have h1x' : (1 + x) ≠ 0 := h1x.ne'
    have hq : HasDerivAt (fun t : ℝ => t / (1 + t)) ((1 * (1 + x) - x * 1) / (1 + x) ^ 2) x :=
      (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) h1x'
    have hp : HasDerivAt (fun t : ℝ => (t / (1 + t)) ^ (2 * σ) / (2 * σ))
        ((1 * (1 + x) - x * 1) / (1 + x) ^ 2 * (2 * σ) * (x / (1 + x)) ^ (2 * σ - 1) / (2 * σ)) x :=
      (hq.rpow_const (Or.inl (div_pos hx0 h1x).ne')).div_const (2 * σ)
    have hd1 : 1 / (1 + x) ^ 2 * (x / (1 + x)) ^ (2 * σ - 1) =
        (1 * (1 + x) - x * 1) / (1 + x) ^ 2 * (2 * σ) * (x / (1 + x)) ^ (2 * σ - 1) / (2 * σ) := by
      field_simp
      ring
    exact hp.congr_deriv hd1.symm
  have hc : ContinuousWithinAt (fun t : ℝ => (t / (1 + t)) ^ (2 * σ) / (2 * σ)) (Ici 0) 0 := by
    have hq0 : ContinuousAt (fun t : ℝ => t / (1 + t)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    exact ((hq0.rpow_const (Or.inr h2.le)).div_const _).continuousWithinAt
  have hlim : Tendsto (fun t : ℝ => (t / (1 + t)) ^ (2 * σ) / (2 * σ)) atTop
      (𝓝 (1 ^ (2 * σ) / (2 * σ))) :=
    (tendsto_q.rpow_const (Or.inl one_ne_zero)).div_const _
  exact integrableOn_Ioi_deriv_of_nonneg hc hd
    (fun x hx => by have hx0 : (0:ℝ) < x := hx; positivity) hlim

/-- Complex Beta-type integral `∫_0^∞ t^(2s-1) (1+t)^(-(2s+1)) dt = 1/(2s)`. -/
lemma betaC (s : ℂ) (hs : 0 < s.re) :
    ∫ t in Ioi (0:ℝ), 1 / (1 + (t:ℂ)) ^ 2 * ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s - 1) = 1 / (2 * s) := by
  have hre : 0 < (2 * s).re := by simp; linarith
  have hs2 : (2 * s) ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt (fun t : ℝ => ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s) / (2 * s))
      (1 / (1 + (x:ℂ)) ^ 2 * ((x:ℂ) / (1 + (x:ℂ))) ^ (2 * s - 1)) x := by
    intro x hx
    have hx0 : (0:ℝ) < x := hx
    have h1 : (1 + (x:ℂ)) ≠ 0 := by
      have : (1:ℝ) + x ≠ 0 := by positivity
      exact_mod_cast this
    have hq : HasDerivAt (fun z : ℂ => z / (1 + z))
        ((1 * (1 + (x:ℂ)) - (x:ℂ) * 1) / (1 + (x:ℂ)) ^ 2) (x:ℂ) :=
      (hasDerivAt_id' (x:ℂ)).div ((hasDerivAt_id' (x:ℂ)).const_add 1) h1
    have hslit : (x:ℂ) / (1 + (x:ℂ)) ∈ Complex.slitPlane := by
      have e : (x:ℂ) / (1 + (x:ℂ)) = (((x / (1 + x) : ℝ)) : ℂ) := by simp
      rw [e]
      exact Complex.ofReal_mem_slitPlane.2 (by positivity)
    have hp0 : HasDerivAt (fun z : ℂ => (z / (1 + z)) ^ (2 * s) / (2 * s))
        (2 * s * ((x:ℂ) / (1 + (x:ℂ))) ^ (2 * s - 1) *
          ((1 * (1 + (x:ℂ)) - (x:ℂ) * 1) / (1 + (x:ℂ)) ^ 2) / (2 * s)) (x:ℂ) :=
      (hq.cpow_const hslit).div_const (2 * s)
    have hp := hp0.comp_ofReal
    have hd1 : 1 / (1 + (x:ℂ)) ^ 2 * ((x:ℂ) / (1 + (x:ℂ))) ^ (2 * s - 1) =
        2 * s * ((x:ℂ) / (1 + (x:ℂ))) ^ (2 * s - 1) *
          ((1 * (1 + (x:ℂ)) - (x:ℂ) * 1) / (1 + (x:ℂ)) ^ 2) / (2 * s) := by
      field_simp
      ring
    exact hp.congr_deriv hd1.symm
  have hc : ContinuousWithinAt (fun t : ℝ => ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s) / (2 * s)) (Ici 0) 0 := by
    have hq0 : ContinuousAt (fun t : ℝ => (t:ℂ) / (1 + (t:ℂ))) 0 := by
      apply ContinuousAt.div
      · exact Complex.continuous_ofReal.continuousAt
      · exact continuousAt_const.add Complex.continuous_ofReal.continuousAt
      · simp
    have hw : ContinuousAt (fun x : ℂ => x ^ (2 * s))
        ((fun t : ℝ => (t:ℂ) / (1 + (t:ℂ))) 0) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) hre
    exact ((ContinuousAt.comp (f := fun t : ℝ => (t:ℂ) / (1 + (t:ℂ))) (x := 0) hw hq0).div_const
      _).continuousWithinAt
  have hlim : Tendsto (fun t : ℝ => ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s) / (2 * s)) atTop
      (𝓝 (1 / (2 * s))) := by
    have h1 : Tendsto (fun t : ℝ => (t:ℂ) / (1 + (t:ℂ))) atTop (𝓝 1) := by
      have h := (Complex.continuous_ofReal.tendsto (1:ℝ)).comp tendsto_q
      rw [Complex.ofReal_one] at h
      refine h.congr (fun t => ?_)
      simp
    have h2 : Tendsto (fun t : ℝ => ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s)) atTop (𝓝 ((1:ℂ) ^ (2 * s))) :=
      ((continuousAt_cpow_const (a := (1:ℂ)) (b := 2 * s)
        (Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))).tendsto).comp h1
    rw [Complex.one_cpow] at h2
    exact h2.div_const _
  have hint : IntegrableOn
      (fun t : ℝ => 1 / (1 + (t:ℂ)) ^ 2 * ((t:ℂ) / (1 + (t:ℂ))) ^ (2 * s - 1)) (Ioi 0) := by
    refine Integrable.mono' (betaR s.re hs) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0:ℝ) < t := ht
      have e : ((t:ℂ) / (1 + (t:ℂ))) = (((t / (1 + t) : ℝ)) : ℂ) := by simp
      have e2 : ‖1 / (1 + (t:ℂ)) ^ 2‖ = 1 / (1 + t) ^ 2 := by
        have h3 : (1 + (t:ℂ)) = (((1 + t : ℝ)) : ℂ) := by simp
        rw [norm_div, norm_one, norm_pow, h3, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have e4 : (2 * s - 1).re = 2 * s.re - 1 := by simp
      refine le_of_eq ?_
      rw [e, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), e2, e4]
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hint hlim
  rw [key]
  simp [Complex.zero_cpow hs2]

lemma idR (c : ℝ) (hc : 0 < c) (σ t : ℝ) (ht : 0 < t) :
    t ^ (σ - 3 / 2) * (1 / rr c t) ^ (σ + 1 / 2) =
      (c ^ (σ + 1 / 2))⁻¹ * (1 / (1 + t) ^ 2 * (t / (1 + t)) ^ (2 * σ - 1)) := by
  have h1t : (0:ℝ) < 1 + t := by linarith
  have hr : 0 < rr c t := by unfold rr; positivity
  have l1 : Real.log (1 / rr c t) = Real.log t - Real.log c - 2 * Real.log (1 + t) := by
    unfold rr
    rw [one_div_div, Real.log_div ht.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow]
    push_cast
    ring
  have l2 : Real.log (t / (1 + t)) = Real.log t - Real.log (1 + t) :=
    Real.log_div ht.ne' h1t.ne'
  have l3 : (1 + t) ^ 2 = Real.exp (2 * Real.log (1 + t)) := by
    rw [show (2:ℝ) * Real.log (1 + t) = ((2:ℕ):ℝ) * Real.log (1 + t) by norm_num,
      Real.exp_nat_mul, Real.exp_log h1t]
  rw [rp t ht, rp (1 / rr c t) (one_div_pos.2 hr), rp c hc, rp (t / (1 + t)) (div_pos ht h1t),
    l1, l2, l3]
  simp only [one_div, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

lemma idC (c : ℝ) (hc : 0 < c) (s : ℂ) (t : ℝ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 3 / 2) * (1 / ((rr c t : ℝ) : ℂ)) ^ (s + 1 / 2) =
      (((c : ℝ) : ℂ) ^ (s + 1 / 2))⁻¹ *
        (1 / (1 + (t : ℂ)) ^ 2 * ((t : ℂ) / (1 + (t : ℂ))) ^ (2 * s - 1)) := by
  have h1t : (0:ℝ) < 1 + t := by linarith
  have hr : 0 < rr c t := by unfold rr; positivity
  have e1 : (1 : ℂ) / ((rr c t : ℝ) : ℂ) = (((1 / rr c t : ℝ)) : ℂ) := by simp
  have e3 : (t : ℂ) / (1 + (t : ℂ)) = (((t / (1 + t) : ℝ)) : ℂ) := by simp
  have e2 : (1 + (t : ℂ)) = (((1 + t : ℝ)) : ℂ) := by simp
  have l1 : Real.log (1 / rr c t) = Real.log t - Real.log c - 2 * Real.log (1 + t) := by
    unfold rr
    rw [one_div_div, Real.log_div ht.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow]
    push_cast
    ring
  have l2 : Real.log (t / (1 + t)) = Real.log t - Real.log (1 + t) :=
    Real.log_div ht.ne' h1t.ne'
  have l3 : ((1 + t : ℝ) : ℂ) ^ 2 = Complex.exp (2 * ((Real.log (1 + t) : ℝ) : ℂ)) := by
    rw [show (2:ℂ) * ((Real.log (1 + t) : ℝ) : ℂ) = ((2:ℕ):ℂ) * ((Real.log (1 + t) : ℝ) : ℂ) by
      norm_num, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log h1t]
  rw [e1, e3, e2, cp t ht, cp (1 / rr c t) (one_div_pos.2 hr), cp c hc,
    cp (t / (1 + t)) (div_pos ht h1t), l1, l2, l3]
  simp only [one_div, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma yintC (c : ℝ) (hc : 0 < c) (s : ℂ) (hs : 0 < s.re) (t : ℝ) (ht : 0 < t) :
    ∫ y in Ioi (0:ℝ), GC c s y t =
      Complex.Gamma (s + 1 / 2) * (((c : ℝ) : ℂ) ^ (s + 1 / 2))⁻¹ *
        (1 / (1 + (t : ℂ)) ^ 2 * ((t : ℂ) / (1 + (t : ℂ))) ^ (2 * s - 1)) := by
  have hr : 0 < rr c t := by unfold rr; positivity
  have ha : 0 < (s + 1 / 2).re := by simp; linarith
  have key := Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hr
  have hid := idC c hc s t ht
  unfold GC
  rw [integral_const_mul, key]
  calc (t : ℂ) ^ (s - 3 / 2) * ((1 / ((rr c t : ℝ) : ℂ)) ^ (s + 1 / 2) * Complex.Gamma (s + 1 / 2))
      = ((t : ℂ) ^ (s - 3 / 2) * (1 / ((rr c t : ℝ) : ℂ)) ^ (s + 1 / 2)) *
          Complex.Gamma (s + 1 / 2) := by ring
    _ = _ := by rw [hid]; ring

lemma yintR (c : ℝ) (hc : 0 < c) (σ : ℝ) (hσ : 0 < σ) (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun y => gR c σ y t) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), gR c σ y t =
      Real.Gamma (σ + 1 / 2) * (c ^ (σ + 1 / 2))⁻¹ *
        (1 / (1 + t) ^ 2 * (t / (1 + t)) ^ (2 * σ - 1)) := by
  have hr : 0 < rr c t := by unfold rr; positivity
  have ha : 0 < σ + 1 / 2 := by linarith
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hid := idR c hc σ t ht
  have hint : IntegrableOn (fun y : ℝ => y ^ (σ + 1 / 2 - 1) * Real.exp (-(rr c t * y))) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at key
    have hne : (1 / rr c t) ^ (σ + 1 / 2) * Real.Gamma (σ + 1 / 2) ≠ 0 := by positivity
    exact hne key.symm
  constructor
  · unfold gR
    exact Integrable.const_mul hint _
  · unfold gR
    rw [integral_const_mul, key]
    calc t ^ (σ - 3 / 2) * ((1 / rr c t) ^ (σ + 1 / 2) * Real.Gamma (σ + 1 / 2))
        = (t ^ (σ - 3 / 2) * (1 / rr c t) ^ (σ + 1 / 2)) * Real.Gamma (σ + 1 / 2) := by ring
      _ = _ := by rw [hid]; ring

lemma fubR (c : ℝ) (hc : 0 < c) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun p : ℝ × ℝ => gR c σ p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => gR c σ p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply Measurable.aestronglyMeasurable
    unfold gR rr
    fun_prop
  have hnorm : ∀ t ∈ Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), ‖gR c σ y t‖ =
      Real.Gamma (σ + 1 / 2) * (c ^ (σ + 1 / 2))⁻¹ *
        (1 / (1 + t) ^ 2 * (t / (1 + t)) ^ (2 * σ - 1)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    rw [← (yintR c hc σ hσ t ht0).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy0 : (0:ℝ) < y := hy
    have hnn : 0 ≤ gR c σ y t := by unfold gR rr; positivity
    exact Real.norm_of_nonneg hnn
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (yintR c hc σ hσ t ht).1
  · have hb := Integrable.const_mul (betaR σ hσ) (Real.Gamma (σ + 1 / 2) * (c ^ (σ + 1 / 2))⁻¹)
    refine hb.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnorm t ht).symm

lemma fubC (c : ℝ) (hc : 0 < c) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun p : ℝ × ℝ => GC c s p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => GC c s p.1 p.2)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    apply Measurable.aestronglyMeasurable
    unfold GC rr
    fun_prop
  refine Integrable.mono' (fubR c hc s.re hs) hmeas ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
  obtain ⟨hy, ht⟩ := hp
  have hy0 : (0:ℝ) < p.1 := hy
  have ht0 : (0:ℝ) < p.2 := ht
  unfold GC gR
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.norm_cpow_eq_rpow_re_of_pos hy0, Complex.norm_exp]
  simp

lemma orig_eq (m : ℝ) (hm : 0 < m) (s : ℂ) (y t : ℝ) (hy : 0 < y) (ht : 0 < t) :
    Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) * (y : ℂ) ^ (s + 1 / 2) *
      ((t : ℂ) ^ (s - 1 / 2) *
        Complex.exp (-(((t : ℂ) + 1 / (t : ℂ)) * (((2 * Real.pi * |m| * y : ℝ) : ℂ) / 2))) /
          (t : ℂ)) / (y : ℂ) = GC (Real.pi * m) s y t := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1 : (y : ℂ) ^ (s + 1 / 2 - 1) = (y : ℂ) ^ (s + 1 / 2) / (y : ℂ) := by
    rw [Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  have h2 : (t : ℂ) ^ (s - 3 / 2) = (t : ℂ) ^ (s - 1 / 2) / (t : ℂ) := by
    rw [show s - 3 / 2 = (s - 1 / 2) - 1 by ring, Complex.cpow_sub _ _ ht0, Complex.cpow_one]
  have h3 : Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
      Complex.exp (-(((t : ℂ) + 1 / (t : ℂ)) * (((2 * Real.pi * |m| * y : ℝ) : ℂ) / 2))) =
      Complex.exp (-(((rr (Real.pi * m) t : ℝ) : ℂ) * (y : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    rw [abs_of_pos hm]
    unfold rr
    push_cast
    field_simp
    ring
  unfold GC
  rw [h1, h2, ← h3]
  ring

end OMA.P_mo_295345

open OMA.P_mo_295345

theorem OMA.solution : type_of% @OMA.S_mo_295345.main := by
  intro m s hm hs
  have hc : 0 < Real.pi * m := mul_pos Real.pi_pos hm
  have hint := fubC (Real.pi * m) hc s hs
  have hinner : ∀ y ∈ Ioi (0:ℝ),
      Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) * (y : ℂ) ^ (s + 1 / 2) *
        OMA.S_mo_295345.whittakerK (s - 1 / 2) (2 * Real.pi * |m| * y) / (y : ℂ) =
      ∫ t in Ioi (0:ℝ), GC (Real.pi * m) s y t := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy
    unfold OMA.S_mo_295345.whittakerK
    rw [← integral_const_mul, ← integral_div]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => orig_eq m hm s y t hy0 ht)
  have hint2 : IntegrableOn (fun y : ℝ => ∫ t in Ioi (0:ℝ), GC (Real.pi * m) s y t) (Ioi 0) :=
    hint.integral_prod_left
  refine ⟨hint2.congr_fun (fun y hy => (hinner y hy).symm) measurableSet_Ioi, ?_⟩
  calc ∫ y in Ioi (0:ℝ), Complex.exp (-(2 * (Real.pi : ℂ) * (m : ℂ) * (y : ℂ))) *
          (y : ℂ) ^ (s + 1 / 2) * OMA.S_mo_295345.whittakerK (s - 1 / 2) (2 * Real.pi * |m| * y) /
            (y : ℂ)
      = ∫ y in Ioi (0:ℝ), ∫ t in Ioi (0:ℝ), GC (Real.pi * m) s y t :=
        setIntegral_congr_fun measurableSet_Ioi hinner
    _ = ∫ t in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), GC (Real.pi * m) s y t := integral_integral_swap hint
    _ = ∫ t in Ioi (0:ℝ), Complex.Gamma (s + 1 / 2) * (((Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2))⁻¹ *
          (1 / (1 + (t : ℂ)) ^ 2 * ((t : ℂ) / (1 + (t : ℂ))) ^ (2 * s - 1)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t ht => yintC (Real.pi * m) hc s hs t ht)
    _ = Complex.Gamma (s + 1 / 2) * (((Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2))⁻¹ * (1 / (2 * s)) := by
        rw [integral_const_mul, betaC s hs]
    _ = Complex.Gamma (s + 1 / 2) / (2 * s * ((Real.pi * m : ℝ) : ℂ) ^ (s + 1 / 2)) := by
        ring
