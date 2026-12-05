import OMAStatements.S_mo_302853

namespace OMA.P_mo_302853

open OMA.S_mo_302853

/-! ### Section 1: Global holomorphic first integral `F (x, y) = exp y * cos x` -/

/-- The global holomorphic first integral `F (x, y) = e^y cos x` of the foliation `𝓕`. -/
noncomputable def F (p : ℂ × ℂ) : ℂ :=
  Complex.exp p.2 * Complex.cos p.1

private lemma continuous_F : Continuous F :=
  (Complex.continuous_exp.comp continuous_snd).mul (Complex.continuous_cos.comp continuous_fst)

private lemma differentiable_F : Differentiable ℂ F :=
  (Complex.differentiable_exp.comp differentiable_snd).mul
    (Complex.differentiable_cos.comp differentiable_fst)

private lemma hasDerivAt_F_comp {c : ℂ → ℂ × ℂ} {u v z : ℂ}
    (h1 : HasDerivAt (fun ζ => (c ζ).1) u z)
    (h2 : HasDerivAt (fun ζ => (c ζ).2) v z) :
    HasDerivAt (F ∘ c) (-Complex.exp (c z).2 * alpha (c z) (u, v)) z := by
  have hexp := (Complex.hasDerivAt_exp (c z).2).comp z h2
  have hcos := (Complex.hasDerivAt_cos (c z).1).comp z h1
  have hmul := hexp.mul hcos
  simp only [Function.comp_apply] at hmul
  have hder : Complex.exp (c z).2 * v * Complex.cos (c z).1 +
      Complex.exp (c z).2 * (-Complex.sin (c z).1 * u) =
      -Complex.exp (c z).2 * alpha (c z) (u, v) := by
    simp only [alpha]
    ring
  rw [hder] at hmul
  exact hmul

private lemma toSpanSingleton_restrict_apply (a b : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) b = a * b := by
  change b • a = a * b
  rw [smul_eq_mul, mul_comm]

private lemma hasDerivWithinAt_F_comp_real {c : ℝ → ℂ × ℂ} {s : Set ℝ} {t : ℝ} {v : ℂ × ℂ}
    (hc : HasDerivWithinAt c v s t) :
    HasDerivWithinAt (F ∘ c) (-Complex.exp (c t).2 * alpha (c t) v) s t := by
  have h1 : HasDerivWithinAt (fun r => (c r).1) v.1 s t :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h2 : HasDerivWithinAt (fun r => (c r).2) v.2 s t :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hc
  have hexp : HasDerivWithinAt (fun r => Complex.exp (c r).2) (Complex.exp (c t).2 * v.2) s t := by
    have h := ((Complex.hasDerivAt_exp (c t).2).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t h2
    rw [toSpanSingleton_restrict_apply] at h
    exact h
  have hcos : HasDerivWithinAt (fun r => Complex.cos (c r).1) (-Complex.sin (c t).1 * v.1) s t := by
    have h := ((Complex.hasDerivAt_cos (c t).1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t h1
    rw [toSpanSingleton_restrict_apply] at h
    exact h
  have hmul := hexp.mul hcos
  have hder : Complex.exp (c t).2 * v.2 * Complex.cos (c t).1 +
      Complex.exp (c t).2 * (-Complex.sin (c t).1 * v.1) =
      -Complex.exp (c t).2 * alpha (c t) v := by
    simp only [alpha]
    ring
  rw [hder] at hmul
  exact hmul

private lemma F_const_of_integral_curve {γ : ℝ → ℂ × ℂ}
    (hdiff : ContDiffOn ℝ 1 γ (Set.Icc 0 1))
    (htan : ∀ t ∈ Set.Icc 0 1, alpha (γ t) (derivWithin γ (Set.Icc 0 1) t) = 0) :
    ∀ t ∈ Set.Icc 0 1, F (γ t) = F (γ 0) := by
  have hFderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (F ∘ γ) 0 (Set.Icc 0 1) t := by
    intro t ht
    have hγ : HasDerivWithinAt γ (derivWithin γ (Set.Icc 0 1) t) (Set.Icc 0 1) t :=
      (hdiff.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have h := hasDerivWithinAt_F_comp_real hγ
    rw [htan t ht, mul_zero] at h
    exact h
  have hdiffF : DifferentiableOn ℝ (F ∘ γ) (Set.Icc 0 1) :=
    fun t ht => (hFderiv t ht).differentiableWithinAt
  have hfderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ (F ∘ γ) (Set.Icc 0 1) t = 0 := by
    intro t ht
    have h := (hFderiv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    rw [h]
    ext
    simp
  intro t ht
  exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiffF hfderiv ht
    (Set.left_mem_Icc.mpr zero_le_one)

private lemma F_hasStrictDerivAt_comp {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D) (hσ : DifferentiableOn ℂ σ D) :
    HasStrictDerivAt (F ∘ σ) (-Complex.exp (σ 0).2 * alpha (σ 0) (deriv σ 0)) 0 := by
  have hFσ : DifferentiableOn ℂ (F ∘ σ) D := differentiable_F.comp_differentiableOn hσ
  have hana : AnalyticAt ℂ (F ∘ σ) 0 := hFσ.analyticAt (hD.mem_nhds h0)
  have hstrict : HasStrictDerivAt (F ∘ σ) (deriv (F ∘ σ) 0) 0 := hana.hasStrictDerivAt
  have hσ0 : HasDerivAt σ (deriv σ 0) 0 := (hσ.differentiableAt (hD.mem_nhds h0)).hasDerivAt
  have h1 : HasDerivAt (fun ζ => (σ ζ).1) (deriv σ 0).1 0 :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hσ0
  have h2 : HasDerivAt (fun ζ => (σ ζ).2) (deriv σ 0).2 0 :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0 hσ0
  have hd : HasDerivAt (F ∘ σ) (-Complex.exp (σ 0).2 * alpha (σ 0) (deriv σ 0)) 0 :=
    hasDerivAt_F_comp h1 h2
  rw [hd.deriv] at hstrict
  exact hstrict

/-! ### Section 2: Explicit local inverse of `Complex.cos` near its zeros -/

private lemma sin_sq_eq_one_of_cos_eq_zero {a : ℂ} (ha : Complex.cos a = 0) :
    Complex.sin a ^ 2 = 1 := by
  have h := Complex.sin_sq_add_cos_sq a
  rw [ha] at h
  simpa using h

private noncomputable def rFun (w : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * Complex.log (1 - w ^ 2))

private noncomputable def psi (a w : ℂ) : ℂ :=
  a - Complex.I * Complex.log (-Complex.I * Complex.sin a * w + rFun w)

private lemma rFun_zero : rFun 0 = 1 := by
  simp [rFun]

private lemma psi_zero (a : ℂ) : psi a 0 = a := by
  simp [psi, rFun_zero]

private lemma rFun_sq {w : ℂ} (hw : 0 < (1 - w ^ 2).re) : rFun w ^ 2 = 1 - w ^ 2 := by
  have hne : 1 - w ^ 2 ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  unfold rFun
  rw [sq, ← Complex.exp_add]
  have hhalf : (1 / 2 : ℂ) * Complex.log (1 - w ^ 2) + (1 / 2 : ℂ) * Complex.log (1 - w ^ 2) =
      Complex.log (1 - w ^ 2) := by ring
  rw [hhalf, Complex.exp_log hne]

private lemma cos_psi_eq {a w : ℂ} (ha : Complex.cos a = 0)
    (hw1 : 0 < (1 - w ^ 2).re)
    (hw2 : 0 < (-Complex.I * Complex.sin a * w + rFun w).re) :
    Complex.cos (psi a w) = w := by
  set s := Complex.sin a
  have hs2 : s ^ 2 = 1 := sin_sq_eq_one_of_cos_eq_zero ha
  set z := -Complex.I * s * w + rFun w
  set z' := Complex.I * s * w + rFun w
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h] at hw2
    simp at hw2
  have hzz' : z * z' = 1 := by
    have hr := rFun_sq hw1
    calc
      z * z' = rFun w ^ 2 + s ^ 2 * w ^ 2 := by
        simp only [z, z']
        ring_nf
        simp [Complex.I_sq]
      _ = (1 - w ^ 2) + 1 * w ^ 2 := by rw [hr, hs2]
      _ = 1 := by ring
  set u := -Complex.I * Complex.log z
  have hIu : Complex.I * u = Complex.log z := by
    simp only [u]
    ring_nf
    simp [Complex.I_sq]
  have hexp_pos : Complex.exp (Complex.I * u) = z := by
    rw [hIu, Complex.exp_log hz_ne]
  have hexp_neg : Complex.exp (-Complex.I * u) = z' := by
    have hmul : Complex.exp (Complex.I * u) * Complex.exp (-Complex.I * u) = 1 := by
      rw [← Complex.exp_add]
      have : Complex.I * u + -Complex.I * u = 0 := by ring
      rw [this, Complex.exp_zero]
    rw [hexp_pos] at hmul
    calc
      Complex.exp (-Complex.I * u) = 1 * Complex.exp (-Complex.I * u) := by ring
      _ = (z' * z) * Complex.exp (-Complex.I * u) := by rw [mul_comm z' z, hzz']
      _ = z' * (z * Complex.exp (-Complex.I * u)) := by ring
      _ = z' * 1 := by rw [hmul]
      _ = z' := by ring
  have hsin_u : Complex.sin u = -s * w := by
    rw [Complex.sin]
    have h1 : u * Complex.I = Complex.I * u := by ring
    have h2 : -u * Complex.I = -Complex.I * u := by ring
    rw [h1, h2, hexp_pos, hexp_neg]
    simp only [z, z']
    ring_nf
    simp [Complex.I_sq]
  have hpsi : psi a w = a + u := by
    simp only [psi, u, z, s]
    ring
  rw [hpsi, Complex.cos_add, ha, zero_mul, zero_sub, hsin_u]
  calc
    -(s * (-s * w)) = s ^ 2 * w := by ring
    _ = 1 * w := by rw [hs2]
    _ = w := by ring

private lemma exists_ball_psi {a : ℂ} (ha : Complex.cos a = 0) :
    ∃ ρ > 0,
      (∀ w ∈ Metric.ball (0 : ℂ) ρ,
        0 < (1 - w ^ 2).re ∧ 0 < (-Complex.I * Complex.sin a * w + rFun w).re) ∧
      DifferentiableOn ℂ (psi a) (Metric.ball (0 : ℂ) ρ) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ρ, Complex.cos (psi a w) = w) := by
  have hcont1 : Continuous (fun w : ℂ => (1 - w ^ 2).re) :=
    Complex.continuous_re.comp (continuous_const.sub (continuous_id.pow 2))
  have hopen1 : IsOpen {w : ℂ | 0 < (1 - w ^ 2).re} :=
    isOpen_lt continuous_const hcont1
  have h01 : (0 : ℂ) ∈ {w : ℂ | 0 < (1 - w ^ 2).re} := by simp
  have hr_diff : DifferentiableOn ℂ rFun {w : ℂ | 0 < (1 - w ^ 2).re} := by
    intro w hw
    have hsub : HasDerivAt (fun ζ : ℂ => 1 - ζ ^ 2) (-2 * w) w := by
      have h := (hasDerivAt_const w (1 : ℂ)).sub (hasDerivAt_pow 2 w)
      have hder : (0 : ℂ) - ↑(2 : ℕ) * w ^ (2 - 1) = -2 * w := by ring_nf
      rw [hder] at h
      exact h
    have hlog := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).comp w hsub
    have hmul := hlog.const_mul (1 / 2 : ℂ)
    exact ((Complex.hasDerivAt_exp _).comp w hmul).differentiableAt.differentiableWithinAt
  have hcont2 : ContinuousOn (fun w : ℂ => (-Complex.I * Complex.sin a * w + rFun w).re)
      {w : ℂ | 0 < (1 - w ^ 2).re} :=
    Complex.continuous_re.comp_continuousOn
      ((continuous_const.mul continuous_id).continuousOn.add hr_diff.continuousOn)
  have hopen2 : IsOpen {w : ℂ | 0 < (1 - w ^ 2).re ∧ 0 < (-Complex.I * Complex.sin a * w + rFun w).re} := by
    have h := hcont2.isOpen_inter_preimage hopen1 (isOpen_Ioi (a := (0 : ℝ)))
    simpa [Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using h
  have h02 : (0 : ℂ) ∈ {w : ℂ | 0 < (1 - w ^ 2).re ∧ 0 < (-Complex.I * Complex.sin a * w + rFun w).re} := by
    simp [rFun_zero]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen2 0 h02
  refine ⟨ρ, hρ, fun w hw => hball hw, ?_, fun w hw => cos_psi_eq ha (hball hw).1 (hball hw).2⟩
  intro w hw
  have h1 : 0 < (1 - w ^ 2).re := (hball hw).1
  have h2 : 0 < (-Complex.I * Complex.sin a * w + rFun w).re := (hball hw).2
  have hball_sub : Metric.ball (0 : ℂ) ρ ⊆ {ζ : ℂ | 0 < (1 - ζ ^ 2).re} :=
    fun ζ hζ => (hball hζ).1
  have hr_at : DifferentiableAt ℂ rFun w :=
    (hr_diff.mono hball_sub).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  have hg_at : DifferentiableAt ℂ (fun ζ => -Complex.I * Complex.sin a * ζ + rFun ζ) w :=
    ((differentiableAt_const _).mul differentiableAt_id).add hr_at
  have hlog_at := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h2))).differentiableAt.comp w hg_at
  exact ((differentiableAt_const a).sub ((differentiableAt_const Complex.I).mul hlog_at)).differentiableWithinAt

private lemma exists_ball_psi_cos {a : ℂ} (ha : Complex.cos a = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hpos : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      0 < (1 - w ^ 2).re ∧ 0 < (-Complex.I * Complex.sin a * w + rFun w).re) :
    ∃ δ > 0, ∀ u ∈ Metric.ball a δ,
      Complex.cos u ∈ Metric.ball (0 : ℂ) ρ ∧ psi a (Complex.cos u) = u := by
  have hopen_cos : IsOpen (Complex.cos ⁻¹' Metric.ball (0 : ℂ) ρ) :=
    Metric.isOpen_ball.preimage Complex.continuous_cos
  have ha_cos : a ∈ Complex.cos ⁻¹' Metric.ball (0 : ℂ) ρ := by
    simp [ha, hρ]
  have hcont_r_on : ContinuousOn rFun (Metric.ball (0 : ℂ) ρ) := by
    intro w hw
    have h1 := (hpos w hw).1
    have hsub_c : ContinuousAt (fun ζ : ℂ => 1 - ζ ^ 2) w :=
      (continuous_const.sub (continuous_id.pow 2)).continuousAt
    have hlog := ContinuousAt.comp (g := Complex.log) (f := fun ζ : ℂ => 1 - ζ ^ 2)
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h1))).continuousAt hsub_c
    have hmul : ContinuousAt (fun ζ : ℂ => (1 / 2 : ℂ) * Complex.log (1 - ζ ^ 2)) w :=
      continuousAt_const.mul hlog
    exact (Complex.continuous_exp.continuousAt.comp (f := fun ζ : ℂ => (1 / 2 : ℂ) * Complex.log (1 - ζ ^ 2))
      hmul).continuousWithinAt
  have hcont_rcos : ContinuousOn (fun u => (rFun (Complex.cos u)).re)
      (Complex.cos ⁻¹' Metric.ball (0 : ℂ) ρ) :=
    Complex.continuous_re.comp_continuousOn
      (hcont_r_on.comp Complex.continuous_cos.continuousOn (Set.mapsTo_preimage _ _))
  have hopen_r : IsOpen {u : ℂ | Complex.cos u ∈ Metric.ball (0 : ℂ) ρ ∧
      0 < (rFun (Complex.cos u)).re} := by
    have h := hcont_rcos.isOpen_inter_preimage hopen_cos (isOpen_Ioi (a := (0 : ℝ)))
    simpa [Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using h
  have hopen_c : IsOpen {u : ℂ | 0 < (Complex.cos (u - a)).re} :=
    isOpen_lt continuous_const
      (Complex.continuous_re.comp (Complex.continuous_cos.comp (continuous_id.sub continuous_const)))
  have hopen_all : IsOpen ({u : ℂ | Complex.cos u ∈ Metric.ball (0 : ℂ) ρ ∧
      0 < (rFun (Complex.cos u)).re} ∩ {u : ℂ | 0 < (Complex.cos (u - a)).re} ∩
      Metric.ball a 1) :=
    (hopen_r.inter hopen_c).inter Metric.isOpen_ball
  have ha_all : a ∈ ({u : ℂ | Complex.cos u ∈ Metric.ball (0 : ℂ) ρ ∧
      0 < (rFun (Complex.cos u)).re} ∩ {u : ℂ | 0 < (Complex.cos (u - a)).re} ∩
      Metric.ball a 1) := by
    simp [ha, hρ, rFun_zero]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_all a ha_all
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have hmem := hball hu
  have hcos_ball : Complex.cos u ∈ Metric.ball (0 : ℂ) ρ := hmem.1.1.1
  have hr_pos : 0 < (rFun (Complex.cos u)).re := hmem.1.1.2
  have hc_pos : 0 < (Complex.cos (u - a)).re := hmem.1.2
  have hdist1 : dist u a < 1 := hmem.2
  refine ⟨hcos_ball, ?_⟩
  set d := u - a
  have hu_eq : u = a + d := by ring
  have hs2 : Complex.sin a ^ 2 = 1 := sin_sq_eq_one_of_cos_eq_zero ha
  have hcos_u : Complex.cos u = -Complex.sin a * Complex.sin d := by
    rw [hu_eq, Complex.cos_add, ha]
    ring
  have hr_sq : rFun (Complex.cos u) ^ 2 = Complex.cos d ^ 2 := by
    rw [rFun_sq (hpos (Complex.cos u) hcos_ball).1, hcos_u]
    have hsc := Complex.sin_sq_add_cos_sq d
    calc
      1 - (-Complex.sin a * Complex.sin d) ^ 2 = 1 - Complex.sin a ^ 2 * Complex.sin d ^ 2 := by ring
      _ = 1 - 1 * Complex.sin d ^ 2 := by rw [hs2]
      _ = Complex.cos d ^ 2 := by linear_combination -hsc
  have hr_eq : rFun (Complex.cos u) = Complex.cos d := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with h | h
    · exact h
    · exfalso
      have : (rFun (Complex.cos u)).re = -(Complex.cos d).re := by
        rw [h]; simp
      linarith
  have harg : -Complex.I * Complex.sin a * Complex.cos u + rFun (Complex.cos u) =
      Complex.exp (Complex.I * d) := by
    rw [hr_eq, hcos_u, mul_comm Complex.I d, Complex.exp_mul_I]
    calc
      -Complex.I * Complex.sin a * (-Complex.sin a * Complex.sin d) + Complex.cos d
          = Complex.cos d + Complex.sin a ^ 2 * Complex.sin d * Complex.I := by ring
      _ = Complex.cos d + 1 * Complex.sin d * Complex.I := by rw [hs2]
      _ = Complex.cos d + Complex.sin d * Complex.I := by ring
  have hnorm_d : ‖d‖ < 1 := by simpa [d, dist_eq_norm] using hdist1
  have hre_bound : |d.re| < Real.pi := by
    have h1 : |d.re| ≤ ‖d‖ := Complex.abs_re_le_norm d
    have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    linarith
  have him_eq : (Complex.I * d).im = d.re := by simp
  have hlog_exp : Complex.log (Complex.exp (Complex.I * d)) = Complex.I * d := by
    apply Complex.log_exp
    · rw [him_eq]; linarith [(abs_lt.mp hre_bound).1]
    · rw [him_eq]; linarith [(abs_lt.mp hre_bound).2]
  unfold psi
  rw [harg, hlog_exp]
  calc
    a - Complex.I * (Complex.I * d) = a - Complex.I ^ 2 * d := by ring
    _ = a - (-1) * d := by rw [Complex.I_sq]
    _ = u := by simp only [d]; ring

/-! ### Section 3: Explicit foliation charts and leaf topology properties -/

private lemma exists_chart_of_cos_ne_zero {p₀ : ℂ × ℂ} (hcos : Complex.cos p₀.1 ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (r δ : ℝ),
      0 < r ∧ 0 < δ ∧
      IsFoliationChart e (Metric.ball p₀.1 r) (Metric.ball (F p₀) δ) ∧
      p₀ ∈ e.source ∧
      e.source ⊆ Metric.ball p₀ ε ∧
      (∀ p ∈ e.source, e p = (p.1, F p)) := by
  set x₀ := p₀.1
  set y₀ := p₀.2
  set c₀ := F p₀
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero y₀) hcos
  set η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε) zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let g : ℂ × ℂ → ℂ := fun q => q.2 * Complex.cos x₀ / (c₀ * Complex.cos q.1)
  have hg_at0 : g (x₀, c₀) = 1 := by
    simp only [g]
    have hdenom : c₀ * Complex.cos x₀ ≠ 0 := mul_ne_zero hc₀_ne hcos
    field_simp [hdenom]
  have hopen_cos : IsOpen {q : ℂ × ℂ | Complex.cos q.1 ≠ 0} :=
    isOpen_ne.preimage (Complex.continuous_cos.comp continuous_fst)
  have hcont_g : ContinuousOn g {q : ℂ × ℂ | Complex.cos q.1 ≠ 0} := by
    refine ((continuous_snd.mul continuous_const).continuousOn).div
      ((continuous_const.mul (Complex.continuous_cos.comp continuous_fst)).continuousOn) ?_
    intro q hq
    exact mul_ne_zero hc₀_ne hq
  have hopen_pos : IsOpen {q : ℂ × ℂ | Complex.cos q.1 ≠ 0 ∧ 0 < (g q).re} := by
    have h := (Complex.continuous_re.comp_continuousOn hcont_g).isOpen_inter_preimage
      hopen_cos (isOpen_Ioi (a := (0 : ℝ)))
    simpa [Set.inter_def, Set.mem_preimage, Set.mem_Ioi] using h
  have hcont_log_g : ContinuousOn (fun q => Complex.log (g q))
      {q : ℂ × ℂ | Complex.cos q.1 ≠ 0 ∧ 0 < (g q).re} := by
    intro q hq
    have hlog : ContinuousAt Complex.log (g q) :=
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hq.2))).continuousAt
    exact hlog.comp_continuousWithinAt ((hcont_g q hq.1).mono (fun _ h => h.1))
  have hopen_good : IsOpen {q : ℂ × ℂ | (Complex.cos q.1 ≠ 0 ∧ 0 < (g q).re) ∧
      ‖Complex.log (g q)‖ < η} := by
    have h := (continuous_norm.comp_continuousOn hcont_log_g).isOpen_inter_preimage
      hopen_pos (isOpen_Iio (a := η))
    simpa [Set.inter_def, Set.mem_preimage, Set.mem_Iio] using h
  have hmem0 : (x₀, c₀) ∈ {q : ℂ × ℂ | (Complex.cos q.1 ≠ 0 ∧ 0 < (g q).re) ∧
      ‖Complex.log (g q)‖ < η} := by
    simp [hcos, hg_at0, hη_pos]
  obtain ⟨ρ, hρ, hball_prod⟩ := Metric.isOpen_iff.mp hopen_good (x₀, c₀) hmem0
  set r : ℝ := min ρ (ε / 2)
  set δ : ℝ := ρ
  have hr_pos : 0 < r := lt_min hρ (half_pos hε)
  have hδ_pos : 0 < δ := hρ
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hVW_good : ∀ q ∈ Metric.ball x₀ r ×ˢ Metric.ball c₀ δ,
      (Complex.cos q.1 ≠ 0 ∧ 0 < (g q).re) ∧ ‖Complex.log (g q)‖ < η := by
    intro q hq
    apply hball_prod
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _), Metric.mem_ball.mp hq.2⟩
  let U : Set (ℂ × ℂ) :=
    {p | p.1 ∈ Metric.ball x₀ r ∧ F p ∈ Metric.ball c₀ δ ∧ p.2 ∈ Metric.ball y₀ η}
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage continuous_fst).inter
      ((Metric.isOpen_ball.preimage continuous_F).inter
        (Metric.isOpen_ball.preimage continuous_snd))
  let toFun : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, F p)
  let invFun : ℂ × ℂ → ℂ × ℂ := fun q => (q.1, y₀ + Complex.log (g q))
  have hF_inv : ∀ q ∈ Metric.ball x₀ r ×ˢ Metric.ball c₀ δ, F (invFun q) = q.2 := by
    intro q hq
    have hgood := hVW_good q hq
    have hg_ne : g q ≠ 0 := by
      intro h
      have := hgood.1.2
      rw [h] at this
      simp at this
    simp only [F, invFun]
    rw [Complex.exp_add, Complex.exp_log hg_ne]
    simp only [g, c₀, F, x₀, y₀]
    have hcos_p0 : Complex.cos p₀.1 ≠ 0 := hcos
    have hcos_q : Complex.cos q.1 ≠ 0 := hgood.1.1
    have hexp_y0 : Complex.exp p₀.2 ≠ 0 := Complex.exp_ne_zero p₀.2
    field_simp [hcos_p0, hcos_q, hexp_y0]
  have hmap_source : Set.MapsTo toFun U (Metric.ball x₀ r ×ˢ Metric.ball c₀ δ) :=
    fun p hp => ⟨hp.1, hp.2.1⟩
  have hmap_target : Set.MapsTo invFun (Metric.ball x₀ r ×ˢ Metric.ball c₀ δ) U := by
    intro q hq
    refine ⟨hq.1, ?_, ?_⟩
    · rw [hF_inv q hq]
      exact hq.2
    · rw [Metric.mem_ball, dist_eq_norm]
      simpa [invFun] using (hVW_good q hq).2
  have hleft_inv : Set.LeftInvOn invFun toFun U := by
    intro p hp
    have hq : toFun p ∈ Metric.ball x₀ r ×ˢ Metric.ball c₀ δ := hmap_source hp
    have hcos_p : Complex.cos p.1 ≠ 0 := (hVW_good (toFun p) hq).1.1
    have hg_val : g (toFun p) = Complex.exp (p.2 - y₀) := by
      simp only [g, toFun, c₀, F, x₀, y₀]
      rw [Complex.exp_sub]
      have hcos_p0 : Complex.cos p₀.1 ≠ 0 := hcos
      have hexp_y0 : Complex.exp p₀.2 ≠ 0 := Complex.exp_ne_zero p₀.2
      field_simp [hcos_p0, hcos_p, hexp_y0]
    have hnorm_dy : ‖p.2 - y₀‖ < η := by
      simpa [Metric.mem_ball, dist_eq_norm] using hp.2.2
    have him_bound : |(p.2 - y₀).im| < Real.pi := by
      have h1 : |(p.2 - y₀).im| ≤ ‖p.2 - y₀‖ := Complex.abs_im_le_norm (p.2 - y₀)
      have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
      linarith
    have hlog_exp : Complex.log (Complex.exp (p.2 - y₀)) = p.2 - y₀ := by
      apply Complex.log_exp
      · linarith [(abs_lt.mp him_bound).1]
      · linarith [(abs_lt.mp him_bound).2]
    ext
    · rfl
    · simp only [invFun, toFun]
      rw [hg_val, hlog_exp]
      ring
  have hright_inv : Set.RightInvOn invFun toFun (Metric.ball x₀ r ×ˢ Metric.ball c₀ δ) := by
    intro q hq
    ext
    · rfl
    · exact hF_inv q hq
  have hdiff_to : DifferentiableOn ℂ toFun U :=
    (differentiable_fst.prodMk differentiable_F).differentiableOn
  have hdiff_inv : DifferentiableOn ℂ invFun (Metric.ball x₀ r ×ˢ Metric.ball c₀ δ) := by
    intro q hq
    have hgood := hVW_good q hq
    have hg_diff : DifferentiableAt ℂ g q := by
      have hnum : DifferentiableAt ℂ (fun ζ : ℂ × ℂ => ζ.2 * Complex.cos x₀) q :=
        differentiableAt_snd.mul (differentiableAt_const _)
      have hcos_at : DifferentiableAt ℂ (fun ζ : ℂ × ℂ => Complex.cos ζ.1) q :=
        (Complex.differentiable_cos.differentiableAt (x := q.1)).comp q differentiableAt_fst
      have hden : DifferentiableAt ℂ (fun ζ : ℂ × ℂ => c₀ * Complex.cos ζ.1) q :=
        (differentiableAt_const c₀).mul hcos_at
      have hinv := (differentiableAt_inv (mul_ne_zero hc₀_ne hgood.1.1)).comp q hden
      have hg_eq : g = (fun ζ : ℂ × ℂ => ζ.2 * Complex.cos x₀) *
          (Inv.inv ∘ fun ζ : ℂ × ℂ => c₀ * Complex.cos ζ.1) := by
        ext ζ
        simp [g, div_eq_mul_inv]
      rw [hg_eq]
      exact hnum.mul hinv
    have hlog_diff :=
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hgood.1.2))).differentiableAt.comp q hg_diff
    exact (differentiableAt_fst.prodMk ((differentiableAt_const y₀).add hlog_diff)).differentiableWithinAt
  let e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := toFun
      invFun := invFun
      source := U
      target := Metric.ball x₀ r ×ˢ Metric.ball c₀ δ
      map_source' := hmap_source
      map_target' := hmap_target
      left_inv' := hleft_inv
      right_inv' := hright_inv
      open_source := hU_open
      open_target := Metric.isOpen_ball.prod Metric.isOpen_ball
      continuousOn_toFun := hdiff_to.continuousOn
      continuousOn_invFun := hdiff_inv.continuousOn }
  refine ⟨e, r, δ, hr_pos, hδ_pos, ?_, ?_, ?_, fun _ _ => rfl⟩
  · refine ⟨Metric.isOpen_ball, ⟨Metric.nonempty_ball.mpr hr_pos, (convex_ball x₀ r).isPreconnected⟩,
      Metric.isOpen_ball, rfl, hdiff_to, hdiff_inv, ?_⟩
    intro z hz w hw
    have hslice_diff :=
      (hdiff_inv.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hz, hw⟩)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const w))
    have h1 : HasDerivAt (fun ζ => (e.symm (ζ, w)).1) (deriv (fun ζ => e.symm (ζ, w)) z).1 z :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
    have h2 : HasDerivAt (fun ζ => (e.symm (ζ, w)).2) (deriv (fun ζ => e.symm (ζ, w)) z).2 z :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
    have hdF := hasDerivAt_F_comp h1 h2
    have hconst : (fun ζ => F (e.symm (ζ, w))) =ᶠ[nhds z] fun _ => w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
      exact hF_inv (ζ, w) ⟨hζ, hw⟩
    have hd0 : HasDerivAt (fun ζ => F (e.symm (ζ, w))) 0 z :=
      (hasDerivAt_const z w).congr_of_eventuallyEq hconst
    have heq := hdF.unique hd0
    have hexp_ne : -Complex.exp (e.symm (z, w)).2 ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp heq).resolve_left hexp_ne
  · exact ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hη_pos⟩
  · intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans (Metric.mem_ball.mp hp.1) hr_lt_ε, lt_trans (Metric.mem_ball.mp hp.2.2) hη_lt_ε⟩

private lemma exists_chart_of_cos_eq_zero {p₀ : ℂ × ℂ} (hcos : Complex.cos p₀.1 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (r δ : ℝ),
      0 < r ∧ 0 < δ ∧
      IsFoliationChart e (Metric.ball p₀.2 r) (Metric.ball (0 : ℂ) δ) ∧
      p₀ ∈ e.source ∧
      e.source ⊆ Metric.ball p₀ ε ∧
      (∀ p ∈ e.source, e p = (p.2, F p)) := by
  set x₀ := p₀.1
  set y₀ := p₀.2
  obtain ⟨ρ, hρ, hpos, hpsi_diff, hcos_psi⟩ := exists_ball_psi hcos
  obtain ⟨δ₁, hδ₁, hpsi_cos⟩ := exists_ball_psi_cos hcos hρ hpos
  set η : ℝ := min (ε / 2) δ₁
  have hη_pos : 0 < η := lt_min (half_pos hε) hδ₁
  have hη_le_δ₁ : η ≤ δ₁ := min_le_right _ _
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let h : ℂ × ℂ → ℂ := fun q => Complex.exp (-q.1) * q.2
  have hh_cont : Continuous h :=
    (Complex.continuous_exp.comp continuous_fst.neg).mul continuous_snd
  have hopen1 : IsOpen {q : ℂ × ℂ | h q ∈ Metric.ball (0 : ℂ) ρ} :=
    Metric.isOpen_ball.preimage hh_cont
  have hcont_psi_h : ContinuousOn (fun q => psi x₀ (h q)) {q : ℂ × ℂ | h q ∈ Metric.ball (0 : ℂ) ρ} :=
    hpsi_diff.continuousOn.comp hh_cont.continuousOn (Set.mapsTo_preimage _ _)
  have hopen_good : IsOpen {q : ℂ × ℂ | h q ∈ Metric.ball (0 : ℂ) ρ ∧
      psi x₀ (h q) ∈ Metric.ball x₀ η} := by
    have h' := hcont_psi_h.isOpen_inter_preimage hopen1 (Metric.isOpen_ball (x := x₀) (ε := η))
    simpa [Set.inter_def, Set.mem_preimage] using h'
  have hmem0 : (y₀, (0 : ℂ)) ∈ {q : ℂ × ℂ | h q ∈ Metric.ball (0 : ℂ) ρ ∧
      psi x₀ (h q) ∈ Metric.ball x₀ η} := by
    simp [h, hρ, psi_zero, hη_pos]
  obtain ⟨ρ', hρ', hball_prod⟩ := Metric.isOpen_iff.mp hopen_good (y₀, 0) hmem0
  set r : ℝ := min ρ' (ε / 2)
  set δ : ℝ := ρ'
  have hr_pos : 0 < r := lt_min hρ' (half_pos hε)
  have hδ_pos : 0 < δ := hρ'
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hVW_good : ∀ q ∈ Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ,
      h q ∈ Metric.ball (0 : ℂ) ρ ∧ psi x₀ (h q) ∈ Metric.ball x₀ η := by
    intro q hq
    apply hball_prod
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hq.1) (min_le_left _ _), Metric.mem_ball.mp hq.2⟩
  let U : Set (ℂ × ℂ) :=
    {p | p.2 ∈ Metric.ball y₀ r ∧ F p ∈ Metric.ball (0 : ℂ) δ ∧ p.1 ∈ Metric.ball x₀ η}
  have hU_open : IsOpen U :=
    (Metric.isOpen_ball.preimage continuous_snd).inter
      ((Metric.isOpen_ball.preimage continuous_F).inter
        (Metric.isOpen_ball.preimage continuous_fst))
  let toFun : ℂ × ℂ → ℂ × ℂ := fun p => (p.2, F p)
  let invFun : ℂ × ℂ → ℂ × ℂ := fun q => (psi x₀ (h q), q.1)
  have hF_inv : ∀ q ∈ Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ, F (invFun q) = q.2 := by
    intro q hq
    simp only [F, invFun]
    rw [hcos_psi (h q) (hVW_good q hq).1]
    simp only [h]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hmap_source : Set.MapsTo toFun U (Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ) :=
    fun p hp => ⟨hp.1, hp.2.1⟩
  have hmap_target : Set.MapsTo invFun (Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ) U := by
    intro q hq
    refine ⟨hq.1, ?_, (hVW_good q hq).2⟩
    rw [hF_inv q hq]
    exact hq.2
  have hleft_inv : Set.LeftInvOn invFun toFun U := by
    intro p hp
    ext
    · simp only [invFun, toFun, h, F]
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      exact (hpsi_cos p.1 (Metric.ball_subset_ball hη_le_δ₁ hp.2.2)).2
    · rfl
  have hright_inv : Set.RightInvOn invFun toFun (Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ) := by
    intro q hq
    ext
    · rfl
    · exact hF_inv q hq
  have hdiff_to : DifferentiableOn ℂ toFun U :=
    (differentiable_snd.prodMk differentiable_F).differentiableOn
  have hdiff_inv : DifferentiableOn ℂ invFun (Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ) := by
    intro q hq
    have hh_diff : DifferentiableAt ℂ h q :=
      ((Complex.differentiable_exp.comp differentiable_fst.neg).mul differentiable_snd).differentiableAt
    have hpsi_at : DifferentiableAt ℂ (psi x₀) (h q) :=
      hpsi_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hVW_good q hq).1)
    exact ((hpsi_at.comp q hh_diff).prodMk differentiableAt_fst).differentiableWithinAt
  let e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := toFun
      invFun := invFun
      source := U
      target := Metric.ball y₀ r ×ˢ Metric.ball (0 : ℂ) δ
      map_source' := hmap_source
      map_target' := hmap_target
      left_inv' := hleft_inv
      right_inv' := hright_inv
      open_source := hU_open
      open_target := Metric.isOpen_ball.prod Metric.isOpen_ball
      continuousOn_toFun := hdiff_to.continuousOn
      continuousOn_invFun := hdiff_inv.continuousOn }
  refine ⟨e, r, δ, hr_pos, hδ_pos, ?_, ?_, ?_, fun _ _ => rfl⟩
  · refine ⟨Metric.isOpen_ball, ⟨Metric.nonempty_ball.mpr hr_pos, (convex_ball y₀ r).isPreconnected⟩,
      Metric.isOpen_ball, rfl, hdiff_to, hdiff_inv, ?_⟩
    intro z hz w hw
    have hslice_diff :=
      (hdiff_inv.differentiableAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hz, hw⟩)).comp z
        (differentiableAt_id.prodMk (differentiableAt_const w))
    have h1 : HasDerivAt (fun ζ => (e.symm (ζ, w)).1) (deriv (fun ζ => e.symm (ζ, w)) z).1 z :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
    have h2 : HasDerivAt (fun ζ => (e.symm (ζ, w)).2) (deriv (fun ζ => e.symm (ζ, w)) z).2 z :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hslice_diff.hasDerivAt
    have hdF := hasDerivAt_F_comp h1 h2
    have hconst : (fun ζ => F (e.symm (ζ, w))) =ᶠ[nhds z] fun _ => w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with ζ hζ
      exact hF_inv (ζ, w) ⟨hζ, hw⟩
    have hd0 : HasDerivAt (fun ζ => F (e.symm (ζ, w))) 0 z :=
      (hasDerivAt_const z w).congr_of_eventuallyEq hconst
    have heq := hdF.unique hd0
    have hexp_ne : -Complex.exp (e.symm (z, w)).2 ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp heq).resolve_left hexp_ne
  · refine ⟨Metric.mem_ball_self hr_pos, ?_, Metric.mem_ball_self hη_pos⟩
    simp [F, x₀, hcos, hδ_pos]
  · intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans (Metric.mem_ball.mp hp.2.2) hη_lt_ε, lt_trans (Metric.mem_ball.mp hp.1) hr_lt_ε⟩

private lemma exists_plaque_in_level_and_ball (p₀ : ℂ × ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Set (ℂ × ℂ), IsPlaque P ∧ p₀ ∈ P ∧ P ⊆ F ⁻¹' {F p₀} ∧ P ⊆ Metric.ball p₀ ε := by
  by_cases hcos : Complex.cos p₀.1 = 0
  · obtain ⟨e, r, δ, hr, hδ, hchart, hp₀, hsub, heq⟩ := exists_chart_of_cos_eq_zero hcos hε
    refine ⟨e.symm '' (Metric.ball p₀.2 r ×ˢ {0}), ⟨e, _, _, 0, hchart, Metric.mem_ball_self hδ, rfl⟩,
      ?_, ?_, ?_⟩
    · refine ⟨(p₀.2, 0), ⟨Metric.mem_ball_self hr, rfl⟩, ?_⟩
      have hFp₀ : F p₀ = 0 := by simp [F, hcos]
      rw [← hFp₀, ← heq p₀ hp₀, e.left_inv hp₀]
    · rintro p ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_mem : q ∈ e.target := by
        rw [hchart.2.2.2.1]
        exact ⟨hq1, by rw [Set.mem_singleton_iff.mp hq2]; exact Metric.mem_ball_self hδ⟩
      have hp_src : e.symm q ∈ e.source := e.map_target hq_mem
      have h1 := heq (e.symm q) hp_src
      rw [e.right_inv hq_mem] at h1
      have hF_eq : F (e.symm q) = q.2 := (Prod.ext_iff.mp h1).2.symm
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hF_eq, Set.mem_singleton_iff.mp hq2]
      simp [F, hcos]
    · rintro p ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_mem : q ∈ e.target := by
        rw [hchart.2.2.2.1]
        exact ⟨hq1, by rw [Set.mem_singleton_iff.mp hq2]; exact Metric.mem_ball_self hδ⟩
      exact hsub (e.map_target hq_mem)
  · obtain ⟨e, r, δ, hr, hδ, hchart, hp₀, hsub, heq⟩ := exists_chart_of_cos_ne_zero hcos hε
    refine ⟨e.symm '' (Metric.ball p₀.1 r ×ˢ {F p₀}),
      ⟨e, _, _, F p₀, hchart, Metric.mem_ball_self hδ, rfl⟩, ?_, ?_, ?_⟩
    · refine ⟨(p₀.1, F p₀), ⟨Metric.mem_ball_self hr, rfl⟩, ?_⟩
      rw [← heq p₀ hp₀, e.left_inv hp₀]
    · rintro p ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_mem : q ∈ e.target := by
        rw [hchart.2.2.2.1]
        exact ⟨hq1, by rw [Set.mem_singleton_iff.mp hq2]; exact Metric.mem_ball_self hδ⟩
      have hp_src : e.symm q ∈ e.source := e.map_target hq_mem
      have h1 := heq (e.symm q) hp_src
      rw [e.right_inv hq_mem] at h1
      have hF_eq : F (e.symm q) = q.2 := (Prod.ext_iff.mp h1).2.symm
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hF_eq, Set.mem_singleton_iff.mp hq2]
    · rintro p ⟨q, ⟨hq1, hq2⟩, rfl⟩
      have hq_mem : q ∈ e.target := by
        rw [hchart.2.2.2.1]
        exact ⟨hq1, by rw [Set.mem_singleton_iff.mp hq2]; exact Metric.mem_ball_self hδ⟩
      exact hsub (e.map_target hq_mem)

private lemma isOpen_leafTopology_preimage_F (c : ℂ) :
    @IsOpen (ℂ × ℂ) leafTopology (F ⁻¹' {c}) := by
  let _ : TopologicalSpace (ℂ × ℂ) := leafTopology
  rw [isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  obtain ⟨P, hP, hp₀P, hPF, _⟩ := exists_plaque_in_level_and_ball p₀ zero_lt_one
  refine ⟨P, ?_, TopologicalSpace.isOpen_generateFrom_of_mem hP, hp₀P⟩
  have hc : F p₀ = c := hp₀
  rw [hc] at hPF
  exact hPF

private lemma leaf_subset_level_set (p₀ : ℂ × ℂ) : leaf p₀ ⊆ F ⁻¹' {F p₀} := by
  let _ : TopologicalSpace (ℂ × ℂ) := leafTopology
  have hopen : IsOpen (F ⁻¹' {F p₀}) := isOpen_leafTopology_preimage_F (F p₀)
  have hclosed : IsClosed (F ⁻¹' {F p₀}) := by
    rw [← isOpen_compl_iff]
    have heq : (F ⁻¹' {F p₀})ᶜ = ⋃ (c : {c : ℂ // c ≠ F p₀}), F ⁻¹' {c.1} := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Subtype.exists]
      exact ⟨fun h => ⟨F p, h, rfl⟩, fun ⟨c, hc, hpc⟩ => hpc ▸ hc⟩
    rw [heq]
    exact isOpen_iUnion fun c => isOpen_leafTopology_preimage_F c.1
  exact IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ rfl

private lemma leafTopology_le_eucl : leafTopology ≤ (inferInstance : TopologicalSpace (ℂ × ℂ)) := by
  intro O hO
  let _ : TopologicalSpace (ℂ × ℂ) := leafTopology
  rw [isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO p₀ hp₀
  obtain ⟨P, hP, hp₀P, _, hPball⟩ := exists_plaque_in_level_and_ball p₀ hε
  exact ⟨P, hPball.trans hball, TopologicalSpace.isOpen_generateFrom_of_mem hP, hp₀P⟩

private lemma alpha_ker_dim_one {p u v : ℂ × ℂ} (hu_ne : u ≠ 0)
    (hu : alpha p u = 0) (hv : alpha p v = 0) : ∃ c : ℂ, v = c • u := by
  have hsc := Complex.sin_sq_add_cos_sq p.1
  simp only [alpha] at hu hv
  by_cases hcos : Complex.cos p.1 ≠ 0
  · have hu1 : u.1 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub, neg_eq_zero] at hu
      have hu2 : u.2 = 0 := (mul_eq_zero.mp hu).resolve_left hcos
      exact hu_ne (Prod.ext h0 hu2)
    refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp [hu1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      have h1 : Complex.cos p.1 * u.2 = Complex.sin p.1 * u.1 := by linear_combination -hu
      have h2 : Complex.cos p.1 * v.2 = Complex.sin p.1 * v.1 := by linear_combination -hv
      apply mul_left_cancel₀ hcos
      calc
        Complex.cos p.1 * v.2 = Complex.sin p.1 * v.1 := h2
        _ = (v.1 / u.1) * (Complex.sin p.1 * u.1) := by field_simp [hu1]
        _ = (v.1 / u.1) * (Complex.cos p.1 * u.2) := by rw [h1]
        _ = Complex.cos p.1 * (v.1 / u.1 * u.2) := by ring
  · push Not at hcos
    have hsin : Complex.sin p.1 ≠ 0 := by
      intro h0
      rw [h0, hcos] at hsc
      norm_num at hsc
    have hu2 : u.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, sub_zero] at hu
      have hu1 : u.1 = 0 := (mul_eq_zero.mp hu).resolve_left hsin
      exact hu_ne (Prod.ext hu1 h0)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [hcos, zero_mul, sub_zero] at hu hv
      have hu1 : u.1 = 0 := (mul_eq_zero.mp hu).resolve_left hsin
      have hv1 : v.1 = 0 := (mul_eq_zero.mp hv).resolve_left hsin
      rw [hu1, hv1, mul_zero]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp [hu2]

private lemma fderiv_chart_snd_eq_zero {e : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)} {V W : Set ℂ}
    (hchart : IsFoliationChart e V W) {p : ℂ × ℂ} (hp : p ∈ e.source) {v : ℂ × ℂ}
    (hv : alpha p v = 0) : fderiv ℂ (fun q => (e q).2) p v = 0 := by
  obtain ⟨_, _, _, htarget, hdiff_e, hdiff_symm, htan⟩ := hchart
  have hep : e p ∈ V ×ˢ W := htarget ▸ e.map_source hp
  set z := (e p).1
  set w := (e p).2
  have hz : z ∈ V := hep.1
  have hw : w ∈ W := hep.2
  have hde : HasFDerivAt e (fderiv ℂ e p) p :=
    (hdiff_e.differentiableAt (e.open_source.mem_nhds hp)).hasFDerivAt
  have hdsymm : HasFDerivAt e.symm (fderiv ℂ e.symm (e p)) (e p) :=
    (hdiff_symm.differentiableAt (e.open_target.mem_nhds (e.map_source hp))).hasFDerivAt
  have hcomp : HasFDerivAt (e ∘ e.symm) ((fderiv ℂ e p).comp (fderiv ℂ e.symm (e p))) (e p) := by
    have hde' : HasFDerivAt e (fderiv ℂ e p) (e.symm (e p)) := by
      rwa [e.left_inv hp]
    exact hde'.comp (e p) hdsymm
  have hid : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (e p) := by
    apply (hasFDerivAt_id (e p)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with q hq
    exact e.right_inv hq
  have hcomp_id : (fderiv ℂ e p).comp (fderiv ℂ e.symm (e p)) = ContinuousLinearMap.id ℂ (ℂ × ℂ) :=
    hcomp.unique hid
  set u := deriv (fun ζ => e.symm (ζ, w)) z
  have hu_eq : u = fderiv ℂ e.symm (e p) (1, 0) := by
    have hinj : HasDerivAt (fun ζ : ℂ => (ζ, w)) (1, 0) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z w)
    have hcomp_u : HasDerivAt (fun ζ => e.symm (ζ, w)) (fderiv ℂ e.symm (e p) (1, 0)) z :=
      hdsymm.comp_hasDerivAt z hinj
    exact hcomp_u.deriv
  have hfe_u : fderiv ℂ e p u = (1, 0) := by
    rw [hu_eq]
    have := ContinuousLinearMap.ext_iff.mp hcomp_id (1, 0)
    simpa using this
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hfe_u
    exact one_ne_zero (Prod.ext_iff.mp hfe_u).1.symm
  have hu_alpha : alpha p u = 0 := by
    have h := htan z hz w hw
    have hzw : (z, w) = e p := rfl
    rw [hzw, e.left_inv hp] at h
    exact h
  obtain ⟨c, rfl⟩ := alpha_ker_dim_one hu_ne hu_alpha hv
  have hfsnd : fderiv ℂ (fun q => (e q).2) p =
      (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ e p) :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp p hde).fderiv
  rw [hfsnd]
  simp only [ContinuousLinearMap.comp_apply, map_smul, hfe_u]
  simp

private lemma continuous_to_leafTopology_of_F_eq_one {X : Type*} [TopologicalSpace X]
    {γ : X → ℂ × ℂ} (hcont : Continuous γ) (hF : ∀ t, F (γ t) = 1) :
    @Continuous X (ℂ × ℂ) _ leafTopology γ := by
  rw [continuous_generateFrom_iff]
  rintro P ⟨e, V, W, w₀, hchart, hw₀, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro t₀ ht₀
  have hp₀_mem : γ t₀ ∈ e.symm '' (V ×ˢ {w₀}) := ht₀
  obtain ⟨q₀, ⟨hq₀V, hq₀w⟩, hq₀_eq⟩ := hp₀_mem
  have hp₀_src : γ t₀ ∈ e.source := by
    rw [← hq₀_eq]
    exact e.map_target (hchart.2.2.2.1 ▸ ⟨hq₀V, by rw [Set.mem_singleton_iff.mp hq₀w]; exact hw₀⟩)
  have he_p₀_2 : (e (γ t₀)).2 = w₀ := by
    rw [← hq₀_eq, e.right_inv (hchart.2.2.2.1 ▸ ⟨hq₀V, by rw [Set.mem_singleton_iff.mp hq₀w]; exact hw₀⟩)]
    exact Set.mem_singleton_iff.mp hq₀w
  have hcos_ne : Complex.cos (γ t₀).1 ≠ 0 := by
    intro h0
    have h1 := hF t₀
    simp [F, h0] at h1
  obtain ⟨ε, hε, hball_src⟩ := Metric.isOpen_iff.mp e.open_source (γ t₀) hp₀_src
  obtain ⟨e₀, r₀, δ₀, hr₀, hδ₀, hchart₀, hp₀_src₀, hsub₀, heq₀⟩ :=
    exists_chart_of_cos_ne_zero hcos_ne hε
  refine ⟨γ ⁻¹' e₀.source, ?_, e₀.open_source.preimage hcont, hp₀_src₀⟩
  intro t ht
  have hslice_maps : ∀ z ∈ Metric.ball (γ t₀).1 r₀, e₀.symm (z, 1) ∈ e.source := by
    intro z hz
    have h1 : (z, (1 : ℂ)) ∈ e₀.target := by
      rw [hchart₀.2.2.2.1]
      exact ⟨hz, by rw [hF t₀]; exact Metric.mem_ball_self hδ₀⟩
    exact hball_src (hsub₀ (e₀.map_target h1))
  let ψ : ℂ → ℂ := fun z => (e (e₀.symm (z, 1))).2
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (γ t₀).1 r₀) := by
    intro z hz
    have hmem_t : (z, (1 : ℂ)) ∈ e₀.target := by
      rw [hchart₀.2.2.2.1]
      exact ⟨hz, by rw [hF t₀]; exact Metric.mem_ball_self hδ₀⟩
    have hs1 :=
      (hchart₀.2.2.2.2.2.1.differentiableAt (e₀.open_target.mem_nhds hmem_t)).comp z
        ((differentiableAt_id (𝕜 := ℂ) (x := z)).prodMk (differentiableAt_const (1 : ℂ)))
    have hs2 :=
      differentiableAt_snd.comp _ (hchart.2.2.2.2.1.differentiableAt
        (e.open_source.mem_nhds (hslice_maps z hz)))
    exact (hs2.comp z hs1).differentiableWithinAt
  have hψ_deriv : Set.EqOn (deriv ψ) 0 (Metric.ball (γ t₀).1 r₀) := by
    intro z hz
    have hmem_t : (z, (1 : ℂ)) ∈ e₀.target := by
      rw [hchart₀.2.2.2.1]
      exact ⟨hz, by rw [hF t₀]; exact Metric.mem_ball_self hδ₀⟩
    have hs1 :=
      (hchart₀.2.2.2.2.2.1.differentiableAt (e₀.open_target.mem_nhds hmem_t)).comp z
        ((differentiableAt_id (𝕜 := ℂ) (x := z)).prodMk (differentiableAt_const (1 : ℂ)))
    have hs2 :=
      differentiableAt_snd.comp _ (hchart.2.2.2.2.1.differentiableAt
        (e.open_source.mem_nhds (hslice_maps z hz)))
    have hd := hs2.hasFDerivAt.comp_hasDerivAt z hs1.hasDerivAt
    change HasDerivAt ψ
      (fderiv ℂ (fun q => (e q).2) (e₀.symm (z, 1)) (deriv (fun ζ => e₀.symm (ζ, 1)) z)) z at hd
    rw [hd.deriv]
    apply fderiv_chart_snd_eq_zero hchart (hslice_maps z hz)
    have h1_mem : (1 : ℂ) ∈ Metric.ball (F (γ t₀)) δ₀ := by
      rw [hF t₀]; exact Metric.mem_ball_self hδ₀
    exact hchart₀.2.2.2.2.2.2 z hz 1 h1_mem
  have hψ_const : ∀ z ∈ Metric.ball (γ t₀).1 r₀, ψ z = ψ (γ t₀).1 :=
    fun z hz => Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected hψ_diff hψ_deriv hz (Metric.mem_ball_self hr₀)
  have hγt_eq : γ t = e₀.symm ((γ t).1, 1) := by
    have h1 := heq₀ (γ t) ht
    rw [hF t] at h1
    rw [← h1, e₀.left_inv ht]
  have hγt0_eq : γ t₀ = e₀.symm ((γ t₀).1, 1) := by
    have h1 := heq₀ (γ t₀) hp₀_src₀
    rw [hF t₀] at h1
    rw [← h1, e₀.left_inv hp₀_src₀]
  have hγt_ball : (γ t).1 ∈ Metric.ball (γ t₀).1 r₀ := by
    have hmem := e₀.map_source ht
    rw [hchart₀.2.2.2.1, heq₀ (γ t) ht] at hmem
    exact hmem.1
  have hγt_src : γ t ∈ e.source := by
    rw [hγt_eq]
    exact hslice_maps (γ t).1 hγt_ball
  have he_γt_2 : (e (γ t)).2 = w₀ := by
    calc
      (e (γ t)).2 = ψ (γ t).1 := by conv_lhs => rw [hγt_eq]
      _ = ψ (γ t₀).1 := hψ_const (γ t).1 hγt_ball
      _ = (e (γ t₀)).2 := by conv_rhs => rw [hγt0_eq]
      _ = w₀ := he_p₀_2
  have he_γt_target : e (γ t) ∈ V ×ˢ W := hchart.2.2.2.1 ▸ e.map_source hγt_src
  exact ⟨e (γ t), ⟨he_γt_target.1, Set.mem_singleton_iff.mpr he_γt_2⟩, e.left_inv hγt_src⟩

/-! ### Section 4: Proof that the leaf through `(0, 0)` is not simply connected -/

private noncomputable def xHalf (t : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) * (1 - Complex.exp (4 * Real.pi * Complex.I * t))

private noncomputable def xHalf' (t : ℝ) : ℂ :=
  (Real.pi / 2 : ℂ) * (-4 * Real.pi * Complex.I * Complex.exp (4 * Real.pi * Complex.I * t))

private noncomputable def yHalf (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, Complex.tan (xHalf s) * xHalf' s

private noncomputable def gammaX (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then xHalf t else -xHalf (1 - t)

private noncomputable def gammaY (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then yHalf t else yHalf (1 - t)

private noncomputable def Gamma (t : ℝ) : ℂ × ℂ :=
  (gammaX t, gammaY t)

private lemma xHalf_zero : xHalf 0 = 0 := by
  simp [xHalf]

private lemma xHalf_half : xHalf (1 / 2) = 0 := by
  unfold xHalf
  have harg : (4 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℝ) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_two_pi_mul_I]
  ring

private lemma hasDerivAt_xHalf (t : ℝ) : HasDerivAt xHalf (xHalf' t) t := by
  unfold xHalf xHalf'
  have hlin : HasDerivAt (fun s : ℝ => (4 : ℂ) * Real.pi * Complex.I * (s : ℂ))
      ((4 : ℂ) * Real.pi * Complex.I) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((4 : ℂ) * Real.pi * Complex.I)
    simpa [Complex.ofRealCLM_apply] using h
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (s : ℂ)))
      (Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (t : ℂ)) * ((4 : ℂ) * Real.pi * Complex.I)) t := by
    have h := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    rw [toSpanSingleton_restrict_apply] at h
    exact h
  have hsub := (hasDerivAt_const t (1 : ℂ)).sub hexp
  have hmul := hsub.const_mul (Real.pi / 2 : ℂ)
  have hder : (Real.pi / 2 : ℂ) *
      (0 - Complex.exp ((4 : ℂ) * Real.pi * Complex.I * (t : ℂ)) * ((4 : ℂ) * Real.pi * Complex.I)) =
      (Real.pi / 2 : ℂ) * (-4 * Real.pi * Complex.I * Complex.exp (4 * Real.pi * Complex.I * t)) := by
    ring
  rw [hder] at hmul
  exact hmul

private lemma cos_xHalf_ne_zero (t : ℝ) : Complex.cos (xHalf t) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have hdiff : xHalf t - (Real.pi / 2 : ℂ) = (k : ℂ) * Real.pi := by
    rw [hk]; ring
  have hnorm_lhs : ‖xHalf t - (Real.pi / 2 : ℂ)‖ = Real.pi / 2 := by
    have h1 : xHalf t - (Real.pi / 2 : ℂ) =
        -(Real.pi / 2 : ℂ) * Complex.exp ((4 * Real.pi * t : ℝ) * Complex.I) := by
      unfold xHalf
      push_cast
      ring_nf
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_neg]
    have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
    rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
  have hnorm_rhs : ‖(k : ℂ) * Real.pi‖ = |(k : ℝ)| * Real.pi := by
    rw [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have heq : |(k : ℝ)| * Real.pi = Real.pi / 2 := by
    rw [← hnorm_rhs, ← hdiff, hnorm_lhs]
  have habs : |(k : ℝ)| = 1 / 2 := by
    nlinarith [Real.pi_pos]
  have h2k : (2 * |k| : ℤ) = 1 := by
    have hcast : ((2 * |k| : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcast
  omega

private lemma continuous_integrand_yHalf :
    Continuous (fun s : ℝ => Complex.tan (xHalf s) * xHalf' s) := by
  have hx : Continuous xHalf := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xHalf t).continuousAt
  have hx' : Continuous xHalf' := by
    unfold xHalf'
    exact continuous_const.mul
      (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have htan : Continuous (fun s => Complex.tan (xHalf s)) := by
    have : (fun s => Complex.tan (xHalf s)) = fun s => Complex.sin (xHalf s) / Complex.cos (xHalf s) :=
      funext fun s => Complex.tan_eq_sin_div_cos (xHalf s)
    rw [this]
    exact (Complex.continuous_sin.comp hx).div (Complex.continuous_cos.comp hx) cos_xHalf_ne_zero
  exact htan.mul hx'

private lemma hasDerivAt_yHalf (t : ℝ) :
    HasDerivAt yHalf (Complex.tan (xHalf t) * xHalf' t) t := by
  have hcont := continuous_integrand_yHalf
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

private lemma F_half_eq_one (t : ℝ) : F (xHalf t, yHalf t) = 1 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r => F (xHalf r, yHalf r)) 0 s := by
    intro s
    have hpair : HasDerivAt (fun r => (xHalf r, yHalf r)) (xHalf' s, Complex.tan (xHalf s) * xHalf' s) s :=
      (hasDerivAt_xHalf s).prodMk (hasDerivAt_yHalf s)
    have h := hasDerivWithinAt_F_comp_real (hpair.hasDerivWithinAt (s := Set.univ))
    rw [hasDerivWithinAt_univ] at h
    have hder : -Complex.exp (xHalf s, yHalf s).2 *
        alpha (xHalf s, yHalf s) (xHalf' s, Complex.tan (xHalf s) * xHalf' s) = 0 := by
      simp only [alpha, Complex.tan_eq_sin_div_cos]
      have hc := cos_xHalf_ne_zero s
      field_simp [hc]
      ring
    rw [hder] at h
    exact h
  have hdiff : Differentiable ℝ (fun r => F (xHalf r, yHalf r)) := fun s => (hd s).differentiableAt
  have h0 : ∀ s, deriv (fun r => F (xHalf r, yHalf r)) s = 0 := fun s => (hd s).deriv
  have hconst := is_const_of_deriv_eq_zero hdiff h0 t 0
  rw [hconst]
  simp [F, xHalf_zero, yHalf]

private lemma continuous_Gamma : Continuous Gamma := by
  have hx : Continuous xHalf := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_xHalf t).continuousAt
  have hy : Continuous yHalf := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_yHalf t).continuousAt
  have hgx : Continuous gammaX := by
    unfold gammaX
    refine Continuous.if_le hx (hx.comp (continuous_const.sub continuous_id)).neg
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this, xHalf_half, neg_zero]
  have hgy : Continuous gammaY := by
    unfold gammaY
    refine Continuous.if_le hy (hy.comp (continuous_const.sub continuous_id))
      continuous_id continuous_const ?_
    intro t ht
    rw [ht]
    have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [this]
  exact hgx.prodMk hgy

private lemma F_Gamma_eq_one (t : ℝ) : F (Gamma t) = 1 := by
  unfold Gamma gammaX gammaY
  split_ifs
  · exact F_half_eq_one t
  · simp only [F, Complex.cos_neg]
    exact F_half_eq_one (1 - t)

private lemma Gamma_zero : Gamma 0 = (0, 0) := by
  simp [Gamma, gammaX, gammaY, xHalf_zero, yHalf]

private lemma Gamma_one : Gamma 1 = (0, 0) := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [Gamma, gammaX, gammaY, h1, ↓reduceIte, sub_self, xHalf_zero, neg_zero, yHalf,
    intervalIntegral.integral_same]

private lemma re_sub_gammaX_pos (t : ℝ) :
    0 < ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))).re := by
  have h1 : (Real.pi / 2 : ℂ) - (-xHalf (1 - t)) =
      (Real.pi : ℂ) - (Real.pi / 2 : ℂ) * Complex.exp ((4 * Real.pi * (1 - t) : ℝ) * Complex.I) := by
    unfold xHalf
    push_cast
    ring_nf
  rw [h1]
  have hre : ((Real.pi : ℂ) - (Real.pi / 2 : ℂ) *
      Complex.exp ((4 * Real.pi * (1 - t) : ℝ) * Complex.I)).re =
      Real.pi - (Real.pi / 2) * Real.cos (4 * Real.pi * (1 - t)) := by
    rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcos_le : Real.cos (4 * Real.pi * (1 - t)) ≤ 1 := Real.cos_le_one _
  nlinarith [Real.pi_pos]

private noncomputable def liftLoop (t : ℝ) : ℂ :=
  if t ≤ 1 / 2 then
    Complex.log (Real.pi / 2 : ℂ) + Complex.I * Real.pi + 4 * Real.pi * Complex.I * t
  else
    Complex.log ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))) + 3 * Complex.I * Real.pi

private lemma continuous_liftLoop : Continuous liftLoop := by
  unfold liftLoop
  have h1 : Continuous (fun t : ℝ =>
      Complex.log (Real.pi / 2 : ℂ) + Complex.I * Real.pi + 4 * Real.pi * Complex.I * t) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have h2 : Continuous (fun t : ℝ =>
      Complex.log ((Real.pi / 2 : ℂ) - (-xHalf (1 - t))) + 3 * Complex.I * Real.pi) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hre := re_sub_gammaX_pos t
    have hx : Continuous (fun s : ℝ => (Real.pi / 2 : ℂ) - (-xHalf (1 - s))) :=
      continuous_const.sub ((continuous_iff_continuousAt.mpr fun s =>
        (hasDerivAt_xHalf s).continuousAt).comp (continuous_const.sub continuous_id)).neg
    have hlog := ContinuousAt.comp (g := Complex.log)
      (f := fun s : ℝ => (Real.pi / 2 : ℂ) - (-xHalf (1 - s)))
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).continuousAt
      hx.continuousAt
    exact hlog.add continuous_const.continuousAt
  refine Continuous.if_le h1 h2 continuous_id continuous_const ?_
  intro t ht
  rw [ht]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, xHalf_half, neg_zero, sub_zero]
  push_cast
  ring

private lemma exp_liftLoop (t : ℝ) : Complex.exp (liftLoop t) = gammaX t - Real.pi / 2 := by
  unfold liftLoop gammaX
  split_ifs with hle
  · rw [Complex.exp_add, Complex.exp_add]
    have hpi_ne : (Real.pi / 2 : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
      exact_mod_cast this.ne'
    rw [Complex.exp_log hpi_ne, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    unfold xHalf
    ring
  · have hre := re_sub_gammaX_pos t
    have hne : (Real.pi / 2 : ℂ) - (-xHalf (1 - t)) ≠ 0 := by
      intro h
      rw [h] at hre
      simp at hre
    rw [Complex.exp_add, Complex.exp_log hne]
    have h3 : Complex.exp (3 * Complex.I * Real.pi) = -1 := by
      have : (3 : ℂ) * Complex.I * Real.pi = 2 * Real.pi * Complex.I + Real.pi * Complex.I := by ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I]
      ring
    rw [h3]
    ring

private lemma liftLoop_zero_ne_one : liftLoop 0 ≠ liftLoop 1 := by
  intro h
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [liftLoop, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, h1, sub_self, xHalf_zero,
    neg_zero, sub_zero, Complex.ofReal_zero, mul_zero, add_zero] at h
  have h2 : (2 : ℂ) * Complex.I * Real.pi = 0 := by linear_combination -h
  have hne : (2 : ℂ) * Complex.I * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  exact hne h2

private lemma continuous_fst_leafTopology :
    @Continuous (ℂ × ℂ) ℂ leafTopology _ Prod.fst :=
  @continuous_def (ℂ × ℂ) ℂ leafTopology _ Prod.fst |>.mpr
    fun _ hs => leafTopology_le_eucl _ (hs.preimage continuous_fst)

private lemma not_all_leaves_simply_connected :
    ¬ ∀ L : Set (ℂ × ℂ), IsLeaf L → IsSimplyConnectedLeaf L := by
  intro hall
  have hsc : IsSimplyConnectedLeaf (leaf (0, 0)) := hall (leaf (0, 0)) ⟨(0, 0), rfl⟩
  let _ : TopologicalSpace (ℂ × ℂ) := leafTopology
  let _ : SimplyConnectedSpace (leaf (0, 0)) := hsc
  have hGamma_leaf_cont : Continuous (fun t : unitInterval => Gamma t.1) :=
    (continuous_to_leafTopology_of_F_eq_one continuous_Gamma F_Gamma_eq_one).comp continuous_subtype_val
  have hGamma_mem : ∀ t : unitInterval, Gamma t.1 ∈ leaf (0, 0) := by
    have hconn : IsPreconnected (Set.range (fun t : unitInterval => Gamma t.1)) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image _ hGamma_leaf_cont.continuousOn
    have h0_mem : (0, 0) ∈ Set.range (fun t : unitInterval => Gamma t.1) :=
      ⟨0, by simp [Gamma_zero]⟩
    have hsub : Set.range (fun t : unitInterval => Gamma t.1) ⊆ leaf (0, 0) :=
      hconn.subset_connectedComponent h0_mem
    exact fun t => hsub ⟨t, rfl⟩
  let base : leaf (0, 0) := ⟨(0, 0), mem_connectedComponent⟩
  let γ_path : Path base base :=
    { toFun := fun t => ⟨Gamma t.1, hGamma_mem t⟩
      continuous_toFun := hGamma_leaf_cont.subtype_mk hGamma_mem
      source' := Subtype.ext Gamma_zero
      target' := Subtype.ext Gamma_one }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ_path (Path.refl base)
  have hne_pi2 : ∀ p : leaf (0, 0), p.1.1 - Real.pi / 2 ≠ 0 := by
    intro p hp
    have hF1 : F p.1 = 1 := by
      have h : F p.1 = F (0, 0) := leaf_subset_level_set (0, 0) p.2
      simpa [F] using h
    have hx : p.1.1 = Real.pi / 2 := sub_eq_zero.mp hp
    have hcos0 : Complex.cos p.1.1 = 0 := by
      rw [hx]
      simp [Complex.cos_pi_div_two]
    simp [F, hcos0] at hF1
  let proj : leaf (0, 0) → {z : ℂ // z ≠ 0} :=
    fun p => ⟨p.1.1 - Real.pi / 2, hne_pi2 p⟩
  have hproj_cont : Continuous proj :=
    ((continuous_fst_leafTopology.comp continuous_subtype_val).sub continuous_const).subtype_mk hne_pi2
  let H' : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨proj ∘ H, hproj_cont.comp H.continuous⟩
  let fL : C(unitInterval, ℂ) := ⟨fun t => liftLoop t.1, continuous_liftLoop.comp continuous_subtype_val⟩
  let expCov : ℂ → {z : ℂ // z ≠ 0} := fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩
  have hcov : IsCoveringMap expCov := Complex.isCoveringMap_exp
  have hH0 : ∀ t : unitInterval, H' (0, t) = expCov (fL t) := by
    intro t
    apply Subtype.ext
    change (H (0, t)).1.1 - Real.pi / 2 = Complex.exp (liftLoop t.1)
    rw [H.apply_zero t, exp_liftLoop t.1]
    rfl
  let Hlift : C(unitInterval × unitInterval, ℂ) := hcov.liftHomotopy H' fL hH0
  have hlifts : ∀ s t : unitInterval, expCov (Hlift (s, t)) = H' (s, t) := by
    intro s t
    exact congrFun (hcov.liftHomotopy_lifts H' fL hH0) (s, t)
  have hleft_const : (fun s : unitInterval => Hlift (s, 0)) = fun _ => liftLoop 0 := by
    apply hcov.eq_of_comp_eq (a := (0 : unitInterval))
      (Hlift.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const
    · funext s
      simp only [Function.comp_apply, id_eq, hlifts s 0]
      apply Subtype.ext
      change (H (s, 0)).1.1 - Real.pi / 2 = Complex.exp (liftLoop 0)
      have hHs0 : H (s, 0) = γ_path 0 := H.prop' s 0 (Or.inl rfl)
      rw [hHs0]
      simp only [γ_path, Path.coe_mk_mk, Set.Icc.coe_zero, Gamma_zero, exp_liftLoop, gammaX,
        show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, xHalf_zero]
    · exact hcov.liftHomotopy_zero H' fL hH0 0
  have hright_const : (fun s : unitInterval => Hlift (s, 1)) = fun _ => liftLoop 1 := by
    apply hcov.eq_of_comp_eq (a := (0 : unitInterval))
      (Hlift.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const
    · funext s
      simp only [Function.comp_apply, id_eq, hlifts s 1]
      apply Subtype.ext
      change (H (s, 1)).1.1 - Real.pi / 2 = Complex.exp (liftLoop 1)
      have hHs1 : H (s, 1) = γ_path 1 := H.prop' s 1 (Or.inr rfl)
      rw [hHs1]
      simp only [γ_path, Path.coe_mk_mk, Set.Icc.coe_one, Gamma_one, exp_liftLoop, gammaX,
        show ¬ ((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, sub_self, xHalf_zero, neg_zero]
    · exact hcov.liftHomotopy_zero H' fL hH0 1
  have htop_const : (fun t : unitInterval => Hlift (1, t)) = fun _ => Hlift (1, 0) := by
    apply hcov.eq_of_comp_eq (a := (0 : unitInterval))
      (Hlift.continuous.comp (continuous_const.prodMk continuous_id))
      continuous_const
    · funext t
      simp only [Function.comp_apply, id_eq, hlifts 1 t, hlifts 1 0]
      apply Subtype.ext
      change (H (1, t)).1.1 - Real.pi / 2 = (H (1, 0)).1.1 - Real.pi / 2
      rw [H.apply_one t, H.apply_one 0]
      rfl
    · rfl
  have heq01 : liftLoop 0 = liftLoop 1 := by
    calc
      liftLoop 0 = Hlift (1, 0) := (congrFun hleft_const 1).symm
      _ = Hlift (1, 1) := (congrFun htop_const 1).symm
      _ = liftLoop 1 := congrFun hright_const 1
  exact liftLoop_zero_ne_one heq01

/-! ### Section 5: Every leaf has trivial holonomy -/

private lemma exists_ball_of_compact_Icc {D : Set ℂ} (hD : IsOpen D) (h0 : (0 : ℂ) ∈ D)
    {P : ℝ → ℂ → Prop} (hopen : IsOpen {p : ℝ × ℂ | p.2 ∈ D ∧ P p.1 p.2})
    (hP0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t 0) :
    ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ D ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : ℂ) r, P t z := by
  have htube : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ r > 0, Metric.ball (0 : ℂ) r ⊆ D ∧
        Metric.ball t r ×ˢ Metric.ball (0 : ℂ) r ⊆ {p : ℝ × ℂ | p.2 ∈ D ∧ P p.1 p.2} := by
    intro t ht
    obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hopen (t, 0) ⟨h0, hP0 t ht⟩
    obtain ⟨r2, hr2, hsub2⟩ := Metric.isOpen_iff.mp hD 0 h0
    refine ⟨min r1 r2, lt_min hr1 hr2,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hsub2, ?_⟩
    intro p hp
    apply hsub1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hp.1) (min_le_left _ _),
      lt_of_lt_of_le (Metric.mem_ball.mp hp.2) (min_le_left _ _)⟩
  choose rad hrad_pos hrad_D hrad_sub using htube
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (rad t.1 t.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hrad_pos t ht)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (rad t.1 t.2))
    (fun _ => Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
    have := hs h0I
    simp [hne] at this
  set r : ℝ := s.inf' hs_ne (fun t => rad t.1 t.2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun t _ => hrad_pos t.1 t.2
  obtain ⟨t₀, ht₀s⟩ := hs_ne
  refine ⟨r, hr_pos, (Metric.ball_subset_ball (Finset.inf'_le _ ht₀s)).trans (hrad_D t₀.1 t₀.2), ?_⟩
  intro t ht z hz
  have hmem := hs ht
  simp only [Set.mem_iUnion, exists_prop] at hmem
  obtain ⟨u, hus, htu⟩ := hmem
  have hz' : z ∈ Metric.ball (0 : ℂ) (rad u.1 u.2) :=
    Metric.ball_subset_ball (Finset.inf'_le _ hus) hz
  exact (hrad_sub u.1 u.2 (show (t, z) ∈ Metric.ball u.1 (rad u.1 u.2) ×ˢ Metric.ball (0 : ℂ) (rad u.1 u.2) from ⟨htu, hz'⟩)).2

private def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

private lemma clamp01_mem (s : ℝ) : clamp01 s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le zero_le_one (min_le_left _ _)

private lemma clamp01_eq_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp01 s = s := by
  unfold clamp01
  rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma continuousOn_param_integral {g : ℝ × ℂ → ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hg : ContinuousOn g (Set.Icc 0 1 ×ˢ W)) :
    ContinuousOn (fun p : ℝ × ℂ => ∫ s in (0 : ℝ)..p.1, g (clamp01 s, p.2))
      (Set.Icc 0 1 ×ˢ W) := by
  intro ⟨t₀, z₀⟩ ⟨ht₀, hz₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  have hcb_sub : Metric.closedBall z₀ (r₁ / 2) ⊆ W :=
    (Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hball₁
  set K : Set (ℝ × ℂ) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z₀ (r₁ / 2)
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z₀ (r₁ / 2))
  have hK_sub : K ⊆ Set.Icc 0 1 ×ˢ W := Set.prod_mono Set.Subset.rfl hcb_sub
  have hgK : ContinuousOn g K := hg.mono hK_sub
  have hK_ne : K.Nonempty := ⟨(0, z₀), ⟨Set.left_mem_Icc.mpr zero_le_one,
    Metric.mem_closedBall_self (half_pos hr₁).le⟩⟩
  obtain ⟨pM, _, hpM⟩ := hK_compact.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn hgK)
  set M : ℝ := max ‖g pM‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ p ∈ K, ‖g p‖ ≤ M := fun p hp => le_trans (hpM hp) (le_max_left _ _)
  have hunif := Metric.uniformContinuousOn_iff.mp (hK_compact.uniformContinuousOn_of_continuous hgK)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := hunif (ε / 2) (half_pos hε)
  set δ : ℝ := min (min (r₁ / 2) δ₁) (ε / (2 * M))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hr₁) hδ₁) (div_pos hε (mul_pos two_pos hM_pos))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, hz⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using hdist.1
  have hz_dist : dist z z₀ < δ := hdist.2
  have hz_cb : z ∈ Metric.closedBall z₀ (r₁ / 2) :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hz_dist ((min_le_left _ _).trans (min_le_left _ _))))
  have hz_δ₁ : dist z z₀ < δ₁ :=
    lt_of_lt_of_le hz_dist ((min_le_left _ _).trans (min_le_right _ _))
  have ht_M : |t - t₀| < ε / (2 * M) :=
    lt_of_lt_of_le ht_dist (min_le_right _ _)
  have hcont_z : Continuous (fun s : ℝ => g (clamp01 s, z)) :=
    hg.comp_continuous (continuous_clamp01.prodMk continuous_const) fun s => ⟨clamp01_mem s, hz⟩
  have hcont_z0 : Continuous (fun s : ℝ => g (clamp01 s, z₀)) :=
    hg.comp_continuous (continuous_clamp01.prodMk continuous_const) fun s => ⟨clamp01_mem s, hz₀⟩
  have hsplit : (∫ s in (0 : ℝ)..t, g (clamp01 s, z)) - (∫ s in (0 : ℝ)..t₀, g (clamp01 s, z₀)) =
      (∫ s in (0 : ℝ)..t, (g (clamp01 s, z) - g (clamp01 s, z₀))) +
      (∫ s in t₀..t, g (clamp01 s, z₀)) := by
    rw [intervalIntegral.integral_sub
      (hcont_z.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hcont_z0.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hcont_z0.intervalIntegrable (μ := MeasureTheory.volume) 0 t₀)
      (hcont_z0.intervalIntegrable (μ := MeasureTheory.volume) t₀ t)
    linear_combination -hadj
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖∫ s in (0 : ℝ)..t, (g (clamp01 s, z) - g (clamp01 s, z₀))‖ ≤ (ε / 2) * |t - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s _
    have hdist_s : dist (clamp01 s, z) (clamp01 s, z₀) < δ₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hz_δ₁
    have hlt := hδ₁_spec (clamp01 s, z) ⟨clamp01_mem s, hz_cb⟩
      (clamp01 s, z₀) ⟨clamp01_mem s, Metric.mem_closedBall_self (half_pos hr₁).le⟩ hdist_s
    simpa [dist_eq_norm] using hlt.le
  have hterm1' : ‖∫ s in (0 : ℝ)..t, (g (clamp01 s, z) - g (clamp01 s, z₀))‖ ≤ ε / 2 := by
    have habs : |t - 0| ≤ 1 := by
      rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2
    nlinarith [hterm1, hε]
  have hterm2 : ‖∫ s in t₀..t, g (clamp01 s, z₀)‖ ≤ M * |t - t₀| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s _
    exact hM_bound (clamp01 s, z₀) ⟨clamp01_mem s, Metric.mem_closedBall_self (half_pos hr₁).le⟩
  have hterm2' : ‖∫ s in t₀..t, g (clamp01 s, z₀)‖ < ε / 2 := by
    have hlt : M * |t - t₀| < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left ht_M hM_pos
    have hsimp : M * (ε / (2 * M)) = ε / 2 := by field_simp [hM_pos.ne']
    linarith
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

private lemma holonomy_germ_unique {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ} {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ)
    {W : Set ℂ} {H : ℝ × ℂ → ℂ × ℂ} {h : ℂ → ℂ}
    (hlift : IsHolonomyLift γ D σ W H h) : h =ᶠ[nhds 0] id := by
  obtain ⟨hD, h0D, hσ_diff, hσ0, htrans⟩ := hσ
  obtain ⟨hW, h0W, _, _, hh_cont, hh0, _, _, hH0, hH1, hH_diff, hH_tan⟩ := hlift
  have hstrict := F_hasStrictDerivAt_comp hD h0D hσ_diff
  set g' := -Complex.exp (σ 0).2 * alpha (σ 0) (deriv σ 0)
  have hg'_ne : g' ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _)) ?_
    rw [hσ0]
    exact htrans
  have hloc_inj : ∀ᶠ p : ℂ × ℂ in nhds (0, 0),
      ‖(F ∘ σ) p.1 - (F ∘ σ) p.2 - g' * (p.1 - p.2)‖ ≤ (‖g'‖ / 2) * ‖p.1 - p.2‖ := by
    have hlo := hstrict.isLittleO.bound (half_pos (norm_pos_iff.mpr hg'_ne))
    filter_upwards [hlo] with p hp
    simpa [smul_eq_mul, mul_comm] using hp
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc_inj
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_bound⟩ := hloc_inj
  set V : Set ℂ := {x | U₁ x} ∩ {x | U₂ x}
  have hV : V ∈ nhds (0 : ℂ) := Filter.inter_mem hU₁ hU₂
  have hhV : h ⁻¹' V ∈ nhds (0 : ℂ) := by
    have h' : V ∈ nhds (h 0) := by rwa [hh0]
    exact hh_cont.preimage_mem_nhds h'
  filter_upwards [hW.mem_nhds h0W, hV, hhV] with z hzW hzV hhzV
  have hF_eq : (F ∘ σ) (h z) = (F ∘ σ) z := by
    change F (σ (h z)) = F (σ z)
    rw [← hH1 z hzW, ← hH0 z hzW]
    exact F_const_of_integral_curve (hH_diff z hzW) (hH_tan z hzW) 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hbd := hU_bound hhzV.1 hzV.2
  rw [hF_eq, sub_self, zero_sub, norm_neg, norm_mul] at hbd
  have hnorm_zero : ‖h z - z‖ = 0 := by
    have hg'_pos : 0 < ‖g'‖ := norm_pos_iff.mpr hg'_ne
    have hnn : 0 ≤ ‖h z - z‖ := norm_nonneg _
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

private lemma exists_lift_id_of_cos_ne_zero {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ}
    (hγ : IsIntegralLoop p₀ γ) {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ) (hcos : Complex.cos p₀.1 ≠ 0) :
    ∃ (W : Set ℂ) (H : ℝ × ℂ → ℂ × ℂ), IsHolonomyLift γ D σ W H id := by
  obtain ⟨hγ_diff, hγ0, hγ1, hγ_tan⟩ := hγ
  obtain ⟨hD, h0D, hσ_diff, hσ0, _⟩ := hσ
  have hFγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) = F p₀ := by
    intro t ht
    rw [← hγ0]
    exact F_const_of_integral_curve hγ_diff hγ_tan t ht
  have hcos_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.cos (γ t).1 ≠ 0 := by
    intro t ht h0
    have h1 := hFγ t ht
    simp [F, h0] at h1
    exact hcos h1
  let X : ℝ → ℂ → ℂ := fun t z => (γ t).1 + (σ z).1 - p₀.1
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := hγ_diff.continuousOn
  have hσ_cont : ContinuousOn σ D := hσ_diff.continuousOn
  have hopen_cos : IsOpen {p : ℝ × ℂ | p.2 ∈ D ∧ Complex.cos (X (clamp01 p.1) p.2) ≠ 0} := by
    have hcont : ContinuousOn (fun p : ℝ × ℂ => Complex.cos (X (clamp01 p.1) p.2)) (Set.univ ×ˢ D) := by
      refine Complex.continuous_cos.comp_continuousOn ?_
      have h1 : ContinuousOn (fun p : ℝ × ℂ => (γ (clamp01 p.1)).1) (Set.univ ×ˢ D) :=
        continuous_fst.comp_continuousOn
          (hγ_cont.comp (continuous_clamp01.comp continuous_fst).continuousOn
            (fun p _ => clamp01_mem p.1))
      have h2 : ContinuousOn (fun p : ℝ × ℂ => (σ p.2).1) (Set.univ ×ˢ D) :=
        continuous_fst.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2))
      exact (h1.add h2).sub continuousOn_const
    have h := hcont.isOpen_inter_preimage (isOpen_univ.prod hD) (isOpen_ne (x := (0 : ℂ)))
    simpa [Set.inter_def, Set.mem_preimage] using h
  obtain ⟨r, hr, hW_sub, hcos_X⟩ := exists_ball_of_compact_Icc
    (P := fun t z => Complex.cos (X (clamp01 t) z) ≠ 0) hD h0D hopen_cos (by
      intro t ht
      simp only [X, clamp01_eq_of_mem ht, hσ0, add_sub_cancel_right]
      exact hcos_γ t ht)
  set W : Set ℂ := Metric.ball (0 : ℂ) r
  have hcos_X' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ W, Complex.cos (X t z) ≠ 0 := by
    intro t ht z hz
    have h := hcos_X t ht z hz
    rwa [clamp01_eq_of_mem ht] at h
  let x' : ℝ → ℂ := fun s => derivWithin (fun u => (γ u).1) (Set.Icc 0 1) s
  have hx'_cont : ContinuousOn x' (Set.Icc 0 1) := by
    have h1 : ContDiffOn ℝ 1 (fun u => (γ u).1) (Set.Icc 0 1) :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff
    exact h1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  let g : ℝ × ℂ → ℂ := fun p => Complex.tan (X p.1 p.2) * x' p.1
  have hg_cont : ContinuousOn g (Set.Icc 0 1 ×ˢ W) := by
    have hX_cont : ContinuousOn (fun p : ℝ × ℂ => X p.1 p.2) (Set.Icc 0 1 ×ˢ W) :=
      ((continuous_fst.comp_continuousOn (hγ_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
        (continuous_fst.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hW_sub hp.2)))).sub
        continuousOn_const
    have htan_cont : ContinuousOn (fun p : ℝ × ℂ => Complex.tan (X p.1 p.2)) (Set.Icc 0 1 ×ˢ W) := by
      have heq : (fun p : ℝ × ℂ => Complex.tan (X p.1 p.2)) =
          fun p => Complex.sin (X p.1 p.2) / Complex.cos (X p.1 p.2) :=
        funext fun p => Complex.tan_eq_sin_div_cos _
      rw [heq]
      exact (Complex.continuous_sin.comp_continuousOn hX_cont).div
        (Complex.continuous_cos.comp_continuousOn hX_cont) (fun p hp => hcos_X' p.1 hp.1 p.2 hp.2)
    exact htan_cont.mul (hx'_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  let Y : ℝ → ℂ → ℂ := fun t z => (σ z).2 + ∫ s in (0 : ℝ)..t, g (clamp01 s, z)
  let H : ℝ × ℂ → ℂ × ℂ := fun p => (X p.1 p.2, Y p.1 p.2)
  have hY_cont : ContinuousOn (fun p : ℝ × ℂ => Y p.1 p.2) (Set.Icc 0 1 ×ˢ W) :=
    (continuous_snd.comp_continuousOn
      (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hW_sub hp.2))).add
      (continuousOn_param_integral Metric.isOpen_ball hg_cont)
  have hX_cont : ContinuousOn (fun p : ℝ × ℂ => X p.1 p.2) (Set.Icc 0 1 ×ˢ W) :=
    ((continuous_fst.comp_continuousOn (hγ_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
      (continuous_fst.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hW_sub hp.2)))).sub
      continuousOn_const
  have hH_diff_tan : ∀ z ∈ W, ContDiffOn ℝ 1 (fun t => H (t, z)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        alpha (H (t, z)) (derivWithin (fun s => H (s, z)) (Set.Icc 0 1) t) = 0 := by
    intro z hz
    have hgz_cont : Continuous (fun s : ℝ => g (clamp01 s, z)) :=
      hg_cont.comp_continuous (continuous_clamp01.prodMk continuous_const) fun s => ⟨clamp01_mem s, hz⟩
    have hY_deriv : ∀ t : ℝ, HasDerivAt (fun s => Y s z) (g (clamp01 t, z)) t := by
      intro t
      have h := intervalIntegral.integral_hasDerivAt_right
        (hgz_cont.intervalIntegrable 0 t)
        hgz_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hgz_cont.continuousAt
      simpa [Y] using h.const_add (σ z).2
    have hX_cd : ContDiffOn ℝ 1 (fun t => X t z) (Set.Icc 0 1) :=
      (((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff).add contDiffOn_const).sub
        contDiffOn_const
    have hY_cd : ContDiffOn ℝ 1 (fun t => Y t z) (Set.Icc 0 1) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
        contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t _ => (hY_deriv t).differentiableAt.differentiableWithinAt,
        by simp, ?_⟩
      rw [contDiffOn_zero]
      have heq : Set.EqOn (derivWithin (fun s => Y s z) (Set.Icc 0 1)) (fun s => g (clamp01 s, z))
          (Set.Icc 0 1) := by
        intro t ht
        exact (hY_deriv t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      exact hgz_cont.continuousOn.congr heq
    refine ⟨hX_cd.prodMk hY_cd, ?_⟩
    intro t ht
    have hγ1_cd : ContDiffOn ℝ 1 (fun u => (γ u).1) (Set.Icc 0 1) :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff
    have hX_hd : HasDerivWithinAt (fun s => X s z) (x' t) (Set.Icc 0 1) t := by
      have h1 := (hγ1_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      simpa [X, x'] using (h1.add_const (σ z).1).sub_const p₀.1
    have hY_hd : HasDerivWithinAt (fun s => Y s z) (g (t, z)) (Set.Icc 0 1) t := by
      have h := (hY_deriv t).hasDerivWithinAt (s := Set.Icc 0 1)
      rwa [clamp01_eq_of_mem ht] at h
    have hH_hd : HasDerivWithinAt (fun s => H (s, z)) (x' t, g (t, z)) (Set.Icc 0 1) t :=
      hX_hd.prodMk hY_hd
    rw [hH_hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    simp only [H, alpha, g, Complex.tan_eq_sin_div_cos]
    have hc := hcos_X' t ht z hz
    field_simp [hc]
    ring
  have hH_at0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (t, 0) = γ t := by
    have hdiff_sub : DifferentiableOn ℝ (fun s => Y s 0 - (γ s).2) (Set.Icc 0 1) := by
      have h1 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp_contDiffOn
        (hH_diff_tan 0 (Metric.mem_ball_self hr)).1).differentiableOn one_ne_zero
      have h2 := ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff).differentiableOn one_ne_zero
      exact h1.sub h2
    have hderiv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ (fun u => Y u 0 - (γ u).2) (Set.Icc 0 1) s = 0 := by
      intro s hs
      have hγ_hd := (hγ_diff.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      have hγ1_hd : HasDerivWithinAt (fun u => (γ u).1) (derivWithin γ (Set.Icc 0 1) s).1 (Set.Icc 0 1) s :=
        (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt s hγ_hd
      have hγ2_hd : HasDerivWithinAt (fun u => (γ u).2) (derivWithin γ (Set.Icc 0 1) s).2 (Set.Icc 0 1) s :=
        (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt s hγ_hd
      have hx'_eq : x' s = (derivWithin γ (Set.Icc 0 1) s).1 :=
        hγ1_hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
      have hgz_cont : Continuous (fun u : ℝ => g (clamp01 u, 0)) :=
        hg_cont.comp_continuous (continuous_clamp01.prodMk continuous_const)
          fun u => ⟨clamp01_mem u, Metric.mem_ball_self hr⟩
      have hY_hd : HasDerivWithinAt (fun u => Y u 0) (g (s, 0)) (Set.Icc 0 1) s := by
        have h := (intervalIntegral.integral_hasDerivAt_right
          (hgz_cont.intervalIntegrable 0 s)
          hgz_cont.stronglyMeasurable.stronglyMeasurableAtFilter
          hgz_cont.continuousAt).const_add (σ 0).2
        have h' := h.hasDerivWithinAt (s := Set.Icc 0 1)
        rwa [clamp01_eq_of_mem hs] at h'
      have hgs_eq : g (s, 0) = (derivWithin γ (Set.Icc 0 1) s).2 := by
        have htan := hγ_tan s hs
        simp only [alpha] at htan
        simp only [g, X, hσ0, add_sub_cancel_right, hx'_eq, Complex.tan_eq_sin_div_cos]
        have hc := hcos_γ s hs
        field_simp [hc]
        linear_combination htan
      have hsub_hd : HasDerivWithinAt (fun u => Y u 0 - (γ u).2) 0 (Set.Icc 0 1) s := by
        have h := hY_hd.sub hγ2_hd
        rwa [hgs_eq, sub_self] at h
      rw [hsub_hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      ext
      simp
    intro t ht
    have hY_eq : Y t 0 - (γ t).2 = Y 0 0 - (γ 0).2 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiff_sub hderiv0 ht
        (Set.left_mem_Icc.mpr zero_le_one)
    have hY0 : Y 0 0 - (γ 0).2 = 0 := by
      simp [Y, hσ0, hγ0]
    rw [hY0, sub_eq_zero] at hY_eq
    exact Prod.ext (by simp [H, X, hσ0]) hY_eq
  have hH_at1 : ∀ z ∈ W, H (1, z) = σ z := by
    have hexp_eq : ∀ z ∈ W, ∃ k : ℤ, Y 1 z - (σ z).2 = k * (2 * Real.pi * Complex.I) := by
      intro z hz
      have hF1 : F (H (1, z)) = F (H (0, z)) :=
        F_const_of_integral_curve (hH_diff_tan z hz).1 (hH_diff_tan z hz).2 1
          (Set.right_mem_Icc.mpr zero_le_one)
      have hX1 : X 1 z = (σ z).1 := by simp [X, hγ1]
      have hX0 : X 0 z = (σ z).1 := by simp [X, hγ0]
      have hY0 : Y 0 z = (σ z).2 := by simp [Y]
      simp only [H, F, hX1, hX0, hY0] at hF1
      have hcos_σ : Complex.cos (σ z).1 ≠ 0 := by
        have h := hcos_X' 0 (Set.left_mem_Icc.mpr zero_le_one) z hz
        simpa [X, hγ0] using h
      have hexp : Complex.exp (Y 1 z) = Complex.exp (σ z).2 := mul_right_cancel₀ hcos_σ hF1
      have hexp1 : Complex.exp (Y 1 z - (σ z).2) = 1 := by
        rw [Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
      exact Complex.exp_eq_one_iff.mp hexp1
    let q : ℂ → ℝ := fun z => ((Y 1 z - (σ z).2) / (2 * Real.pi * Complex.I)).re
    have hq_cont : ContinuousOn q W := by
      have hY1_cont : ContinuousOn (fun z => Y 1 z) W :=
        hY_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun z hz => ⟨Set.right_mem_Icc.mpr zero_le_one, hz⟩
      exact Complex.continuous_re.comp_continuousOn
        ((hY1_cont.sub (continuous_snd.comp_continuousOn (hσ_cont.mono hW_sub))).div_const _)
    have hq_int : ∀ z ∈ W, ∃ k : ℤ, q z = k := by
      intro z hz
      obtain ⟨k, hk⟩ := hexp_eq z hz
      refine ⟨k, ?_⟩
      simp only [q, hk]
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
      rw [mul_div_cancel_right₀ _ h2piI]
      simp
    have hq_zero : q 0 = 0 := by
      have h0 : Y 1 0 = (σ 0).2 := by
        have h := hH_at0 1 (Set.right_mem_Icc.mpr zero_le_one)
        rw [hγ1, ← hσ0] at h
        exact (Prod.ext_iff.mp h).2
      simp [q, h0]
    have hW_sub_small : W ⊆ {z ∈ W | q z < 1 / 2 ∧ -1 / 2 < q z} := by
      let u := W ∩ q ⁻¹' Set.Ioo (-1 / 2 : ℝ) (1 / 2)
      let v := W ∩ q ⁻¹' (Set.Iio (-1 / 2 : ℝ) ∪ Set.Ioi (1 / 2))
      have hu_open : IsOpen u :=
        hq_cont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioo
      have hv_open : IsOpen v :=
        hq_cont.isOpen_inter_preimage Metric.isOpen_ball (isOpen_Iio.union isOpen_Ioi)
      have hdisj : Disjoint u v := by
        rw [Set.disjoint_left]
        rintro z ⟨_, hzu⟩ ⟨_, hzv⟩
        simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_union, Set.mem_Iio, Set.mem_Ioi] at hzu hzv
        rcases hzv with h | h <;> linarith
      have hcov : W ⊆ u ∪ v := by
        intro z hz
        obtain ⟨k, hk⟩ := hq_int z hz
        by_cases hk0 : k = 0
        · left
          refine ⟨hz, ?_⟩
          simp only [Set.mem_preimage, Set.mem_Ioo, hk, hk0, Int.cast_zero]
          norm_num
        · right
          refine ⟨hz, ?_⟩
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, hk]
          rcases lt_or_gt_of_ne hk0 with hlt | hgt
          · left
            have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            linarith
          · right
            have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
            linarith
      have hne : (W ∩ u).Nonempty := by
        refine ⟨0, Metric.mem_ball_self hr, Metric.mem_ball_self hr, ?_⟩
        simp only [Set.mem_preimage, Set.mem_Ioo, hq_zero]
        norm_num
      have hsub := (convex_ball (0 : ℂ) r).isPreconnected.subset_left_of_subset_union
        hu_open hv_open hdisj hcov hne
      intro z hz
      have hzu := hsub hz
      exact ⟨hz, hzu.2.2, hzu.2.1⟩
    intro z hz
    obtain ⟨k, hk⟩ := hexp_eq z hz
    have hq_k : q z = k := by
      simp only [q, hk]
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
      rw [mul_div_cancel_right₀ _ h2piI]
      simp
    have hbd := (hW_sub_small hz).2
    rw [hq_k] at hbd
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
        linarith
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext (by simp [H, X, hγ1]) hk
  refine ⟨W, H, Metric.isOpen_ball, Metric.mem_ball_self hr, hW_sub, hX_cont.prodMk hY_cont,
    continuous_id.continuousAt, rfl, fun z hz => hW_sub hz, hH_at0,
    fun z _ => Prod.ext (by simp [H, X, hγ0]) (by simp [H, Y]), hH_at1,
    fun z hz => (hH_diff_tan z hz).1, fun z hz => (hH_diff_tan z hz).2⟩

private lemma exists_lift_id_of_cos_eq_zero {p₀ : ℂ × ℂ} {γ : ℝ → ℂ × ℂ}
    (hγ : IsIntegralLoop p₀ γ) {D : Set ℂ} {σ : ℂ → ℂ × ℂ}
    (hσ : IsHolomorphicTransversal p₀ D σ) (hcos : Complex.cos p₀.1 = 0) :
    ∃ (W : Set ℂ) (H : ℝ × ℂ → ℂ × ℂ), IsHolonomyLift γ D σ W H id := by
  obtain ⟨hγ_diff, hγ0, hγ1, hγ_tan⟩ := hγ
  obtain ⟨hD, h0D, hσ_diff, hσ0, _⟩ := hσ
  have hFγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (γ t) = 0 := by
    intro t ht
    have h := F_const_of_integral_curve hγ_diff hγ_tan t ht
    simpa [F, hγ0, hcos] using h
  have hγ1_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = p₀.1 := by
    have hcd1 : ContDiffOn ℝ 1 (fun u => (γ u).1) (Set.Icc 0 1) :=
      (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff
    have hf0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, fderivWithin ℝ (fun u => (γ u).1) (Set.Icc 0 1) t = 0 := by
      intro t ht
      have hcos_t : Complex.cos (γ t).1 = 0 := by
        have h := hFγ t ht
        exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
      have hsin_t : Complex.sin (γ t).1 ≠ 0 := by
        intro h0
        have hsc := Complex.sin_sq_add_cos_sq (γ t).1
        rw [h0, hcos_t] at hsc
        norm_num at hsc
      have htan := hγ_tan t ht
      simp only [alpha, hcos_t, zero_mul, sub_zero] at htan
      have hdv1 : (derivWithin γ (Set.Icc 0 1) t).1 = 0 :=
        (mul_eq_zero.mp htan).resolve_left hsin_t
      have hγ_hd := (hγ_diff.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      have h1_hd : HasDerivWithinAt (fun u => (γ u).1) 0 (Set.Icc 0 1) t := by
        have h := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt t hγ_hd
        change HasDerivWithinAt (fun u => (γ u).1) (derivWithin γ (Set.Icc 0 1) t).1 (Set.Icc 0 1) t at h
        rwa [hdv1] at h
      rw [h1_hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      ext
      simp
    intro t ht
    rw [← hγ0]
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (hcd1.differentiableOn one_ne_zero) hf0 ht (Set.left_mem_Icc.mpr zero_le_one)
  set a := p₀.1
  obtain ⟨ρ, hρ, hpos, hpsi_diff, hcos_psi⟩ := exists_ball_psi hcos
  obtain ⟨δ₁, hδ₁, hpsi_cos⟩ := exists_ball_psi_cos hcos hρ hpos
  let wFun : ℝ → ℂ → ℂ := fun t z => Complex.exp (-((γ t).2 - p₀.2)) * Complex.cos (σ z).1
  have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := hγ_diff.continuousOn
  have hσ_cont : ContinuousOn σ D := hσ_diff.continuousOn
  have hopen_good : IsOpen {p : ℝ × ℂ | p.2 ∈ D ∧
      ((σ p.2).1 ∈ Metric.ball a δ₁ ∧ wFun (clamp01 p.1) p.2 ∈ Metric.ball (0 : ℂ) ρ)} := by
    have hcont_σ1 : ContinuousOn (fun p : ℝ × ℂ => (σ p.2).1) (Set.univ ×ˢ D) :=
      continuous_fst.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hp.2))
    have hcont_w : ContinuousOn (fun p : ℝ × ℂ => wFun (clamp01 p.1) p.2) (Set.univ ×ˢ D) := by
      have hγ2 : ContinuousOn (fun p : ℝ × ℂ => (γ (clamp01 p.1)).2) (Set.univ ×ˢ D) :=
        continuous_snd.comp_continuousOn
          (hγ_cont.comp (continuous_clamp01.comp continuous_fst).continuousOn
            (fun p _ => clamp01_mem p.1))
      exact (Complex.continuous_exp.comp_continuousOn (hγ2.sub continuousOn_const).neg).mul
        (Complex.continuous_cos.comp_continuousOn hcont_σ1)
    have h1 := hcont_σ1.isOpen_inter_preimage (isOpen_univ.prod hD) (Metric.isOpen_ball (x := a) (ε := δ₁))
    have h2 := hcont_w.isOpen_inter_preimage (isOpen_univ.prod hD) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := ρ))
    have h12 := h1.inter h2
    convert h12 using 1
    ext ⟨t, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_preimage]
    tauto
  obtain ⟨r, hr, hW_sub, hW_good⟩ := exists_ball_of_compact_Icc
    (P := fun t z => (σ z).1 ∈ Metric.ball a δ₁ ∧ wFun (clamp01 t) z ∈ Metric.ball (0 : ℂ) ρ)
    hD h0D hopen_good (by
      intro t _
      have hcos' : Complex.cos p₀.1 = 0 := hcos
      refine ⟨?_, ?_⟩
      · simp [hσ0, a, hδ₁]
      · simp [wFun, hσ0, hcos', hρ])
  set W : Set ℂ := Metric.ball (0 : ℂ) r
  have hσ_ball : ∀ z ∈ W, (σ z).1 ∈ Metric.ball a δ₁ := fun z hz =>
    (hW_good 0 (Set.left_mem_Icc.mpr zero_le_one) z hz).1
  have hw_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ W, wFun t z ∈ Metric.ball (0 : ℂ) ρ := by
    intro t ht z hz
    have h := (hW_good t ht z hz).2
    rwa [clamp01_eq_of_mem ht] at h
  let X : ℝ → ℂ → ℂ := fun t z => psi a (wFun t z)
  let Y : ℝ → ℂ → ℂ := fun t z => (γ t).2 + (σ z).2 - p₀.2
  let H : ℝ × ℂ → ℂ × ℂ := fun p => (X p.1 p.2, Y p.1 p.2)
  have hcont_w_IW : ContinuousOn (fun p : ℝ × ℂ => wFun p.1 p.2) (Set.Icc 0 1 ×ˢ W) := by
    have hγ2 : ContinuousOn (fun p : ℝ × ℂ => (γ p.1).2) (Set.Icc 0 1 ×ˢ W) :=
      continuous_snd.comp_continuousOn (hγ_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))
    have hσ1 : ContinuousOn (fun p : ℝ × ℂ => (σ p.2).1) (Set.Icc 0 1 ×ˢ W) :=
      continuous_fst.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hW_sub hp.2))
    exact (Complex.continuous_exp.comp_continuousOn (hγ2.sub continuousOn_const).neg).mul
      (Complex.continuous_cos.comp_continuousOn hσ1)
  have hX_cont : ContinuousOn (fun p : ℝ × ℂ => X p.1 p.2) (Set.Icc 0 1 ×ˢ W) :=
    hpsi_diff.continuousOn.comp hcont_w_IW fun p hp => hw_ball p.1 hp.1 p.2 hp.2
  have hY_cont : ContinuousOn (fun p : ℝ × ℂ => Y p.1 p.2) (Set.Icc 0 1 ×ˢ W) :=
    ((continuous_snd.comp_continuousOn (hγ_cont.comp continuous_fst.continuousOn (fun _ hp => hp.1))).add
      (continuous_snd.comp_continuousOn (hσ_cont.comp continuous_snd.continuousOn (fun _ hp => hW_sub hp.2)))).sub
      continuousOn_const
  have hpsi_cd : ContDiffOn ℝ 1 (psi a) (Metric.ball (0 : ℂ) ρ) :=
    (hpsi_diff.contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have hH_diff_tan : ∀ z ∈ W, ContDiffOn ℝ 1 (fun t => H (t, z)) (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        alpha (H (t, z)) (derivWithin (fun s => H (s, z)) (Set.Icc 0 1) t) = 0 := by
    intro z hz
    have hγ2_cd : ContDiffOn ℝ 1 (fun t => (γ t).2) (Set.Icc 0 1) :=
      (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.comp_contDiffOn hγ_diff
    have hw_cd : ContDiffOn ℝ 1 (fun t => wFun t z) (Set.Icc 0 1) := by
      have hexp_cd : ContDiff ℝ 1 Complex.exp :=
        (Complex.differentiable_exp.contDiff (n := (1 : WithTop ℕ∞))).restrict_scalars ℝ
      exact (hexp_cd.comp_contDiffOn (hγ2_cd.sub contDiffOn_const).neg).mul contDiffOn_const
    have hX_cd : ContDiffOn ℝ 1 (fun t => X t z) (Set.Icc 0 1) :=
      hpsi_cd.comp hw_cd fun t ht => hw_ball t ht z hz
    have hY_cd : ContDiffOn ℝ 1 (fun t => Y t z) (Set.Icc 0 1) :=
      (hγ2_cd.add contDiffOn_const).sub contDiffOn_const
    have hH_cd : ContDiffOn ℝ 1 (fun t => H (t, z)) (Set.Icc 0 1) := hX_cd.prodMk hY_cd
    refine ⟨hH_cd, ?_⟩
    intro t ht
    have hF_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, F (H (s, z)) = F (σ z) := by
      intro s hs
      simp only [H, F, X, Y]
      rw [hcos_psi (wFun s z) (hw_ball s hs z hz)]
      simp only [wFun]
      rw [← mul_assoc, ← Complex.exp_add]
      have harg : (γ s).2 + (σ z).2 - p₀.2 + -((γ s).2 - p₀.2) = (σ z).2 := by ring
      rw [harg]
    have hH_hd := (hH_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hdF := hasDerivWithinAt_F_comp_real hH_hd
    have hd0 : HasDerivWithinAt (fun s => F (H (s, z))) 0 (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 1) (F (σ z))).congr hF_const (hF_const t ht)
    have heq : -Complex.exp (H (t, z)).2 *
        alpha (H (t, z)) (derivWithin (fun s => H (s, z)) (Set.Icc 0 1) t) = 0 := by
      rw [← hdF.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact hd0.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    exact (mul_eq_zero.mp heq).resolve_left (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  refine ⟨W, H, Metric.isOpen_ball, Metric.mem_ball_self hr, hW_sub, hX_cont.prodMk hY_cont,
    continuous_id.continuousAt, rfl, fun z hz => hW_sub hz, ?_, ?_, ?_,
    fun z hz => (hH_diff_tan z hz).1, fun z hz => (hH_diff_tan z hz).2⟩
  · intro t ht
    refine Prod.ext ?_ ?_
    · have hcos' : Complex.cos p₀.1 = 0 := hcos
      simp only [H, X, wFun, hσ0, hcos', mul_zero, psi_zero]
      exact (hγ1_const t ht).symm
    · simp [H, Y, hσ0]
  · intro z hz
    refine Prod.ext ?_ ?_
    · simp only [H, X, wFun, hγ0, sub_self, neg_zero, Complex.exp_zero, one_mul]
      exact (hpsi_cos (σ z).1 (hσ_ball z hz)).2
    · simp [H, Y, hγ0]
  · intro z hz
    refine Prod.ext ?_ ?_
    · simp only [H, X, wFun, hγ1, sub_self, neg_zero, Complex.exp_zero, one_mul]
      exact (hpsi_cos (σ z).1 (hσ_ball z hz)).2
    · simp [H, Y, hγ1]

private lemma all_leaves_trivial_holonomy (p₀ : ℂ × ℂ) : HasTrivialHolonomyAt p₀ := by
  intro γ hγ D σ hσ
  refine ⟨?_, fun W H h hlift => holonomy_germ_unique hσ hlift⟩
  by_cases hcos : Complex.cos p₀.1 = 0
  · exact exists_lift_id_of_cos_eq_zero hγ hσ hcos
  · exact exists_lift_id_of_cos_ne_zero hγ hσ hcos

private lemma no_leaf_nontrivial_holonomy :
    ¬ ∃ L : Set (ℂ × ℂ), IsLeaf L ∧ HasNonTrivialHolonomy L := by
  rintro ⟨L, _, p₀, _, hnt⟩
  exact hnt (all_leaves_trivial_holonomy p₀)

end OMA.P_mo_302853

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302853.main) := by
  intro hmain
  exact OMA.P_mo_302853.no_leaf_nontrivial_holonomy
    (hmain OMA.P_mo_302853.not_all_leaves_simply_connected)
