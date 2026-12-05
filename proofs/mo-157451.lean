import OMAStatements.S_mo_157451

-- Problem: How fast does the Heat equation with boundary condition $\frac{\partial u}{\partial \vec{n}}=u^2$ decay?
-- Upstream: formal-conjectures statements/mo-157451.lean:0 (declaration OMA.S_mo_157451.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof idea. Test the weak heat equation with `F(r) = 1/(r+ε)`. Then `F'' ≥ 0` and
`0 ≤ -F'(u) u² ≤ 1`, so `Φ(t) = ∫ 1/(u_t+ε) dμ` grows at most at rate `σ(X)/2`:
`Φ(t) ≤ Φ(0) + t σ(X)/2`. The initial data give `Φ(0) ≤ μ(X)/ε - μ(S) a/(ε(a+ε))`, while
exponential decay `u_t ≤ C e^{-ct}` gives `Φ(t) ≥ μ(X)/(C e^{-ct} + ε)`. With `ε = e^{-ct/2}`
and `t → ∞` this forces `μ(X) ≤ μ(X) - μ(S)`, contradicting `μ(S) > 0`.
-/

open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_157451.main := by
  intro X _ μ σ _ _ u q hH ⟨a, ha, S, hSm, hS, hSa⟩ ⟨C, c, hC, hc, hdec⟩
  obtain ⟨hu0, hq0, hmeas, hF⟩ := hH
  set m := μ.real univ with hm
  set s := μ.real S with hs
  set Sg := σ.real univ with hSg
  have hSg0 : 0 ≤ Sg := measureReal_nonneg
  -- the key inequality for every `ε > 0` and `t ≥ 0`
  have key : ∀ ε > 0, ∀ t ≥ 0,
      m / (C * Real.exp (-c * t) + ε) ≤ m / ε - s * a / (ε * (a + ε)) + t * Sg / 2 := by
    intro ε hε t ht
    have hpos : ∀ r ≥ (0:ℝ), 0 < r + ε := fun r hr => by linarith
    have hder : ∀ r ≥ (0:ℝ), HasDerivAt (fun r : ℝ => 1 / (r + ε)) (-1 / (r + ε) ^ 2) r ∧
        HasDerivAt (fun r : ℝ => -1 / (r + ε) ^ 2) (2 / (r + ε) ^ 3) r := by
      intro r hr
      have hne : r + ε ≠ 0 := (hpos r hr).ne'
      constructor
      · have h := ((hasDerivAt_id' r).add_const ε).inv hne
        have h2 := (h.congr_deriv (show _ = -1 / (r + ε) ^ 2 by ring)).congr_of_eventuallyEq
          (f₁ := fun r : ℝ => 1 / (r + ε)) (Eventually.of_forall fun y => by simp [one_div])
        exact h2
      · have h := ((((hasDerivAt_id' r).add_const ε).pow 2).inv (pow_ne_zero 2 hne)).neg
        have h2 := (h.congr_deriv (show _ = 2 / (r + ε) ^ 3 by simp only [Pi.pow_apply]; field_simp; ring)).congr_of_eventuallyEq
          (f₁ := fun r : ℝ => -1 / (r + ε) ^ 2) (Eventually.of_forall fun y => by simp [neg_div, one_div])
        exact h2
    obtain ⟨hcont, hdiff⟩ := hF _ _ _ hder
    set Φ : ℝ → ℝ := fun t => ∫ x, 1 / (u t x + ε) ∂μ with hΦ
    -- integrability of `1/(u_t+ε)` for `t ≥ 0`
    have hint : ∀ t ≥ (0:ℝ), Integrable (fun x => 1 / (u t x + ε)) μ := by
      intro t ht
      refine (integrable_const (1 / ε)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact (((hmeas t ht).add_const ε).const_div 1).aestronglyMeasurable
      · have h1 := hpos _ (hu0 t ht x)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le hε (by linarith [hu0 t ht x])
    -- `Φ t - t Sg/2` is antitone on `[0, ∞)`
    have hanti : AntitoneOn (fun t => Φ t - t * Sg / 2) (Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact hcont.sub ((continuous_id.mul continuous_const).div_const 2).continuousOn
      · rw [interior_Ici]
        intro t ht
        exact ((hdiff t ht).differentiableAt.sub
          ((differentiableAt_id.mul_const Sg).div_const 2)).differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        have ht' : (0:ℝ) < t := ht
        have hd : HasDerivAt (fun t => Φ t - t * Sg / 2)
            (-(1 / 2) * ((∫ x, 2 / (u t x + ε) ^ 3 * q t x ∂μ) +
              ∫ x, -1 / (u t x + ε) ^ 2 * u t x ^ 2 ∂σ) - Sg / 2) t :=
          (hdiff t ht').sub ((hasDerivAt_mul_const Sg).div_const 2)
        rw [hd.deriv]
        have hA : 0 ≤ ∫ x, 2 / (u t x + ε) ^ 3 * q t x ∂μ := by
          apply integral_nonneg
          intro x
          have := hpos _ (hu0 t ht'.le x)
          exact mul_nonneg (by positivity) (hq0 t ht'.le x)
        have hB : -Sg ≤ ∫ x, -1 / (u t x + ε) ^ 2 * u t x ^ 2 ∂σ := by
          have hb := norm_integral_le_of_norm_le_const (μ := σ)
            (f := fun x => -1 / (u t x + ε) ^ 2 * u t x ^ 2) (C := 1)
            (Eventually.of_forall fun x => by
              have h0 := hu0 t ht'.le x
              have h1 := hpos _ h0
              rw [Real.norm_eq_abs, abs_le]
              constructor
              · rw [neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, one_mul,
                  div_le_one (by positivity)]
                nlinarith
              · have : 0 ≤ 1 / (u t x + ε) ^ 2 * u t x ^ 2 := by positivity
                rw [neg_div, neg_mul]; linarith)
          rw [one_mul, Real.norm_eq_abs, abs_le] at hb
          exact hb.1
        linarith
    have hmono := hanti (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)) (show (0:ℝ) ≤ t from ht) ht
    simp only [zero_mul, zero_div, sub_zero] at hmono
    -- lower bound for `Φ t`
    have hlow : m / (C * Real.exp (-c * t) + ε) ≤ Φ t := by
      have hle : ∀ x, 1 / (C * Real.exp (-c * t) + ε) ≤ 1 / (u t x + ε) := fun x =>
        one_div_le_one_div_of_le (hpos _ (hu0 t ht x)) (by linarith [hdec t ht x])
      have := integral_mono (integrable_const _) (hint t ht) hle
      rw [integral_const, smul_eq_mul] at this
      calc m / (C * Real.exp (-c * t) + ε) = m * (1 / (C * Real.exp (-c * t) + ε)) := by ring
        _ ≤ Φ t := this
    -- upper bound for `Φ 0`
    have hup : Φ 0 ≤ m / ε - s * a / (ε * (a + ε)) := by
      have hle : ∀ x, 1 / (u 0 x + ε) ≤
          1 / ε - S.indicator (fun _ => 1 / ε - 1 / (a + ε)) x := by
        intro x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          have := hSa x hx
          rw [sub_sub_cancel]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        · rw [indicator_of_notMem hx, sub_zero]
          exact one_div_le_one_div_of_le hε (by linarith [hu0 0 le_rfl x])
      have hi2 : Integrable (fun x => 1 / ε - S.indicator (fun _ => 1 / ε - 1 / (a + ε)) x) μ :=
        (integrable_const _).sub ((integrable_const _).indicator hSm)
      have := integral_mono (hint 0 le_rfl) hi2 hle
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator hSm),
        integral_const, integral_indicator_const _ hSm, smul_eq_mul, smul_eq_mul] at this
      calc Φ 0 ≤ m * (1 / ε) - s * (1 / ε - 1 / (a + ε)) := this
        _ = m / ε - s * a / (ε * (a + ε)) := by field_simp; ring
    linarith
  -- now let `ε = exp(-c t/2)` and `t → ∞`
  set e : ℝ → ℝ := fun t => Real.exp (-(c / 2) * t) with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < c / 2 by positivity))
    refine this.congr fun t => ?_
    simp only [Function.comp, id, he, neg_mul]
  have het : Tendsto (fun t => e t * t) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop (show 0 < c / 2 by positivity))
    have h2 := h1.const_mul (2 / c)
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, id, pow_one, he]
    field_simp
  let f : ℝ → ℝ := fun t =>
    m / (C * e t + 1) - m + s * a / (a + e t) - e t * t * Sg / 2
  have hf : Tendsto f atTop (𝓝 (m / (C * 0 + 1) - m + s * a / (a + 0) - 0 * Sg / 2)) := by
    refine (((tendsto_const_nhds.div ((he0.const_mul C).add_const 1) (by simp)).sub
      tendsto_const_nhds).add (tendsto_const_nhds.div (he0.const_add a) (by simp; linarith))).sub
      ((het.mul_const Sg).div_const 2)
  have hlim : m / (C * 0 + 1) - m + s * a / (a + 0) - 0 * Sg / 2 = s := by
    field_simp; ring
  rw [hlim] at hf
  have hev := (hf.eventually (lt_mem_nhds hS)).and (eventually_ge_atTop 0)
  obtain ⟨t, hft, ht⟩ := hev.exists
  have hep : 0 < e t := Real.exp_pos _
  have hk := key (e t) hep t ht
  have hexp : Real.exp (-c * t) = e t * e t := by
    simp only [he, ← Real.exp_add]; ring_nf
  rw [hexp] at hk
  have : f t ≤ 0 := by
    have hpa : 0 < a + e t := by linarith
    have hden : 0 < C * e t + 1 := by positivity
    have heq : f t = e t * (m / (C * (e t * e t) + e t) - (m / e t - s * a / (e t * (a + e t))
        + t * Sg / 2)) := by
      simp only [f]
      field_simp
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hep.le (by linarith)
  linarith
