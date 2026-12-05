import OMAStatements.S_mo_333683

open Filter Topology MeasureTheory OMA.S_mo_333683

/-!
# Proof of space-derivative results for 1D ODEs with monotone source (MathOverflow 333683)

We establish all five parts of `OMA.S_mo_333683.main`:
1. Squared-distance contraction, forward uniqueness, comparison principle, order preservation,
   1-Lipschitz space bound, derivative bounds `0 ≤ d ≤ 1`, and the dissipative exponential bound.
2. Autonomous semigroup property and the exact non-smooth space-derivative formula
   `HasDerivAt (Φ t) (f (Φ t x) / f x) x` whenever `f x ≠ 0`.
3. Separable non-autonomous extension `f(t, y) = g(t) * h(y)`.
4. Classical smooth variational exponential formula `w t = exp (∫_0^t df_y)`.
5. Complete verification of the canonical non-Lipschitz coalescence example `sqrtSource` / `sqrtFlow`.
-/

/-! ### Helper calculus lemmas -/

private lemma hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hEq : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [max_eq_left (le_of_lt hy)]
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    simpa [max_eq_left (le_of_lt hx)] using h0.congr_of_eventuallyEq hEq
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [max_self, mul_zero, zero_pow two_ne_zero, sub_zero, zero_add]
    have hnorm : Tendsto (fun t : ℝ => ‖t⁻¹ • (max 0 t) ^ 2‖) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => ‖t‖) (fun t => ?_) ?_
      · simp only [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_pow, abs_abs]
        by_cases ht : t = 0
        · simp [ht]
        · have hle : |max 0 t| ≤ |t| := by
            rcases le_total 0 t with h | h
            · simp [max_eq_right h]
            · simp [max_eq_left h]
          have h1 : |max 0 t| ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg (max 0 t), abs_nonneg t]
          have hpos : 0 < |t| := abs_pos.mpr ht
          calc |t|⁻¹ * |max 0 t| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hpos))
            _ = |t| := by field_simp
      · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hEq : (fun y : ℝ => (max 0 y) ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [max_eq_right (le_of_lt hy)]
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    simpa [max_eq_right (le_of_lt hx)] using hsq.congr_of_eventuallyEq hEq

private lemma hasDerivAt_comp' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun y => f (g y)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_max_zero_sq {u : ℝ → ℝ} {u' t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => (max 0 (u s)) ^ 2) (2 * max 0 (u t) * u') t :=
  hasDerivAt_comp' hu (hasDerivAt_posPart_sq (u t))

private lemma antitone_mul_sub_nonpos {f : ℝ → ℝ} (hf : Antitone f) (a b : ℝ) :
    (b - a) * (f b - f a) ≤ 0 := by
  rcases le_total a b with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hf h))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (hf h))

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {g : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    AntitoneOn g (Set.Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont ?_ ?_
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, hd, _⟩ := hderiv t ht
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    obtain ⟨d, hd, hd0⟩ := hderiv t ht
    rwa [hd.deriv]

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {g : ℝ → ℝ}
    (hderiv : ∀ t, 0 ≤ t → ∃ d, HasDerivAt g d t ∧ d ≤ 0) :
    AntitoneOn g (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
  · intro t ht
    obtain ⟨d, hd, _⟩ := hderiv t ht
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro t ht
    obtain ⟨d, hd, _⟩ := hderiv t (le_of_lt ht)
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    obtain ⟨d, hd, hd0⟩ := hderiv t (le_of_lt ht)
    rwa [hd.deriv]

/-! ### Part 1: Uniqueness, comparison, 1-Lipschitz contraction, and dissipative bound -/

private lemma two_sol_properties (f : ℝ → ℝ → ℝ) (y₁ y₂ : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ t → Antitone (f t))
    (hy₁ : ∀ t, 0 ≤ t → HasDerivAt y₁ (f t (y₁ t)) t)
    (hy₂ : ∀ t, 0 ≤ t → HasDerivAt y₂ (f t (y₂ t)) t) :
    (∀ t, 0 ≤ t → |y₂ t - y₁ t| ≤ |y₂ 0 - y₁ 0|) ∧
    (y₁ 0 = y₂ 0 → ∀ t, 0 ≤ t → y₁ t = y₂ t) ∧
    (y₁ 0 ≤ y₂ 0 → ∀ t, 0 ≤ t → y₁ t ≤ y₂ t) := by
  have hsq_anti : AntitoneOn (fun t => (y₂ t - y₁ t) ^ 2) (Set.Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos fun t ht => ?_
    have hd : HasDerivAt (fun s => (y₂ s - y₁ s) ^ 2)
        (2 * (y₂ t - y₁ t) * (f t (y₂ t) - f t (y₁ t))) t := by
      have hsub := (hy₂ t ht).fun_sub (hy₁ t ht)
      have hpow := hasDerivAt_comp' hsub (hasDerivAt_pow 2 (y₂ t - y₁ t))
      simpa [mul_assoc] using hpow
    refine ⟨_, hd, ?_⟩
    have hle := antitone_mul_sub_nonpos (hf t ht) (y₁ t) (y₂ t)
    nlinarith
  have habs : ∀ t, 0 ≤ t → |y₂ t - y₁ t| ≤ |y₂ 0 - y₁ 0| := by
    intro t ht
    have hle : (y₂ t - y₁ t) ^ 2 ≤ (y₂ 0 - y₁ 0) ^ 2 := hsq_anti Set.self_mem_Ici ht ht
    have hsqrt := Real.sqrt_le_sqrt hle
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  have huniq : y₁ 0 = y₂ 0 → ∀ t, 0 ≤ t → y₁ t = y₂ t := by
    intro h0 t ht
    have h := habs t ht
    rw [h0, sub_self, abs_zero] at h
    have hzero : y₂ t - y₁ t = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    linarith
  have hcomp : y₁ 0 ≤ y₂ 0 → ∀ t, 0 ≤ t → y₁ t ≤ y₂ t := by
    intro h0 t ht
    have hg_anti : AntitoneOn (fun s => (max 0 (y₁ s - y₂ s)) ^ 2) (Set.Ici 0) := by
      refine antitoneOn_Ici_of_hasDerivAt_nonpos fun s hs => ?_
      have hd := hasDerivAt_max_zero_sq ((hy₁ s hs).fun_sub (hy₂ s hs))
      refine ⟨_, hd, ?_⟩
      rcases le_total (y₁ s) (y₂ s) with hle | hle
      · rw [max_eq_left (sub_nonpos.mpr hle)]
        simp
      · have hpos : 0 ≤ max 0 (y₁ s - y₂ s) := le_max_left _ _
        have hanti : f s (y₁ s) - f s (y₂ s) ≤ 0 := sub_nonpos.mpr (hf s hs hle)
        nlinarith
    have hle : (max 0 (y₁ t - y₂ t)) ^ 2 ≤ (max 0 (y₁ 0 - y₂ 0)) ^ 2 :=
      hg_anti Set.self_mem_Ici ht ht
    have hzero : (max 0 (y₁ 0 - y₂ 0)) ^ 2 = 0 := by
      rw [max_eq_left (sub_nonpos.mpr h0), zero_pow two_ne_zero]
    rw [hzero] at hle
    have hmax0 : max 0 (y₁ t - y₂ t) = 0 := by
      nlinarith [sq_nonneg (max 0 (y₁ t - y₂ t)), le_max_left 0 (y₁ t - y₂ t)]
    have : y₁ t - y₂ t ≤ 0 := by
      have := le_max_right 0 (y₁ t - y₂ t)
      linarith
    linarith
  exact ⟨habs, huniq, hcomp⟩

private lemma monotoneFlow_order_lip {f Φ : ℝ → ℝ → ℝ} (hΦ : IsMonotoneFlow f Φ) :
    ∀ x₁ x₂ s t, x₁ ≤ x₂ → 0 ≤ s → s ≤ t →
      0 ≤ Φ t x₂ - Φ t x₁ ∧ Φ t x₂ - Φ t x₁ ≤ Φ s x₂ - Φ s x₁ ∧
        Φ s x₂ - Φ s x₁ ≤ x₂ - x₁ := by
  intro x₁ x₂ s t hx hs hst
  have hord : ∀ r, 0 ≤ r → Φ r x₁ ≤ Φ r x₂ := by
    have h := (two_sol_properties f (fun r => Φ r x₁) (fun r => Φ r x₂) hΦ.1
      (hΦ.2.2 x₁) (hΦ.2.2 x₂)).2.2
    rw [hΦ.2.1 x₁, hΦ.2.1 x₂] at h
    exact h hx
  have hanti : AntitoneOn (fun r => Φ r x₂ - Φ r x₁) (Set.Ici 0) := by
    refine antitoneOn_Ici_of_hasDerivAt_nonpos fun r hr => ?_
    refine ⟨f r (Φ r x₂) - f r (Φ r x₁), (hΦ.2.2 x₂ r hr).fun_sub (hΦ.2.2 x₁ r hr), ?_⟩
    exact sub_nonpos.mpr (hΦ.1 r hr (hord r hr))
  have ht0 : 0 ≤ t := le_trans hs hst
  refine ⟨sub_nonneg.mpr (hord t ht0), hanti hs ht0 hst, ?_⟩
  have h0s : Φ s x₂ - Φ s x₁ ≤ Φ 0 x₂ - Φ 0 x₁ := hanti Set.self_mem_Ici hs hs
  rwa [hΦ.2.1 x₂, hΦ.2.1 x₁] at h0s

private lemma monotoneFlow_deriv_bound {f Φ : ℝ → ℝ → ℝ} (hΦ : IsMonotoneFlow f Φ)
    {t x d : ℝ} (ht : 0 ≤ t) (hd : HasDerivAt (Φ t) d x) : 0 ≤ d ∧ d ≤ 1 := by
  have htend : Tendsto (fun h : ℝ => h⁻¹ * (Φ t (x + h) - Φ t x)) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
  have hge : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ h⁻¹ * (Φ t (x + h) - Φ t x) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    have hdiff := (monotoneFlow_order_lip hΦ x (x + h) 0 t (by linarith) le_rfl ht).1
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) hdiff
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ * (Φ t (x + h) - Φ t x) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    have hord := monotoneFlow_order_lip hΦ x (x + h) 0 t (by linarith) le_rfl ht
    have hdiff : Φ t (x + h) - Φ t x ≤ h := by linarith
    calc h⁻¹ * (Φ t (x + h) - Φ t x) ≤ h⁻¹ * h :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (le_of_lt hpos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  exact ⟨ge_of_tendsto htend hge, le_of_tendsto htend hle⟩

private lemma monotoneFlow_dissipative {f Φ : ℝ → ℝ → ℝ} (hΦ : IsMonotoneFlow f Φ)
    {μ : ℝ → ℝ} (hμ_cont : ContinuousOn μ (Set.Ici 0))
    (hμ : ∀ t, 0 ≤ t → ∀ y₁ y₂, y₁ ≤ y₂ → f t y₂ - f t y₁ ≤ -(μ t) * (y₂ - y₁)) :
    (∀ x₁ x₂ t, x₁ ≤ x₂ → 0 ≤ t →
      0 ≤ Φ t x₂ - Φ t x₁ ∧
      Φ t x₂ - Φ t x₁ ≤ (x₂ - x₁) * Real.exp (-(∫ s in (0 : ℝ)..t, μ s))) ∧
    (∀ t x d, 0 ≤ t → HasDerivAt (Φ t) d x →
      0 ≤ d ∧ d ≤ Real.exp (-(∫ s in (0 : ℝ)..t, μ s))) := by
  have hbound : ∀ x₁ x₂ t, x₁ ≤ x₂ → 0 ≤ t →
      0 ≤ Φ t x₂ - Φ t x₁ ∧
      Φ t x₂ - Φ t x₁ ≤ (x₂ - x₁) * Real.exp (-(∫ s in (0 : ℝ)..t, μ s)) := by
    intro x₁ x₂ t hx ht
    have hnonneg : 0 ≤ Φ t x₂ - Φ t x₁ :=
      (monotoneFlow_order_lip hΦ x₁ x₂ 0 t hx le_rfl ht).1
    refine ⟨hnonneg, ?_⟩
    let M : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, μ s
    let E : ℝ → ℝ := fun r => (Φ r x₂ - Φ r x₁) * Real.exp (M r)
    have hM_cont : ContinuousOn M (Set.Icc 0 t) := by
      have hμ_int : IntervalIntegrable μ volume 0 t :=
        (hμ_cont.mono (by intro s hs; rw [Set.uIcc_of_le ht] at hs; exact hs.1)).intervalIntegrable
      simpa [M, Set.uIcc_of_le ht] using
        intervalIntegral.continuousOn_primitive_interval' hμ_int
          (by rw [Set.uIcc_of_le ht]; exact Set.left_mem_Icc.mpr ht)
    have hΦ_cont : ContinuousOn (fun r => Φ r x₂ - Φ r x₁) (Set.Icc 0 t) := by
      intro r hr
      exact ((hΦ.2.2 x₂ r hr.1).fun_sub (hΦ.2.2 x₁ r hr.1)).continuousAt.continuousWithinAt
    have hE_cont : ContinuousOn E (Set.Icc 0 t) :=
      hΦ_cont.mul (Real.continuous_exp.comp_continuousOn hM_cont)
    have hE_anti : AntitoneOn E (Set.Icc 0 t) := by
      refine antitoneOn_Icc_of_hasDerivAt_nonpos hE_cont fun r hr => ?_
      have hr0 : 0 ≤ r := le_of_lt hr.1
      have hIoo_sub : Set.Ioo 0 t ⊆ Set.Ici 0 := fun s hs => le_of_lt hs.1
      have hμ_at : ContinuousAt μ r :=
        (hμ_cont.mono hIoo_sub).continuousAt (isOpen_Ioo.mem_nhds hr)
      have hμ_meas : StronglyMeasurableAtFilter μ (𝓝 r) :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hμ_cont.mono hIoo_sub) r hr
      have hμ_int : IntervalIntegrable μ volume 0 r :=
        (hμ_cont.mono (by intro s hs; rw [Set.uIcc_of_le hr0] at hs; exact hs.1)).intervalIntegrable
      have hM_deriv : HasDerivAt M (μ r) r :=
        intervalIntegral.integral_hasDerivAt_right hμ_int hμ_meas hμ_at
      have hdiff_deriv : HasDerivAt (fun s => Φ s x₂ - Φ s x₁) (f r (Φ r x₂) - f r (Φ r x₁)) r :=
        (hΦ.2.2 x₂ r hr0).fun_sub (hΦ.2.2 x₁ r hr0)
      have hE_deriv : HasDerivAt E
          (((f r (Φ r x₂) - f r (Φ r x₁)) + μ r * (Φ r x₂ - Φ r x₁)) * Real.exp (M r)) r := by
        rw [show ((f r (Φ r x₂) - f r (Φ r x₁)) + μ r * (Φ r x₂ - Φ r x₁)) * Real.exp (M r) =
            (f r (Φ r x₂) - f r (Φ r x₁)) * Real.exp (M r) +
              (Φ r x₂ - Φ r x₁) * (Real.exp (M r) * μ r) by ring]
        exact hdiff_deriv.fun_mul (hasDerivAt_comp' hM_deriv (Real.hasDerivAt_exp (M r)))
      refine ⟨_, hE_deriv, ?_⟩
      have hord : Φ r x₁ ≤ Φ r x₂ := by
        have := (monotoneFlow_order_lip hΦ x₁ x₂ 0 r hx le_rfl hr0).1
        linarith
      have h1 : f r (Φ r x₂) - f r (Φ r x₁) ≤ -(μ r) * (Φ r x₂ - Φ r x₁) :=
        hμ r hr0 (Φ r x₁) (Φ r x₂) hord
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt (Real.exp_pos _))
    have hEt : E t ≤ E 0 := hE_anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hE0 : E 0 = x₂ - x₁ := by
      simp [E, M, hΦ.2.1]
    rw [hE0] at hEt
    have hmul := mul_le_mul_of_nonneg_right hEt (le_of_lt (Real.exp_pos (-(M t))))
    have hcancel : E t * Real.exp (-(M t)) = Φ t x₂ - Φ t x₁ := by
      simp only [E, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hcancel] at hmul
  refine ⟨hbound, fun t x d ht hd => ?_⟩
  have hge : 0 ≤ d := (monotoneFlow_deriv_bound hΦ ht hd).1
  have htend : Tendsto (fun h : ℝ => h⁻¹ * (Φ t (x + h) - Φ t x)) (𝓝[>] 0) (𝓝 d) := by
    simpa [smul_eq_mul] using hd.tendsto_slope_zero_right
  have hle : ∀ᶠ h : ℝ in 𝓝[>] 0,
      h⁻¹ * (Φ t (x + h) - Φ t x) ≤ Real.exp (-(∫ s in (0 : ℝ)..t, μ s)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hpos : 0 < h := hh
    have hb := (hbound x (x + h) t (by linarith) ht).2
    have hdiff : Φ t (x + h) - Φ t x ≤ h * Real.exp (-(∫ s in (0 : ℝ)..t, μ s)) := by
      simpa [add_sub_cancel_left] using hb
    calc h⁻¹ * (Φ t (x + h) - Φ t x)
        ≤ h⁻¹ * (h * Real.exp (-(∫ s in (0 : ℝ)..t, μ s))) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (le_of_lt hpos))
      _ = Real.exp (-(∫ s in (0 : ℝ)..t, μ s)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  exact ⟨hge, le_of_tendsto htend hle⟩

/-! ### Part 2: Autonomous semigroup property and exact non-smooth space-derivative formula -/

private lemma autonomous_semigroup {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hΦ : IsMonotoneFlow (fun _ => f) Φ) :
    ∀ t s x, 0 ≤ t → 0 ≤ s → Φ (t + s) x = Φ t (Φ s x) := by
  intro t s x ht hs
  have huniq := (two_sol_properties (fun _ => f) (fun r => Φ (r + s) x) (fun r => Φ r (Φ s x))
    hΦ.1
    (fun r hr => by
      have h1 := hΦ.2.2 x (r + s) (add_nonneg hr hs)
      have h2 : HasDerivAt (fun u : ℝ => u + s) 1 r := (hasDerivAt_id r).add_const s
      simpa using hasDerivAt_comp' h2 h1)
    (hΦ.2.2 (Φ s x))).2.1
  refine huniq ?_ t ht
  simp [hΦ.2.1]

private lemma flow_hits_target_pos {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hf_cont : Continuous f) (hΦ : IsMonotoneFlow (fun _ => f) Φ)
    {a b : ℝ} (hpos : ∀ u ∈ Set.Icc a b, 0 < f u) (hab : a < b) :
    Φ (∫ u in a..b, (f u)⁻¹) a = b := by
  let τ : ℝ → ℝ := fun u => ∫ v in a..u, (f v)⁻¹
  let T : ℝ := τ b
  have hf_inv_cont : ContinuousOn (fun u => (f u)⁻¹) (Set.Icc a b) :=
    hf_cont.continuousOn.inv₀ fun u hu => ne_of_gt (hpos u hu)
  have hτ_cont : ContinuousOn τ (Set.Icc a b) := by
    have hint : IntervalIntegrable (fun u => (f u)⁻¹) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hab)]
      exact hf_inv_cont.integrableOn_Icc
    simpa [τ, Set.uIcc_of_le (le_of_lt hab)] using
      intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [Set.uIcc_of_le (le_of_lt hab)]; exact Set.left_mem_Icc.mpr (le_of_lt hab))
  have hτ_deriv : ∀ u ∈ Set.Ioo a b, HasDerivAt τ (f u)⁻¹ u := by
    intro u hu
    have hsub : Set.Ioo a b ⊆ Set.Icc a b := Set.Ioo_subset_Icc_self
    have hcont_at : ContinuousAt (fun v => (f v)⁻¹) u :=
      (hf_inv_cont.mono hsub).continuousAt (isOpen_Ioo.mem_nhds hu)
    have hmeas : StronglyMeasurableAtFilter (fun v => (f v)⁻¹) (𝓝 u) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf_inv_cont.mono hsub) u hu
    have hint : IntervalIntegrable (fun v => (f v)⁻¹) volume a u := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hu.1)]
      exact (hf_inv_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hu.2))).integrableOn_Icc
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hτ_strict : StrictMonoOn τ (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hτ_cont ?_
    rw [interior_Icc]
    intro u hu
    rw [(hτ_deriv u hu).deriv]
    exact inv_pos.mpr (hpos u (Set.Ioo_subset_Icc_self hu))
  have hτa : τ a = 0 := intervalIntegral.integral_same
  have hT_pos : 0 < T := by
    rw [← hτa]
    exact hτ_strict (Set.left_mem_Icc.mpr (le_of_lt hab)) (Set.right_mem_Icc.mpr (le_of_lt hab)) hab
  have hmaps : Set.MapsTo τ (Set.Icc a b) (Set.Icc 0 T) := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [← hτa]
      exact hτ_strict.monotoneOn (Set.left_mem_Icc.mpr (le_of_lt hab)) hu hu.1
    · exact hτ_strict.monotoneOn hu (Set.right_mem_Icc.mpr (le_of_lt hab)) hu.2
  have hsurj : Set.SurjOn τ (Set.Icc a b) (Set.Icc 0 T) := by
    show Set.Icc 0 T ⊆ τ '' Set.Icc a b
    simpa [hτa, T] using intermediate_value_Icc (le_of_lt hab) hτ_cont
  have hbij : Set.BijOn τ (Set.Icc a b) (Set.Icc 0 T) := ⟨hmaps, hτ_strict.injOn, hsurj⟩
  let e : Set.Icc a b ≃ Set.Icc 0 T := hbij.equiv τ
  have he_cont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp hτ_cont
  let hHomeo : Set.Icc a b ≃ₜ Set.Icc 0 T := he_cont.homeoOfEquivCompactToT2
  let ψ : ℝ → ℝ := fun s => if hs : s ∈ Set.Icc 0 T then (hHomeo.symm ⟨s, hs⟩ : ℝ) else a
  have hψ_mem : ∀ s ∈ Set.Icc 0 T, ψ s ∈ Set.Icc a b := fun s hs => by
    simp only [ψ, dif_pos hs]
    exact (hHomeo.symm ⟨s, hs⟩).2
  have hτψ : ∀ s ∈ Set.Icc 0 T, τ (ψ s) = s := fun s hs => by
    simp only [ψ, dif_pos hs]
    have := hHomeo.apply_symm_apply ⟨s, hs⟩
    exact congrArg Subtype.val this
  have hψτ : ∀ u ∈ Set.Icc a b, ψ (τ u) = u := fun u hu => by
    have hmem : τ u ∈ Set.Icc 0 T := hmaps hu
    simp only [ψ, dif_pos hmem]
    exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨u, hu⟩)
  have hψ0 : ψ 0 = a := by
    rw [← hτa]
    exact hψτ a (Set.left_mem_Icc.mpr (le_of_lt hab))
  have hψT : ψ T = b := hψτ b (Set.right_mem_Icc.mpr (le_of_lt hab))
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 T) := by
    have hsub : Continuous (fun s : Set.Icc 0 T => (hHomeo.symm s : ℝ)) :=
      continuous_subtype_val.comp hHomeo.symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine hsub.congr fun s => ?_
    simp only [Set.domRestrict_apply, ψ, dif_pos s.2]
  have hψ_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt ψ (f (ψ s)) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
    have hψs_cc : ψ s ∈ Set.Icc a b := hψ_mem s hs_cc
    have hψs_oo : ψ s ∈ Set.Ioo a b := by
      refine ⟨lt_of_le_of_ne hψs_cc.1 ?_, lt_of_le_of_ne hψs_cc.2 ?_⟩
      · intro hEq
        have := hτψ s hs_cc
        rw [← hEq, hτa] at this
        linarith [hs.1]
      · intro hEq
        have := hτψ s hs_cc
        rw [hEq] at this
        linarith [hs.2]
    have hψ_at : ContinuousAt ψ s := hψ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hτ_at : HasDerivAt τ (f (ψ s))⁻¹ (ψ s) := hτ_deriv (ψ s) hψs_oo
    have hne : (f (ψ s))⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hpos (ψ s) hψs_cc))
    have hev : ∀ᶠ y in 𝓝 s, τ (ψ y) = y := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with y hy
      exact hτψ y hy
    simpa [inv_inv] using hτ_at.of_local_left_inverse hψ_at hne hev
  have hD_cont : ContinuousOn (fun s => (ψ s - Φ s a) ^ 2) (Set.Icc 0 T) := by
    have hΦ_cont : ContinuousOn (fun s => Φ s a) (Set.Icc 0 T) := fun s hs =>
      (hΦ.2.2 a s hs.1).continuousAt.continuousWithinAt
    exact (hψ_cont.sub hΦ_cont).pow 2
  have hD_anti : AntitoneOn (fun s => (ψ s - Φ s a) ^ 2) (Set.Icc 0 T) := by
    refine antitoneOn_Icc_of_hasDerivAt_nonpos hD_cont fun s hs => ?_
    have hsub := (hψ_deriv s hs).fun_sub (hΦ.2.2 a s (le_of_lt hs.1))
    have hd : HasDerivAt (fun r => (ψ r - Φ r a) ^ 2)
        (2 * (ψ s - Φ s a) * (f (ψ s) - f (Φ s a))) s := by
      simpa [mul_assoc] using hasDerivAt_comp' hsub (hasDerivAt_pow 2 (ψ s - Φ s a))
    refine ⟨_, hd, ?_⟩
    have hle := antitone_mul_sub_nonpos (hΦ.1 0 le_rfl) (Φ s a) (ψ s)
    nlinarith
  have hDT : (ψ T - Φ T a) ^ 2 ≤ (ψ 0 - Φ 0 a) ^ 2 :=
    hD_anti (Set.left_mem_Icc.mpr (le_of_lt hT_pos))
      (Set.right_mem_Icc.mpr (le_of_lt hT_pos)) (le_of_lt hT_pos)
  rw [hψ0, hΦ.2.1 a, sub_self, zero_pow two_ne_zero] at hDT
  have hEq : ψ T = Φ T a := by
    have : (ψ T - Φ T a) ^ 2 = 0 := le_antisymm hDT (sq_nonneg _)
    have h0 : ψ T - Φ T a = 0 := sq_eq_zero_iff.mp this
    linarith
  rw [← hEq, hψT]

private lemma flow_hits_target {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hf_cont : Continuous f) (hΦ : IsMonotoneFlow (fun _ => f) Φ)
    {a b : ℝ} (hne : ∀ u ∈ Set.uIcc a b, f u ≠ 0)
    (hT : 0 ≤ ∫ u in a..b, (f u)⁻¹) :
    Φ (∫ u in a..b, (f u)⁻¹) a = b := by
  by_cases hab : a = b
  · subst hab
    simp [hΦ.2.1]
  have hsign : (∀ u ∈ Set.uIcc a b, 0 < f u) ∨ (∀ u ∈ Set.uIcc a b, f u < 0) := by
    rcases lt_or_gt_of_ne (hne a Set.left_mem_uIcc) with hfa | hfa
    · right
      intro u hu
      by_contra hge
      push Not at hge
      have hpos : 0 < f u := lt_of_le_of_ne hge (Ne.symm (hne u hu))
      have h0mem : (0 : ℝ) ∈ Set.Icc (f a) (f u) := ⟨le_of_lt hfa, le_of_lt hpos⟩
      have hsub : Set.uIcc a u ⊆ Set.uIcc a b :=
        Set.uIcc_subset_uIcc Set.left_mem_uIcc hu
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf_cont.continuousOn) (Set.Icc_subset_uIcc h0mem)
      exact hne c (hsub hc) hfc
    · left
      intro u hu
      by_contra hle
      push Not at hle
      have hneg : f u < 0 := lt_of_le_of_ne hle (hne u hu)
      have h0mem : (0 : ℝ) ∈ Set.Icc (f u) (f a) := ⟨le_of_lt hneg, le_of_lt hfa⟩
      have hsub : Set.uIcc u a ⊆ Set.uIcc a b :=
        Set.uIcc_subset_uIcc hu Set.left_mem_uIcc
      obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf_cont.continuousOn) (Set.Icc_subset_uIcc h0mem)
      exact hne c (hsub hc) hfc
  rcases hsign with hpos | hneg
  · have hlt : a < b := by
      by_contra hba
      push Not at hba
      have hba' : b < a := lt_of_le_of_ne hba (Ne.symm hab)
      have hpos_int : 0 < ∫ u in b..a, (f u)⁻¹ := by
        refine intervalIntegral.integral_pos hba' ?_ (fun u hu => ?_)
          ⟨b, Set.left_mem_Icc.mpr (le_of_lt hba'), ?_⟩
        · exact hf_cont.continuousOn.inv₀ fun u hu =>
            ne_of_gt (hpos u (by rwa [Set.uIcc_of_ge (le_of_lt hba')]))
        · exact le_of_lt (inv_pos.mpr (hpos u (by
            rw [Set.uIcc_of_ge (le_of_lt hba')]
            exact ⟨le_of_lt hu.1, hu.2⟩)))
        · exact inv_pos.mpr (hpos b Set.right_mem_uIcc)
      rw [intervalIntegral.integral_symm b a] at hT
      linarith
    exact flow_hits_target_pos hf_cont hΦ
      (fun u hu => hpos u (by rwa [Set.uIcc_of_le (le_of_lt hlt)])) hlt
  · -- Reduce `f < 0` to `f > 0` via negation `y ↦ -y`
    let f' : ℝ → ℝ := fun y => -f (-y)
    let Φ' : ℝ → ℝ → ℝ := fun t x => -Φ t (-x)
    have hf'_cont : Continuous f' := (hf_cont.comp continuous_neg).neg
    have hΦ' : IsMonotoneFlow (fun _ => f') Φ' := by
      refine ⟨fun _ _ y₁ y₂ hy => ?_, fun x => ?_, fun x t ht => ?_⟩
      · exact neg_le_neg (hΦ.1 0 le_rfl (neg_le_neg hy))
      · simp [Φ', hΦ.2.1]
      · simpa [f', Φ'] using (hΦ.2.2 (-x) t ht).fun_neg
    have hlt : -a < -b := by
      by_contra hba
      push Not at hba
      have hab' : a < b := lt_of_le_of_ne (by linarith) hab
      have hpos_int : 0 < ∫ u in a..b, -(f u)⁻¹ := by
        refine intervalIntegral.integral_pos hab' ?_ (fun u hu => ?_)
          ⟨a, Set.left_mem_Icc.mpr (le_of_lt hab'), ?_⟩
        · exact (hf_cont.continuousOn.inv₀ fun u hu =>
            ne_of_lt (hneg u (by rwa [Set.uIcc_of_le (le_of_lt hab')]))).neg
        · exact le_of_lt (neg_pos.mpr (inv_neg''.mpr (hneg u (by
            rw [Set.uIcc_of_le (le_of_lt hab')]
            exact ⟨le_of_lt hu.1, hu.2⟩))))
        · exact neg_pos.mpr (inv_neg''.mpr (hneg a Set.left_mem_uIcc))
      rw [intervalIntegral.integral_neg] at hpos_int
      linarith
    have hpos' : ∀ u ∈ Set.Icc (-a) (-b), 0 < f' u := by
      intro u hu
      have hmem : -u ∈ Set.uIcc a b := by
        rw [Set.uIcc_of_ge (by linarith : b ≤ a)]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact neg_pos.mpr (hneg (-u) hmem)
    have hint_eq : ∫ u in (-a)..(-b), (f' u)⁻¹ = ∫ u in a..b, (f u)⁻¹ := by
      have h1 : ∫ u in (-a)..(-b), (f' u)⁻¹ = ∫ u in (-a)..(-b), -((f (-u))⁻¹) := by
        simp [f', inv_neg]
      rw [h1, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun u => (f u)⁻¹)]
      simp [intervalIntegral.integral_symm b a]
    have hhit := flow_hits_target_pos hf'_cont hΦ' hpos' hlt
    rw [hint_eq] at hhit
    simp only [Φ', neg_neg] at hhit
    linarith

private lemma autonomous_space_deriv {f : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}
    (hf_cont : Continuous f) (hΦ : IsMonotoneFlow (fun _ => f) Φ)
    {t x : ℝ} (ht : 0 ≤ t) (hfx : f x ≠ 0) :
    HasDerivAt (Φ t) (f (Φ t x) / f x) x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hEq : Φ 0 = id := funext hΦ.2.1
    rw [hEq, id_eq, div_self hfx]
    exact hasDerivAt_id x
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (|f x| / 2)
      (half_pos (abs_pos.mpr hfx))
    have hne_ball : ∀ u ∈ Set.Ioo (x - δ) (x + δ), f u ≠ 0 := by
      intro u hu h0
      have hdist : dist u x < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h := hδ hdist
      rw [h0, Real.dist_eq, zero_sub, abs_neg] at h
      linarith [abs_pos.mpr hfx]
    let τ : ℝ → ℝ := fun y => ∫ u in x..y, (f u)⁻¹
    have hτ_deriv : HasDerivAt τ (f x)⁻¹ x := by
      have hcont_on : ContinuousOn (fun u => (f u)⁻¹) (Set.Ioo (x - δ) (x + δ)) :=
        hf_cont.continuousOn.inv₀ hne_ball
      have hx_mem : x ∈ Set.Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
      exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont_on x hx_mem)
        (hcont_on.continuousAt (isOpen_Ioo.mem_nhds hx_mem))
    have hτx : τ x = 0 := intervalIntegral.integral_same
    have hτ_cont : ContinuousAt τ x := hτ_deriv.continuousAt
    have hτ_small : ∀ᶠ y in 𝓝 x, |τ y| < t :=
      (continuous_abs.continuousAt.comp hτ_cont).eventually
        (gt_mem_nhds (by simpa [hτx] using ht_pos))
    have hball_mem : Set.Ioo (x - δ) (x + δ) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
    have hlocal : Φ t =ᶠ[𝓝 x] fun y => Φ (t + τ y) x := by
      filter_upwards [hball_mem, hτ_small] with y hy hτy
      have hsub : Set.uIcc x y ⊆ Set.Ioo (x - δ) (x + δ) := by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith [hy.1, hδ_pos], by linarith [hy.2, hδ_pos]⟩
        · exact ⟨by linarith [hy.1, hδ_pos], by linarith [hy.2, hδ_pos]⟩
      rcases le_total 0 (τ y) with hnonneg | hnonpos
      · have hhit : Φ (τ y) x = y :=
          flow_hits_target hf_cont hΦ (fun u hu => hne_ball u (hsub hu)) hnonneg
        calc Φ t y = Φ t (Φ (τ y) x) := by rw [hhit]
          _ = Φ (t + τ y) x := (autonomous_semigroup hΦ t (τ y) x (le_of_lt ht_pos) hnonneg).symm
      · have hneg_nonneg : 0 ≤ ∫ u in y..x, (f u)⁻¹ := by
          rw [intervalIntegral.integral_symm x y]
          linarith
        have hsub' : Set.uIcc y x ⊆ Set.Ioo (x - δ) (x + δ) := by
          rwa [Set.uIcc_comm]
        have hhit : Φ (-τ y) y = x := by
          have := flow_hits_target hf_cont hΦ (fun u hu => hne_ball u (hsub' hu)) hneg_nonneg
          rwa [intervalIntegral.integral_symm x y] at this
        have ht_tau : 0 ≤ t + τ y := by
          have := (abs_lt.mp hτy).1
          linarith
        have hsemi := autonomous_semigroup hΦ (t + τ y) (-τ y) y ht_tau (by linarith)
        rw [hhit] at hsemi
        have hadd : t + τ y + -τ y = t := by ring
        rw [hadd] at hsemi
        exact hsemi
    have hcomp : HasDerivAt (fun y => Φ (t + τ y) x) (f (Φ t x) * (f x)⁻¹) x := by
      have h1 : HasDerivAt (fun s => Φ s x) (f (Φ (t + τ x) x)) (t + τ x) :=
        hΦ.2.2 x (t + τ x) (by linarith [hτx])
      have h2 : HasDerivAt (fun y => t + τ y) (f x)⁻¹ x := hτ_deriv.const_add t
      simpa [hτx] using hasDerivAt_comp' h2 h1
    have hfinal := hcomp.congr_of_eventuallyEq hlocal
    simpa [div_eq_mul_inv] using hfinal

/-! ### Part 3: Separable non-autonomous extension -/

private lemma separable_flow {g h : ℝ → ℝ} {Φ_h : ℝ → ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hh_cont : Continuous h) (hΦ_h : IsMonotoneFlow (fun _ => h) Φ_h) :
    let Φ : ℝ → ℝ → ℝ := fun t x => Φ_h (∫ s in (0 : ℝ)..t, g s) x
    IsMonotoneFlow (fun t y => g t * h y) Φ ∧
    ∀ t x, 0 ≤ t → h x ≠ 0 → HasDerivAt (Φ t) (h (Φ t x) / h x) x := by
  intro Φ
  have hS_nonneg : ∀ t, 0 ≤ t → 0 ≤ ∫ s in (0 : ℝ)..t, g s := fun t ht =>
    intervalIntegral.integral_nonneg ht fun s hs => hg_nonneg s hs.1
  have hS_deriv : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht y₁ y₂ hy
    exact mul_le_mul_of_nonneg_left (hΦ_h.1 0 le_rfl hy) (hg_nonneg t ht)
  · intro x
    simp [Φ, hΦ_h.2.1]
  · intro x t ht
    have h1 := hΦ_h.2.2 x (∫ s in (0 : ℝ)..t, g s) (hS_nonneg t ht)
    have hcomp := hasDerivAt_comp' (hS_deriv t) h1
    simpa [Φ, mul_comm] using hcomp
  · intro t x ht hne
    exact autonomous_space_deriv hh_cont hΦ_h (hS_nonneg t ht) hne

/-! ### Part 4: Classical smooth variational exponential formula -/

private lemma variational_exp_formula {t : ℝ} {w df_y : ℝ → ℝ}
    (ht : 0 ≤ t) (hdf_cont : ContinuousOn df_y (Set.Icc 0 t))
    (hdf_nonpos : ∀ s ∈ Set.Icc 0 t, df_y s ≤ 0)
    (hw0 : w 0 = 1) (hw : ∀ s ∈ Set.Icc 0 t, HasDerivAt w (df_y s * w s) s) :
    w t = Real.exp (∫ s in (0 : ℝ)..t, df_y s) ∧ 0 < w t ∧ w t ≤ 1 := by
  let I : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, df_y r
  let z : ℝ → ℝ := fun s => w s * Real.exp (-(I s))
  have hI_cont : ContinuousOn I (Set.Icc 0 t) := by
    have hint : IntervalIntegrable df_y volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
      exact hdf_cont.integrableOn_Icc
    simpa [I, Set.uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hint
        (by rw [Set.uIcc_of_le ht]; exact Set.left_mem_Icc.mpr ht)
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := fun s hs =>
    (hw s hs).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 t) :=
    hw_cont.mul (Real.continuous_exp.comp_continuousOn hI_cont.neg)
  have hz_deriv0 : ∀ r ∈ Set.Ioo 0 t, HasDerivAt z 0 r := by
    intro r hr_oo
    have hr_cc : r ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hr_oo
    have hsub : Set.Ioo 0 t ⊆ Set.Icc 0 t := Set.Ioo_subset_Icc_self
    have hdf_at : ContinuousAt df_y r :=
      (hdf_cont.mono hsub).continuousAt (isOpen_Ioo.mem_nhds hr_oo)
    have hdf_meas : StronglyMeasurableAtFilter df_y (𝓝 r) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hdf_cont.mono hsub) r hr_oo
    have hdf_int : IntervalIntegrable df_y volume 0 r := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hr_cc.1]
      exact (hdf_cont.mono (Set.Icc_subset_Icc_right hr_cc.2)).integrableOn_Icc
    have hI_deriv : HasDerivAt I (df_y r) r :=
      intervalIntegral.integral_hasDerivAt_right hdf_int hdf_meas hdf_at
    have hexp_deriv : HasDerivAt (fun u => Real.exp (-(I u))) (Real.exp (-(I r)) * (-df_y r)) r :=
      hasDerivAt_comp' hI_deriv.fun_neg (Real.hasDerivAt_exp (-(I r)))
    rw [show (0 : ℝ) = (df_y r * w r) * Real.exp (-(I r)) + w r * (Real.exp (-(I r)) * (-df_y r))
        by ring]
    exact (hw r hr_cc).fun_mul hexp_deriv
  have hz_anti : AntitoneOn z (Set.Icc 0 t) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos hz_cont fun r hr => ⟨0, hz_deriv0 r hr, le_rfl⟩
  have hz_neg_anti : AntitoneOn (fun s => -z s) (Set.Icc 0 t) :=
    antitoneOn_Icc_of_hasDerivAt_nonpos hz_cont.neg fun r hr =>
      ⟨0, by simpa using (hz_deriv0 r hr).fun_neg, le_rfl⟩
  have hle1 : z t ≤ z 0 := hz_anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hle2 : -z t ≤ -z 0 := hz_neg_anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hzt : z t = z 0 := le_antisymm hle1 (by linarith)
  have hz0 : z 0 = 1 := by simp [z, I, hw0]
  rw [hz0] at hzt
  have hwt : w t = Real.exp (I t) := by
    have := congrArg (fun a => a * Real.exp (I t)) hzt
    simpa [z, mul_assoc, ← Real.exp_add] using this
  have hI_nonpos : I t ≤ 0 := by
    have hneg_nonneg : 0 ≤ ∫ s in (0 : ℝ)..t, -df_y s :=
      intervalIntegral.integral_nonneg ht fun s hs => neg_nonneg.mpr (hdf_nonpos s hs)
    rw [intervalIntegral.integral_neg] at hneg_nonneg
    linarith
  refine ⟨hwt, ?_, ?_⟩
  · rw [hwt]; exact Real.exp_pos _
  · rw [hwt]; exact Real.exp_le_one_iff.mpr hI_nonpos

/-! ### Part 5: Canonical non-Lipschitz monotone coalescence example -/

private lemma continuous_sqrtSource : Continuous sqrtSource := by
  have h1 : Continuous fun y : ℝ => -2 * Real.sqrt y :=
    continuous_const.mul Real.continuous_sqrt
  have h2 : Continuous fun y : ℝ => 2 * Real.sqrt (-y) :=
    continuous_const.mul (Real.continuous_sqrt.comp continuous_neg)
  refine Continuous.if_le h1 h2 continuous_const continuous_id fun y hy => ?_
  have hy0 : y = 0 := hy.symm
  simp [hy0]

private lemma strictAnti_sqrtSource : StrictAnti sqrtSource := by
  intro y₁ y₂ hlt
  unfold sqrtSource
  split_ifs with h2 h1 h1
  · have := Real.sqrt_lt_sqrt h1 hlt
    linarith
  · have hpos1 : 0 < Real.sqrt (-y₁) := Real.sqrt_pos.mpr (by linarith)
    have hnn2 : 0 ≤ Real.sqrt y₂ := Real.sqrt_nonneg y₂
    linarith
  · linarith
  · have := Real.sqrt_lt_sqrt (by linarith : 0 ≤ -y₂) (by linarith : -y₂ < -y₁)
    linarith

private lemma sqrtSource_not_lipschitz :
    ∀ L : ℝ, ∃ y : ℝ, 0 < y ∧ L * |y - 0| < |sqrtSource y - sqrtSource 0| := by
  intro L
  let M : ℝ := max L 0 + 1
  have hM_pos : 0 < M := by positivity
  let y : ℝ := (1 / M) ^ 2
  have hy_pos : 0 < y := sq_pos_of_pos (div_pos one_pos hM_pos)
  refine ⟨y, hy_pos, ?_⟩
  have hsqrt : Real.sqrt y = 1 / M := Real.sqrt_sq (le_of_lt (div_pos one_pos hM_pos))
  have hsrc0 : sqrtSource 0 = 0 := by simp [sqrtSource]
  have hsrcy : sqrtSource y = -2 / M := by
    simp [sqrtSource, le_of_lt hy_pos, hsqrt]
    ring
  rw [hsrc0, hsrcy, sub_zero, sub_zero, abs_of_pos hy_pos, abs_div, abs_neg, abs_of_pos two_pos,
    abs_of_pos hM_pos]
  have hLM : L ≤ M := le_trans (le_max_left L 0) (by linarith)
  have h1 : L * y ≤ M * y := mul_le_mul_of_nonneg_right hLM (le_of_lt hy_pos)
  have hMy : M * y = 1 / M := by
    dsimp [y]
    field_simp
  have hlt : 1 / M < 2 / M := div_lt_div_of_pos_right one_lt_two hM_pos
  linarith

private lemma sqrtFlow_isMonotoneFlow : IsMonotoneFlow (fun _ => sqrtSource) sqrtFlow := by
  refine ⟨fun _ _ => strictAnti_sqrtSource.antitone, fun x => ?_, fun x t _ => ?_⟩
  · unfold sqrtFlow
    split_ifs with hx
    · simp [Real.sq_sqrt hx]
    · push Not at hx
      simp [Real.sq_sqrt (by linarith : 0 ≤ -x)]
  · unfold sqrtFlow
    split_ifs with hx
    · have hlin : HasDerivAt (fun s : ℝ => Real.sqrt x - s) (-1) t :=
        (hasDerivAt_id t).const_sub (Real.sqrt x)
      have hd := hasDerivAt_max_zero_sq hlin
      have hsrc : sqrtSource ((max 0 (Real.sqrt x - t)) ^ 2) = -2 * max 0 (Real.sqrt x - t) := by
        unfold sqrtSource
        rw [if_pos (sq_nonneg _), Real.sqrt_sq (le_max_left _ _)]
      dsimp only
      rw [hsrc, show -2 * max 0 (Real.sqrt x - t) = 2 * max 0 (Real.sqrt x - t) * -1 by ring]
      exact hd
    · have hlin : HasDerivAt (fun s : ℝ => Real.sqrt (-x) - s) (-1) t :=
        (hasDerivAt_id t).const_sub (Real.sqrt (-x))
      have hd := (hasDerivAt_max_zero_sq hlin).fun_neg
      have hsrc : sqrtSource (-((max 0 (Real.sqrt (-x) - t)) ^ 2)) =
          2 * max 0 (Real.sqrt (-x) - t) := by
        unfold sqrtSource
        rcases le_or_gt (Real.sqrt (-x) - t) 0 with hle | hpos
        · simp [max_eq_left hle]
        · have hneg : -((max 0 (Real.sqrt (-x) - t)) ^ 2) < 0 := by
            rw [max_eq_right (le_of_lt hpos)]
            nlinarith
          rw [if_neg (not_le.mpr hneg), neg_neg, Real.sqrt_sq (le_max_left _ _)]
      dsimp only
      rw [hsrc, show 2 * max 0 (Real.sqrt (-x) - t) = -(2 * max 0 (Real.sqrt (-x) - t) * -1) by ring]
      exact hd

private lemma sqrtFlow_space_deriv_outer {t x : ℝ} (ht : 0 < t) (hx : t ^ 2 < |x|) :
    HasDerivAt (sqrtFlow t) (1 - t / Real.sqrt |x|) x ∧
    1 - t / Real.sqrt |x| = sqrtSource (sqrtFlow t x) / sqrtSource x ∧
    1 - t / Real.sqrt |x| = Real.exp (∫ s in (0 : ℝ)..t, -(1 / (Real.sqrt |x| - s))) := by
  have ht_lt_sqrt : t < Real.sqrt |x| := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg t) hx
    rwa [Real.sqrt_sq (le_of_lt ht)] at h
  have hsqrt_pos : 0 < Real.sqrt |x| := lt_trans ht ht_lt_sqrt
  have hderiv : HasDerivAt (sqrtFlow t) (1 - t / Real.sqrt |x|) x := by
    rcases lt_or_gt_of_ne (by
      intro h0
      rw [h0, abs_zero] at hx
      nlinarith : x ≠ 0) with hx_neg | hx_pos
    · have hx_lt : x < -(t ^ 2) := by
        rw [abs_of_neg hx_neg] at hx
        linarith
      have hEq : sqrtFlow t =ᶠ[𝓝 x] fun y => -((Real.sqrt (-y) - t) ^ 2) := by
        filter_upwards [gt_mem_nhds hx_lt] with y hy
        have hy_neg : y < 0 := by nlinarith
        have hsqrt_gt : t < Real.sqrt (-y) := by
          have h := Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith : t ^ 2 < -y)
          rwa [Real.sqrt_sq (le_of_lt ht)] at h
        simp [sqrtFlow, not_le.mpr hy_neg, max_eq_right (by linarith : 0 ≤ Real.sqrt (-y) - t)]
      have h1 : HasDerivAt (fun y : ℝ => Real.sqrt (-y) - t) (-(1 / (2 * Real.sqrt (-x)))) x := by
        have hneg : HasDerivAt (fun y : ℝ => -y) (-1) x := (hasDerivAt_id x).fun_neg
        have hsq := hasDerivAt_comp' hneg (Real.hasDerivAt_sqrt (by linarith : -x ≠ 0))
        simpa using hsq.sub_const t
      have h2 := (hasDerivAt_comp' h1 (hasDerivAt_pow 2 (Real.sqrt (-x) - t))).fun_neg
      have hval : -(2 * (Real.sqrt (-x) - t) ^ 1 * -(1 / (2 * Real.sqrt (-x)))) =
          1 - t / Real.sqrt |x| := by
        rw [abs_of_neg hx_neg, pow_one]
        have hne : Real.sqrt (-x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
        field_simp
      rw [← hval]
      exact h2.congr_of_eventuallyEq hEq
    · have hx_gt : t ^ 2 < x := by rwa [abs_of_pos hx_pos] at hx
      have hEq : sqrtFlow t =ᶠ[𝓝 x] fun y => (Real.sqrt y - t) ^ 2 := by
        filter_upwards [lt_mem_nhds hx_gt] with y hy
        have hy_pos : 0 < y := by nlinarith
        have hsqrt_gt : t < Real.sqrt y := by
          have h := Real.sqrt_lt_sqrt (sq_nonneg t) hy
          rwa [Real.sqrt_sq (le_of_lt ht)] at h
        simp [sqrtFlow, le_of_lt hy_pos, max_eq_right (by linarith : 0 ≤ Real.sqrt y - t)]
      have h1 : HasDerivAt (fun y : ℝ => Real.sqrt y - t) (1 / (2 * Real.sqrt x)) x := by
        simpa using (Real.hasDerivAt_sqrt (ne_of_gt hx_pos)).sub_const t
      have h2 := hasDerivAt_comp' h1 (hasDerivAt_pow 2 (Real.sqrt x - t))
      have hval : 2 * (Real.sqrt x - t) ^ 1 * (1 / (2 * Real.sqrt x)) = 1 - t / Real.sqrt |x| := by
        rw [abs_of_pos hx_pos, pow_one]
        have hne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx_pos)
        field_simp
      rw [← hval]
      exact h2.congr_of_eventuallyEq hEq
  have hratio : 1 - t / Real.sqrt |x| = sqrtSource (sqrtFlow t x) / sqrtSource x := by
    have hfx : sqrtSource x ≠ 0 := by
      have h0 : sqrtSource 0 = 0 := by simp [sqrtSource]
      intro hEq
      have hx0 : x = 0 := strictAnti_sqrtSource.injective (hEq.trans h0.symm)
      rw [hx0, abs_zero] at hx
      nlinarith
    have hauto := autonomous_space_deriv continuous_sqrtSource sqrtFlow_isMonotoneFlow
      (le_of_lt ht) hfx
    exact hderiv.unique hauto
  have hexp : 1 - t / Real.sqrt |x| =
      Real.exp (∫ s in (0 : ℝ)..t, -(1 / (Real.sqrt |x| - s))) := by
    let r : ℝ := Real.sqrt |x|
    have hr_gt : t < r := ht_lt_sqrt
    have hr_pos : 0 < r := hsqrt_pos
    have hftc : ∫ s in (0 : ℝ)..t, -(1 / (r - s)) = Real.log (r - t) - Real.log r := by
      have hsub : Real.log (r - t) - Real.log r = Real.log (r - t) - Real.log (r - 0) := by simp
      rw [hsub]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Real.log (r - s)) ?_ ?_
      · intro s hs
        rw [Set.uIcc_of_le (le_of_lt ht)] at hs
        have hrs : 0 < r - s := by linarith [hs.2]
        have hlin : HasDerivAt (fun u : ℝ => r - u) (-1) s := (hasDerivAt_id s).const_sub r
        have hlog := hasDerivAt_comp' hlin (Real.hasDerivAt_log (ne_of_gt hrs))
        rw [show -(1 / (r - s)) = (r - s)⁻¹ * -1 by ring]
        exact hlog
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt ht)]
        refine ContinuousOn.integrableOn_Icc ?_
        have hne : ∀ s ∈ Set.Icc 0 t, r - s ≠ 0 := fun s hs => by linarith [hs.2]
        exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne).neg
    change 1 - t / r = Real.exp (∫ s in (0 : ℝ)..t, -(1 / (r - s)))
    rw [hftc, ← Real.log_div (by linarith : r - t ≠ 0) (ne_of_gt hr_pos),
      Real.exp_log (div_pos (by linarith) hr_pos)]
    have hne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
  exact ⟨hderiv, hratio, hexp⟩

private lemma sqrtFlow_coalesce {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ t ^ 2) :
    sqrtFlow t x = 0 := by
  have hsqrt : Real.sqrt |x| ≤ t := by
    have h := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq (le_of_lt ht)] at h
  unfold sqrtFlow
  split_ifs with h0
  · rw [abs_of_nonneg h0] at hsqrt
    simp [max_eq_left (by linarith : Real.sqrt x - t ≤ 0)]
  · push Not at h0
    rw [abs_of_neg h0] at hsqrt
    simp [max_eq_left (by linarith : Real.sqrt (-x) - t ≤ 0)]

theorem OMA.solution : type_of% @OMA.S_mo_333683.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1
  · refine ⟨fun f y₁ y₂ hf hy₁ hy₂ => two_sol_properties f y₁ y₂ hf hy₁ hy₂,
      fun f Φ hΦ => ⟨monotoneFlow_order_lip hΦ,
        fun t x d ht hd => monotoneFlow_deriv_bound hΦ ht hd,
        fun μ hμ_cont hμ => monotoneFlow_dissipative hΦ hμ_cont hμ⟩⟩
  -- Part 2
  · intro f Φ hf_cont hΦ
    exact ⟨autonomous_semigroup hΦ,
      fun t x ht hfx => autonomous_space_deriv hf_cont hΦ ht hfx⟩
  -- Part 3
  · intro g h Φ_h hg_cont hg_nonneg hh_cont hΦ_h
    exact separable_flow hg_cont hg_nonneg hh_cont hΦ_h
  -- Part 4
  · intro t w df_y ht hdf_cont hdf_nonpos hw0 hw
    exact variational_exp_formula ht hdf_cont hdf_nonpos hw0 hw
  -- Part 5
  · refine ⟨continuous_sqrtSource, strictAnti_sqrtSource, sqrtSource_not_lipschitz,
      sqrtFlow_isMonotoneFlow, fun t ht => ⟨?_, ?_, ?_⟩⟩
    · intro x hx
      exact sqrtFlow_space_deriv_outer ht hx
    · intro x hx
      exact sqrtFlow_coalesce ht hx
    · intro x hx
      have hEq : sqrtFlow t =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hmem : Set.Ioo (-(t ^ 2)) (t ^ 2) ∈ 𝓝 x := by
          have habs := abs_lt.mp hx
          exact Ioo_mem_nhds habs.1 habs.2
        filter_upwards [hmem] with y hy
        exact sqrtFlow_coalesce ht (le_of_lt (abs_lt.mpr hy))
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq
