import OMAStatements.S_mo_382002

open MeasureTheory Filter Topology OMA.S_mo_382002

theorem sq_le382002 (a b c : ℝ) : (a - b) ^ 2 ≤ 2 * (c - a) ^ 2 + 2 * (c - b) ^ 2 := by
  nlinarith [sq_nonneg (2 * c - a - b)]

theorem modification382002 : ModificationClaim := by
  intro Ω _ P _ X Y X' Y' hX hY hX' hY' hXY hDX hDY t
  -- the mean square distance between `X' t` and `Y' t`
  let L := ∫⁻ ω, ENNReal.ofReal ((X' t ω - Y' t ω) ^ 2) ∂P
  have hbound : ∀ h : ℝ, L ≤
      2 * ∫⁻ ω, ENNReal.ofReal (((X (t + h) ω - X t ω) / h - X' t ω) ^ 2) ∂P +
      2 * ∫⁻ ω, ENNReal.ofReal (((Y (t + h) ω - Y t ω) / h - Y' t ω) ^ 2) ∂P := by
    intro h
    have hmA : Measurable fun ω =>
        ENNReal.ofReal (((X (t + h) ω - X t ω) / h - X' t ω) ^ 2) := by
      have := hX (t + h); have := hX t; have := hX' t
      fun_prop
    rw [← lintegral_const_mul 2 hmA, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left (hmA.const_mul 2)]
    apply lintegral_mono_ae
    filter_upwards [hXY t, hXY (t + h)] with ω h0 h1
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [h0, h1]
    have := sq_le382002 (X' t ω) (Y' t ω) ((Y (t + h) ω - Y t ω) / h)
    nlinarith [sq_nonneg ((Y (t + h) ω - Y t ω) / h - X' t ω),
      sq_nonneg (X' t ω - (Y (t + h) ω - Y t ω) / h)]
  have hlim : Tendsto (fun h : ℝ =>
      2 * ∫⁻ ω, ENNReal.ofReal (((X (t + h) ω - X t ω) / h - X' t ω) ^ 2) ∂P +
      2 * ∫⁻ ω, ENNReal.ofReal (((Y (t + h) ω - Y t ω) / h - Y' t ω) ^ 2) ∂P)
      (𝓝[≠] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (hDX t) (Or.inr ENNReal.ofNat_ne_top : (0 : ENNReal) ≠ 0 ∨ (2 : ENNReal) ≠ ⊤)
    have h2 := ENNReal.Tendsto.const_mul (hDY t) (Or.inr ENNReal.ofNat_ne_top : (0 : ENNReal) ≠ 0 ∨ (2 : ENNReal) ≠ ⊤)
    simpa using h1.add h2
  have hL : L = 0 := le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  have hm : Measurable fun ω => ENNReal.ofReal ((X' t ω - Y' t ω) ^ 2) := by
    have := hX' t; have := hY' t
    fun_prop
  have hae := (lintegral_eq_zero_iff hm).1 hL
  filter_upwards [hae] with ω hω
  have h0 : (X' t ω - Y' t ω) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hω
  have : X' t ω - Y' t ω = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h0 (sq_nonneg _))
  linarith

theorem not_indist382002 : ¬ IndistinguishableClaim := by
  intro h
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hsing : ∀ t : ℝ, ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ω ≠ t := by
    intro t
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.setOf_eq_eq_singleton]
    exact measure_singleton t
  have := h ℝ (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 0) (fun t ω => if ω = t then 1 else 0)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => measurable_const)
    (fun t => Measurable.ite (measurableSet_singleton t) measurable_const measurable_const)
    (fun _ => Filter.EventuallyEq.rfl)
    (fun t => by simp)
    (fun t => by
      have h0 : ∫⁻ ω, ENNReal.ofReal (((0 - 0 : ℝ) / (0 : ℝ) - (if ω = t then (1 : ℝ) else 0)) ^ 2)
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
        rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
        filter_upwards [hsing t] with ω hω
        simp [hω]
      simp only [sub_self, zero_div] at h0 ⊢
      rw [show (fun _ : ℝ => ∫⁻ ω, ENNReal.ofReal ((0 - if ω = t then (1 : ℝ) else 0) ^ 2)
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = fun _ => 0 from funext fun _ => by
        simpa using h0]
      exact tendsto_const_nhds)
  obtain ⟨ω, hω⟩ := this.exists
  have := hω ω
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_382002.main :=
  ⟨modification382002, not_indist382002⟩
