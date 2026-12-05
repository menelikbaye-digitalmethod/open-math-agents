import OMAStatements.S_mo_430519

/-!
Proof. Take n = 2, m = 1 and f(x, y) = x^4 / (x^4 + y^2) for (x, y) ≠ 0, f(0) = 0.

Away from the origin f is differentiable in the usual sense, so for small r the exceptional set of
the Fréchet condition is empty (`frechet_away`).

At the origin take L = 0. If a point (x, y) of the ball of radius r has f(x, y) > ε |(x, y)|, then
ε |x| y^2 ≤ ε |(x, y)| (x^4 + y^2) < x^4, so ε y^2 < |x|^3 < r^3. So the exceptional set lies in
the rectangle |x| < r, |y| < r sqrt(r / ε), of area 4 r^2 sqrt(r / ε), while the ball has area
c r^2. The ratio is at most 4 sqrt(r / ε) / c, which tends to 0 (`frechet_zero`). So f is
approximately Fréchet differentiable at every point.

In the direction u = (1, 0) at the origin, f(tu) = 1 for every t ≠ 0, so the difference quotient
is 1 / t. For any candidate v, if r < 1 / (|v| + 1) then |1 / t - v| > 1 for all 0 < |t| < r. The
exceptional set for ε = 1 is the whole punctured interval and the ratio is 1, so it does not tend
to 0 (`not_gateaux_zero`). So f is not approximately Gateaux differentiable at the origin.
-/

open Filter MeasureTheory
open scoped Topology

/-- The scalar function `x₀⁴ / (x₀⁴ + x₁²)` on the plane (it is `0` at the origin). -/
noncomputable def gg (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 4 / (x 0 ^ 4 + x 1 ^ 2)

/-- A unit vector of the line. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The counterexample `x ↦ (x₀⁴ / (x₀⁴ + x₁²))`, as a map into the line. -/
noncomputable def ff (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) := gg x • e1

theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

theorem gg_eq : gg = fun x => EuclideanSpace.proj (0 : Fin 2) x ^ 4 /
    (EuclideanSpace.proj (0 : Fin 2) x ^ 4 + EuclideanSpace.proj (1 : Fin 2) x ^ 2) := rfl

theorem gg_zero : gg 0 = 0 := by simp [gg]

theorem gg_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ gg x := by
  unfold gg
  positivity

theorem ff_measurable : Measurable ff := by
  unfold ff
  rw [gg_eq]
  fun_prop

theorem den_pos {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) : 0 < p 0 ^ 4 + p 1 ^ 2 := by
  have h0 : 0 ≤ p 0 ^ 4 := by positivity
  have h1 : 0 ≤ p 1 ^ 2 := by positivity
  rcases (add_nonneg h0 h1).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hp
    have e0 : p 0 = 0 := by
      have : p 0 ^ 4 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    have e1 : p 1 = 0 := by
      have : p 1 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    ext i
    fin_cases i
    · simpa using e0
    · simpa using e1

theorem gg_differentiableAt {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    DifferentiableAt ℝ gg p := by
  rw [gg_eq]
  fun_prop (disch := exact (den_pos hp).ne')

/-- Away from the origin `ff` is differentiable, so the exceptional set is empty for small `r`. -/
theorem frechet_away {p : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ 0) :
    OMA.S_mo_430519.approxFrechetAt ff p := by
  obtain ⟨g', hg'⟩ : ∃ g', HasFDerivAt gg g' p := ⟨_, (gg_differentiableAt hp).hasFDerivAt⟩
  refine ⟨(g'.smulRight e1).toLinearMap, fun ε hε => ?_⟩
  have hlo := hg'.isLittleO.def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlo
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  have hempty : {x ∈ Metric.ball p r | ε < ‖ff x - ff p - (g'.smulRight e1).toLinearMap (x - p)‖ /
      ‖x - p‖} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hx
    have hx' := hball x (Metric.ball_subset_ball hr.2.le hx)
    have e : ff x - ff p - (g'.smulRight e1).toLinearMap (x - p) = (gg x - gg p - g' (x - p)) • e1 := by
      simp [ff, sub_smul]
    rw [e, norm_smul, norm_e1, mul_one]
    rcases eq_or_lt_of_le (norm_nonneg (x - p)) with h0 | h0
    · rw [← h0, div_zero]; exact hε.le
    · rw [div_le_iff₀ h0]; exact hx'
  rw [hempty]
  simp

theorem coord_le (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

/-- At the origin, the exceptional set for the zero linear map lies in a thin rectangle. -/
theorem bad_mem {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin 2)}
    (hxr : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    (hbad : ε < ‖ff x - ff 0 -
      (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (x - 0)‖ / ‖x - 0‖) :
    x ∈ (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      (Set.pi Set.univ fun i => Set.Ioo (-(![r, r * Real.sqrt (r / ε)] i))
        (![r, r * Real.sqrt (r / ε)] i)) := by
  rw [Metric.mem_ball, dist_zero_right] at hxr
  have e : ff x - ff 0 - (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (x - 0) =
      gg x • e1 := by simp [ff, gg_zero]
  rw [e, norm_smul, norm_e1, mul_one, sub_zero, Real.norm_eq_abs, abs_of_nonneg (gg_nonneg x)]
    at hbad
  have hx0 : |x 0| < r := (coord_le x 0).trans_lt hxr
  have hnx : 0 < ‖x‖ := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hbad
      exact absurd hbad (not_lt.mpr hε.le)
  have hg : ε * ‖x‖ < gg x := (lt_div_iff₀ hnx).mp hbad
  have hD := den_pos (norm_pos_iff.mp hnx)
  have hnum : ε * ‖x‖ * (x 0 ^ 4 + x 1 ^ 2) < |x 0| ^ 4 := by
    unfold gg at hg
    rw [lt_div_iff₀ hD] at hg
    rwa [Even.pow_abs ⟨2, rfl⟩]
  have h1 : ε * |x 0| * x 1 ^ 2 ≤ ε * ‖x‖ * (x 0 ^ 4 + x 1 ^ 2) := by
    have ha : ε * |x 0| ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left (coord_le x 0) hε.le
    have hb : x 1 ^ 2 ≤ x 0 ^ 4 + x 1 ^ 2 := by
      have : 0 ≤ x 0 ^ 4 := by positivity
      linarith
    exact mul_le_mul ha hb (by positivity) (by positivity)
  have hapos : 0 < |x 0| := by
    rcases (abs_nonneg (x 0)).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hnum
      have : 0 < ε * ‖x‖ * (x 0 ^ 4 + x 1 ^ 2) := by positivity
      norm_num at hnum
      linarith
  have h2 : ε * x 1 ^ 2 < |x 0| ^ 3 := by
    have h3 : ε * x 1 ^ 2 * |x 0| < |x 0| ^ 3 * |x 0| := by
      calc ε * x 1 ^ 2 * |x 0| = ε * |x 0| * x 1 ^ 2 := by ring
        _ ≤ _ := h1
        _ < |x 0| ^ 4 := hnum
        _ = |x 0| ^ 3 * |x 0| := by ring
    exact lt_of_mul_lt_mul_right h3 hapos.le
  have h4 : |x 0| ^ 3 < r ^ 3 := pow_lt_pow_left₀ hx0 (abs_nonneg _) (by norm_num)
  have h5 : x 1 ^ 2 < (r * Real.sqrt (r / ε)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hr.le hε.le)]
    have : x 1 ^ 2 < r ^ 3 / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    calc x 1 ^ 2 < r ^ 3 / ε := this
      _ = r ^ 2 * (r / ε) := by ring
  have hx1 : |x 1| < r * Real.sqrt (r / ε) := abs_lt_of_sq_lt_sq h5 (by positivity)
  rw [Set.mem_preimage, Set.mem_pi]
  intro i _
  fin_cases i
  · exact abs_lt.mp hx0
  · exact abs_lt.mp hx1

theorem rect_volume (a : Fin 2 → ℝ) :
    volume ((WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      (Set.pi Set.univ fun i => Set.Ioo (-(a i)) (a i))) =
      ∏ i, ENNReal.ofReal (a i - -(a i)) := by
  rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ioo).nullMeasurableSet]
  exact Real.volume_pi_Ioo

theorem ball_vol : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r →
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal = r ^ 2 * c := by
  have hC : 0 < √Real.pi ^ Fintype.card (Fin 2) /
      Real.Gamma ((Fintype.card (Fin 2) : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
  refine ⟨_, hC, fun r hr => ?_⟩
  rw [EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hC.le, Fintype.card_fin]

theorem frechet_zero : OMA.S_mo_430519.approxFrechetAt ff 0 := by
  refine ⟨0, fun ε hε => ?_⟩
  obtain ⟨c, hc, hball⟩ := ball_vol
  have hlim : Tendsto (fun r : ℝ => 4 * Real.sqrt (r / ε) / c) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun r : ℝ => 4 * Real.sqrt (r / ε) / c := by fun_prop
    exact (hcont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun r =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have h1 := measure_mono (μ := volume) (fun x hx => bad_mem hε hr hx.1 hx.2 :
    {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r | ε < ‖ff x - ff 0 -
      (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) (x - 0)‖ / ‖x - 0‖} ⊆ _)
  rw [rect_volume, Fin.prod_univ_two] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1
  have hs : 0 ≤ Real.sqrt (r / ε) := Real.sqrt_nonneg _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by nlinarith)] at h2
  rw [hball r hr]
  calc _ ≤ (r - -r) * (r * Real.sqrt (r / ε) - -(r * Real.sqrt (r / ε))) / (r ^ 2 * c) :=
        div_le_div_of_nonneg_right h2 (by positivity)
    _ = 4 * Real.sqrt (r / ε) / c := by field_simp; ring

/-- The exceptional set of the directional condition at the origin, for the threshold `1`. -/
noncomputable def badG (v : EuclideanSpace ℝ (Fin 1)) (r : ℝ) : Set ℝ :=
  {t ∈ Set.Ioo (-r) r |
    1 < ‖t⁻¹ • (ff (0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - ff 0) - v‖}

theorem not_gateaux_zero : ¬ OMA.S_mo_430519.approxGateauxAt ff 0 := by
  intro h
  obtain ⟨v, hv⟩ := h (EuclideanSpace.single 0 1) (by simp)
  have hlim : Tendsto (fun r : ℝ => (volume (badG v r)).toReal / (2 * r))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := hv 1 one_pos
  have hvpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hpos : (0 : ℝ) < 1 / (‖v‖ + 1) := by positivity
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ (volume (badG v r)).toReal / (2 * r) := by
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    have hr0 : 0 < r := hr.1
    have hsub : Set.Ioo (-r) r \ {0} ⊆ badG v r := by
      rintro t ⟨ht, ht0⟩
      have ht0 : t ≠ 0 := ht0
      refine ⟨ht, ?_⟩
      have hg : gg (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by
        simp [gg, ht0]
      have e : ff (0 + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - ff 0 = e1 := by
        rw [zero_add]
        simp [ff, hg, gg_zero]
      rw [e]
      have habs : |t| < 1 / (‖v‖ + 1) := (abs_lt.mpr ht).trans hr.2
      have hinv : ‖v‖ + 1 < |t|⁻¹ := by
        rw [lt_inv_comm₀ hvpos (abs_pos.mpr ht0), ← one_div]
        exact habs
      have hn : ‖t⁻¹ • e1‖ = |t|⁻¹ := by
        rw [norm_smul, norm_e1, mul_one, Real.norm_eq_abs, abs_inv]
      have := norm_sub_norm_le (t⁻¹ • e1) v
      linarith
    have hvol : ENNReal.ofReal (2 * r) ≤ volume (badG v r) := by
      calc ENNReal.ofReal (2 * r) = volume (Set.Ioo (-r) r) := by
            rw [Real.volume_Ioo]; congr 1; ring
        _ = volume (Set.Ioo (-r) r \ {0}) := (measure_sdiff_null (measure_singleton 0)).symm
        _ ≤ _ := measure_mono hsub
    have hfin : volume (badG v r) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_Ioo_lt_top.ne (measure_mono fun t ht => ht.1)
    have h3 := ENNReal.toReal_mono hfin hvol
    rw [ENNReal.toReal_ofReal (by positivity)] at h3
    rw [le_div_iff₀ (by positivity)]
    linarith
  have := ge_of_tendsto hlim hev
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_430519.main := by
  intro H
  refine not_gateaux_zero (H 2 1 ff ff_measurable (fun p => ?_) 0)
  by_cases hp : p = 0
  · rw [hp]; exact frechet_zero
  · exact frechet_away hp
