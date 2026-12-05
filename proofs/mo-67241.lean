import OMAStatements.S_mo_67241

open MeasureTheory ProbabilityTheory

/-- The cubic with critical points `r ≤ A` does not increase under `v ↦ min A (r + B (v - r))`
when `1 < B`. -/
theorem OMA.cubic67241 (A B r v : ℝ) (hB : 1 < B) (hrA : r ≤ A) :
    (min A (r + B * (v - r))) ^ 3 - 3 * (r + A) / 2 * (min A (r + B * (v - r))) ^ 2
        + 3 * r * A * (min A (r + B * (v - r)))
      ≤ v ^ 3 - 3 * (r + A) / 2 * v ^ 2 + 3 * r * A * v := by
  rcases le_total v r with hv | hv
  · -- the image is below `v`, and the cubic increases up to `r`
    have hs : r + B * (v - r) ≤ v := by nlinarith
    rw [min_eq_right (by linarith)]
    have h : v ^ 3 - 3 * (r + A) / 2 * v ^ 2 + 3 * r * A * v
        - ((r + B * (v - r)) ^ 3 - 3 * (r + A) / 2 * (r + B * (v - r)) ^ 2
          + 3 * r * A * (r + B * (v - r)))
        = (v - (r + B * (v - r))) * ((r - (r + B * (v - r))) ^ 2
          + (r - (r + B * (v - r))) * (r - v) + (r - v) ^ 2
          + 3 / 2 * (A - r) * ((r - (r + B * (v - r))) + (r - v))) := by ring
    have h2 : 0 ≤ (v - (r + B * (v - r))) * ((r - (r + B * (v - r))) ^ 2
          + (r - (r + B * (v - r))) * (r - v) + (r - v) ^ 2
          + 3 / 2 * (A - r) * ((r - (r + B * (v - r))) + (r - v))) := by
      have h3 : 0 ≤ r - (r + B * (v - r)) := by linarith
      have h4 : 0 ≤ r - v := by linarith
      have h5 : 0 ≤ A - r := by linarith
      have h6 : 0 ≤ v - (r + B * (v - r)) := by linarith
      positivity
    linarith
  · rcases le_total v A with hvA | hvA
    · -- the image is between `v` and `A`, and the cubic decreases on `[r, A]`
      have hs : v ≤ r + B * (v - r) := by nlinarith
      have h1 : v ≤ min A (r + B * (v - r)) := le_min hvA hs
      have h2 : min A (r + B * (v - r)) ≤ A := min_le_left _ _
      generalize min A (r + B * (v - r)) = s at h1 h2 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hv),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hv)) (sub_nonneg.2 h2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) (sub_nonneg.2 h2),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) (sub_nonneg.2 hv),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]
    · -- the image is `A`, and the cubic increases from `A` on
      have hs : A ≤ r + B * (v - r) := by nlinarith
      rw [min_eq_left hs]
      have h : v ^ 3 - 3 * (r + A) / 2 * v ^ 2 + 3 * r * A * v
          - (A ^ 3 - 3 * (r + A) / 2 * A ^ 2 + 3 * r * A * A)
          = (v - A) ^ 2 * ((v - A) + 3 / 2 * (A - r)) := by ring
      have h2 : 0 ≤ (v - A) ^ 2 * ((v - A) + 3 / 2 * (A - r)) := by
        have h3 : 0 ≤ v - A := by linarith
        have h4 : 0 ≤ A - r := by linarith
        positivity
      linarith

/-- The standardisation of a random variable with a finite third absolute moment and positive
variance: its first three powers are integrable, its mean is `0` and its second moment is `1`. -/
theorem OMA.std67241 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hXm : Measurable X) (hXL : MemLp X 3 P) (hv : 0 < variance X P) :
    Integrable (fun ω => (X ω - ∫ ω', X ω' ∂P) / Real.sqrt (variance X P)) P ∧
    Integrable (fun ω => ((X ω - ∫ ω', X ω' ∂P) / Real.sqrt (variance X P)) ^ 2) P ∧
    Integrable (fun ω => ((X ω - ∫ ω', X ω' ∂P) / Real.sqrt (variance X P)) ^ 3) P ∧
    ∫ ω, (X ω - ∫ ω', X ω' ∂P) / Real.sqrt (variance X P) ∂P = 0 ∧
    ∫ ω, ((X ω - ∫ ω', X ω' ∂P) / Real.sqrt (variance X P)) ^ 2 ∂P = 1 := by
  have hvar := variance_eq_integral (μ := P) hXm.aemeasurable
  generalize hm : (∫ ω', X ω' ∂P) = m at hvar ⊢
  have hs : 0 < Real.sqrt (variance X P) := Real.sqrt_pos.mpr hv
  have hs2 : Real.sqrt (variance X P) ^ 2 = variance X P := Real.sq_sqrt hv.le
  generalize Real.sqrt (variance X P) = s at hs hs2 ⊢
  have hX1 : Integrable X P := hXL.integrable (by norm_num)
  have hUL : MemLp (fun ω => (X ω - m) / s) ((3 : ℕ) : ENNReal) P := by
    have h := (hXL.sub (memLp_const m)).const_mul s⁻¹
    refine (memLp_congr_ae (ae_of_all _ fun ω => ?_)).mp (by exact_mod_cast h)
    simp [div_eq_inv_mul]
  have hU1 : Integrable (fun ω => (X ω - m) / s) P := hUL.integrable (by norm_num)
  have hU2 : Integrable (fun ω => ((X ω - m) / s) ^ 2) P :=
    (hUL.mono_exponent (by norm_num)).integrable_sq
  have hU3 : Integrable (fun ω => ((X ω - m) / s) ^ 3) P :=
    Integrable.mono' (hUL.integrable_norm_pow (by norm_num))
      (hUL.aestronglyMeasurable.aemeasurable.pow_const 3).aestronglyMeasurable
      (ae_of_all _ fun ω => by simp [norm_pow])
  refine ⟨hU1, hU2, hU3, ?_, ?_⟩
  · rw [integral_div, integral_sub hX1 (integrable_const m)]
    simp [hm]
  · have h : ∫ ω, ((X ω - m) / s) ^ 2 ∂P = (∫ ω, (X ω - m) ^ 2 ∂P) / s ^ 2 := by
      rw [← integral_div]
      congr 1
      ext ω
      rw [div_pow]
    rw [h, ← hvar, hs2, div_self hv.ne']

/-- The comparison of third moments: `U` and `V` have mean `0` and second moment `1`, and
`U = min A (B V + C)` with `0 < B`, `0 ≤ A` and `0 ≤ C`. -/
theorem OMA.core67241 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Ω → ℝ) (A B C : ℝ) (hB : 0 < B) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hUV : ∀ ω, U ω = min A (B * V ω + C))
    (hU1 : Integrable U P) (hU2 : Integrable (fun ω => U ω ^ 2) P)
    (hU3 : Integrable (fun ω => U ω ^ 3) P)
    (hV1 : Integrable V P) (hV2 : Integrable (fun ω => V ω ^ 2) P)
    (hV3 : Integrable (fun ω => V ω ^ 3) P)
    (iU1 : ∫ ω, U ω ∂P = 0) (iU2 : ∫ ω, U ω ^ 2 ∂P = 1)
    (iV1 : ∫ ω, V ω ∂P = 0) (iV2 : ∫ ω, V ω ^ 2 ∂P = 1) :
    ∫ ω, U ω ^ 3 ∂P ≤ ∫ ω, V ω ^ 3 ∂P := by
  by_cases hB1 : 1 < B
  · -- compare a cubic with critical points `r` and `A`
    have hB0 : B - 1 ≠ 0 := by linarith
    have hr0 : -C / (B - 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hrC : ∀ v : ℝ, B * v + C = -C / (B - 1) + B * (v - -C / (B - 1)) := by
      intro v
      field_simp
      ring
    generalize -C / (B - 1) = r at hr0 hrC
    have hpt : ∀ ω, U ω ^ 3 - 3 * (r + A) / 2 * U ω ^ 2 + 3 * r * A * U ω
        ≤ V ω ^ 3 - 3 * (r + A) / 2 * V ω ^ 2 + 3 * r * A * V ω := by
      intro ω
      rw [hUV ω, hrC (V ω)]
      exact OMA.cubic67241 A B r (V ω) hB1 (by linarith)
    have hint := integral_mono
      ((hU3.sub (hU2.const_mul (3 * (r + A) / 2))).add (hU1.const_mul (3 * r * A)))
      ((hV3.sub (hV2.const_mul (3 * (r + A) / 2))).add (hV1.const_mul (3 * r * A))) hpt
    rw [integral_add' (hU3.sub (hU2.const_mul (3 * (r + A) / 2))) (hU1.const_mul (3 * r * A)),
      integral_sub' hU3 (hU2.const_mul (3 * (r + A) / 2)),
      integral_add' (hV3.sub (hV2.const_mul (3 * (r + A) / 2))) (hV1.const_mul (3 * r * A)),
      integral_sub' hV3 (hV2.const_mul (3 * (r + A) / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      iU1, iU2, iV1, iV2] at hint
    linarith
  · -- here `U = V` almost surely
    have hB1' : B ≤ 1 := not_lt.mp hB1
    have hd0 : 0 ≤ min A C := le_min hA hC
    have hpt : ∀ ω, (U ω - min A C) ^ 2 ≤ V ω ^ 2 := by
      intro ω
      rw [sq_le_sq, hUV ω]
      have h1 := abs_min_sub_min_le_max A (B * V ω + C) A C
      have h2 : |B * V ω + C - C| ≤ |V ω| := by
        rw [add_sub_cancel_right, abs_mul, abs_of_pos hB]
        exact mul_le_of_le_one_left (abs_nonneg _) hB1'
      rw [sub_self, abs_zero] at h1
      exact h1.trans (max_le (abs_nonneg _) h2)
    have hpt' : ∀ ω, U ω ^ 2 - 2 * min A C * U ω + min A C ^ 2 ≤ V ω ^ 2 := by
      intro ω
      have := hpt ω
      nlinarith
    have hint := integral_mono
      ((hU2.sub (hU1.const_mul (2 * min A C))).add (integrable_const (min A C ^ 2))) hV2 hpt'
    rw [integral_add' (hU2.sub (hU1.const_mul (2 * min A C))) (integrable_const (min A C ^ 2)),
      integral_sub' hU2 (hU1.const_mul (2 * min A C)), integral_const_mul, iU1, iU2, iV2,
      integral_const] at hint
    simp only [probReal_univ, one_smul, mul_zero, sub_zero] at hint
    have hd : min A C = 0 := by nlinarith
    rw [hd] at hpt
    have hnn : (0 : Ω → ℝ) ≤ fun ω => V ω ^ 2 - U ω ^ 2 := by
      intro ω
      have := hpt ω
      simp only [Pi.zero_apply]
      nlinarith
    have hz : ∫ ω, (V ω ^ 2 - U ω ^ 2) ∂P = 0 := by
      rw [integral_sub hV2 hU2, iU2, iV2, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hV2.sub hU2)).mp hz
    have hUVae : ∀ᵐ ω ∂P, U ω ^ 3 = V ω ^ 3 := by
      filter_upwards [hae] with ω hω
      simp only [Pi.zero_apply] at hω
      have hprod : (U ω - V ω) * (U ω + V ω) = 0 := by nlinarith
      have hUeq : U ω = V ω := by
        rcases le_total 0 (V ω) with hV | hV
        · have hU : 0 ≤ U ω := by
            rw [hUV ω, ← hd]
            exact min_le_min le_rfl (by nlinarith)
          rcases mul_eq_zero.mp hprod with h | h
          · linarith
          · linarith
        · have hU : U ω ≤ 0 := by
            rw [hUV ω, ← hd]
            exact min_le_min le_rfl (by nlinarith)
          rcases mul_eq_zero.mp hprod with h | h
          · linarith
          · linarith
      rw [hUeq]
    exact (integral_congr_ae hUVae).le

theorem OMA.solution : type_of% @OMA.S_mo_67241.main := by
  intro Ω _ P _ Y hY a ha b hb hab
  obtain ⟨haL, hav⟩ := ha
  obtain ⟨hbL, hbv⟩ := hb
  have hWm : Measurable (fun ω => min a (Y ω)) := measurable_const.min hY
  have hZm : Measurable (fun ω => min b (Y ω)) := measurable_const.min hY
  obtain ⟨hU1, hU2, hU3, iU1, iU2⟩ := OMA.std67241 P _ hWm haL hav
  obtain ⟨hV1, hV2, hV3, iV1, iV2⟩ := OMA.std67241 P _ hZm hbL hbv
  have hsW : 0 < Real.sqrt (variance (fun ω => min a (Y ω)) P) := Real.sqrt_pos.mpr hav
  have hsZ : 0 < Real.sqrt (variance (fun ω => min b (Y ω)) P) := Real.sqrt_pos.mpr hbv
  have hW1 : Integrable (fun ω => min a (Y ω)) P := haL.integrable (by norm_num)
  have hZ1 : Integrable (fun ω => min b (Y ω)) P := hbL.integrable (by norm_num)
  have hmWa : ∫ ω, min a (Y ω) ∂P ≤ a := by
    have h := integral_mono hW1 (integrable_const a) (fun ω => min_le_left a (Y ω))
    simpa using h
  have hmWZ : ∫ ω, min a (Y ω) ∂P ≤ ∫ ω, min b (Y ω) ∂P :=
    integral_mono hW1 hZ1 (fun ω => min_le_min hab le_rfl)
  show OMA.S_mo_67241.skewness P (fun ω => min a (Y ω))
    ≤ OMA.S_mo_67241.skewness P (fun ω => min b (Y ω))
  unfold OMA.S_mo_67241.skewness
  generalize (∫ ω, min a (Y ω) ∂P) = mW at *
  generalize (∫ ω, min b (Y ω) ∂P) = mZ at *
  generalize Real.sqrt (variance (fun ω => min a (Y ω)) P) = sW at *
  generalize Real.sqrt (variance (fun ω => min b (Y ω)) P) = sZ at *
  refine OMA.core67241 P (fun ω => (min a (Y ω) - mW) / sW) (fun ω => (min b (Y ω) - mZ) / sZ)
    ((a - mW) / sW) (sZ / sW) ((mZ - mW) / sW) (div_pos hsZ hsW)
    (div_nonneg (sub_nonneg.mpr hmWa) hsW.le) (div_nonneg (sub_nonneg.mpr hmWZ) hsW.le)
    ?_ hU1 hU2 hU3 hV1 hV2 hV3 iU1 iU2 iV1 iV2
  intro ω
  have h1 : sZ / sW * ((min b (Y ω) - mZ) / sZ) + (mZ - mW) / sW = (min b (Y ω) - mW) / sW := by
    field_simp
    ring
  have h2 : min a (Y ω) = min a (min b (Y ω)) := by
    rw [← min_assoc, min_eq_left hab]
  show (min a (Y ω) - mW) / sW
    = min ((a - mW) / sW) (sZ / sW * ((min b (Y ω) - mZ) / sZ) + (mZ - mW) / sW)
  rw [h1, min_div_div_right hsW.le, min_sub_sub_right, ← h2]
