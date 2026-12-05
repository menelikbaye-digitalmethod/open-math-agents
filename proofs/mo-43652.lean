import OMAStatements.S_mo_43652

open MeasureTheory ProbabilityTheory

open OMA.S_mo_43652 in
theorem OMA.solution : type_of% @OMA.S_mo_43652.main := by
  intro n k hn hk
  -- the volume of the unit ball is positive and finite
  have hω : 0 < unitBallVol n := by
    unfold unitBallVol
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
      measure_ball_lt_top.ne
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  -- the maximum likelihood computation
  have mle : ∀ t : ℝ, 0 < t → ∀ lam : ℝ, 0 < lam → lam ≠ k / t →
      lam ^ k * Real.exp (-(lam * t)) < (k / t) ^ k * Real.exp (-((k / t) * t)) := by
    intro t ht lam hlam hne
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    set x := lam * t / k with hx
    have hxpos : 0 < x := by positivity
    have hx1 : x ≠ 1 := by
      intro h
      apply hne
      rw [hx, div_eq_one_iff_eq hkpos.ne'] at h
      field_simp
      linarith
    have hlamx : lam = (k / t) * x := by rw [hx]; field_simp
    have key : x * Real.exp (-x) < Real.exp (-1) := by
      have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hx1)
      have h4 : 0 < Real.exp (-x) := Real.exp_pos _
      calc x * Real.exp (-x) < Real.exp (x - 1) * Real.exp (-x) :=
            mul_lt_mul_of_pos_right (by linarith) h4
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    have hL : lam ^ k * Real.exp (-(lam * t)) = (k / t) ^ k * (x * Real.exp (-x)) ^ k := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have e1 : -(lam * t) = (k : ℝ) * -x := by rw [hx]; field_simp
      rw [e1, hlamx, mul_pow]
      ring
    have hR : (k / t) ^ k * Real.exp (-((k / t) * t)) = (k / t) ^ k * Real.exp (-1) ^ k := by
      rw [← Real.exp_nat_mul]
      congr 2
      field_simp
    rw [hL, hR]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ key (by positivity) (by omega))
      (by positivity)
  refine ⟨?_, fun d hd lam hlam hne => mle _ (by unfold ballVol; positivity) lam hlam hne⟩
  -- Fubini for products of one-variable functions
  have fub : ∀ (m : ℕ) (g : Fin m → ℝ → ENNReal), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin m → ℝ, ∏ i, g i (x i) = ∏ i, ∫⁻ t, g i t := by
    intro m
    induction m with
    | zero => intro g _; simp [volume_pi]
    | succ m ih =>
      intro g hg
      have hmp := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
        (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i))
      rw [volume_pi, ← h1]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
        Fin.zero_succAbove, cast_eq, Fin.cons_zero]
      have hgs : Measurable (fun y : Fin m → ℝ => ∏ i : Fin m, g i.succ (y i)) :=
        Finset.measurable_prod _ fun (i : Fin m) _ => (hg i.succ).comp (measurable_pi_apply i)
      refine (lintegral_prod_mul (μ := (volume : Measure ℝ))
        (ν := Measure.pi fun _ : Fin m => (volume : Measure ℝ)) (f := g 0)
        (g := fun y : Fin m → ℝ => ∏ i : Fin m, g i.succ (y i))
        (hg 0).aemeasurable hgs.aemeasurable).trans ?_
      congr 1
      exact ih (fun i => g i.succ) (fun i => hg i.succ)
  have hpdf_meas : ∀ lam : ℝ, Measurable (exponentialPDF lam) := fun lam =>
    (measurable_exponentialPDFReal lam).ennreal_ofReal
  -- independent exponential gaps have the product density
  have hpi : ∀ lam : ℝ, 0 < lam → Measure.pi (fun _ : Fin k => expMeasure lam) =
      (volume : Measure (Fin k → ℝ)).withDensity (fun x => ∏ i, exponentialPDF lam (x i)) := by
    intro lam hlam
    have := isProbabilityMeasure_expMeasure hlam
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind : (Set.univ.pi s).indicator (fun x : Fin k → ℝ => ∏ i, exponentialPDF lam (x i)) =
        fun x => ∏ i, (s i).indicator (exponentialPDF lam) (x i) := by
      funext x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        exact Finset.prod_congr rfl fun i _ =>
          (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
    rw [hind, fub k _ fun i => (hpdf_meas lam).indicator (hs i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), expMeasure, gammaMeasure, withDensity_apply _ (hs i)]
    rfl
  -- the partial-sum map is linear with determinant one
  classical
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if j ≤ i then 1 else 0
  have hA : ∀ e : Fin k → ℝ, Matrix.toLin' A e = partialSums e := by
    intro e
    funext i
    rw [Matrix.toLin'_apply]
    show ∑ j, A i j * e j = ∑ j ∈ Finset.Iic i, e j
    simp only [A, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  have hdet : A.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular A]
    · simp [A, Matrix.of_apply]
    · intro i j hij
      have hij2 : i < j := hij
      simp [A, Matrix.of_apply, not_le.mpr hij2]
  have hdetL : LinearMap.det (Matrix.toLin' A) ≠ 0 := by
    rw [LinearMap.det_toLin', hdet]
    norm_num
  let E : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    ((Matrix.toLin' A).equivOfDetNeZero hdetL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hE : ⇑E = partialSums := funext hA
  have hvol : (volume : Measure (Fin k → ℝ)).map E = volume := by
    have h2 : (⇑E : (Fin k → ℝ) → (Fin k → ℝ)) = ⇑(Matrix.toLin' A) := rfl
    rw [h2, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetL, LinearMap.det_toLin', hdet]
    simp
  have hmapE : ∀ (f : (Fin k → ℝ) → ENNReal), Measurable f →
      ((volume : Measure (Fin k → ℝ)).withDensity f).map E =
        (volume : Measure (Fin k → ℝ)).withDensity (f ∘ E.symm) := by
    intro f hf
    ext s hs
    rw [Measure.map_apply E.measurable hs, withDensity_apply _ (E.measurable hs),
      withDensity_apply _ hs]
    calc ∫⁻ x in E ⁻¹' s, f x = ∫⁻ x in E ⁻¹' s, (f ∘ E.symm) (E x) := by simp
      _ = ∫⁻ y in s, (f ∘ E.symm) y ∂((volume : Measure (Fin k → ℝ)).map E) :=
          (setLIntegral_map hs (hf.comp E.symm.measurable) E.measurable).symm
      _ = _ := by rw [hvol]
  have hmapΦ : ∀ (Φ : (Fin k → ℝ) → (Fin k → ℝ)), Measurable Φ →
      ∀ (ρ : Measure (Fin k → ℝ)) (D : (Fin k → ℝ) → ENNReal), Measurable D →
      (ρ.withDensity (D ∘ Φ)).map Φ = (ρ.map Φ).withDensity D := by
    intro Φ hΦ ρ D hD
    ext s hs
    rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
      setLIntegral_map hs hD hΦ]
    rfl
  -- volumes to radii
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) := fun v i => radiusOfVolume n (v i)
  have hΦ : Measurable Φ := by
    refine measurable_pi_lambda _ fun i => ?_
    show Measurable fun c : Fin k → ℝ => radiusOfVolume n (c i)
    unfold radiusOfVolume
    exact ((measurable_pi_apply i).div_const _).pow_const _
  let H : (Fin k → ℝ) → ENNReal := fun v => ∏ i, if 0 ≤ E.symm v i then 1 else 0
  have hH : Measurable H := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact Measurable.ite (measurableSet_le measurable_const
      ((measurable_pi_apply i).comp E.symm.measurable)) measurable_const measurable_const
  refine ⟨((volume : Measure (Fin k → ℝ)).withDensity H).map Φ, fun lam hlam => ?_⟩
  set D : (Fin k → ℝ) → ENNReal :=
    fun d => ENNReal.ofReal (lam ^ k * Real.exp (-(lam * ballVol n (d last)))) with hDdef
  have hD : Measurable D := by
    rw [hDdef]
    unfold ballVol
    fun_prop
  have hPS : Measurable (partialSums : (Fin k → ℝ) → (Fin k → ℝ)) := by
    rw [← hE]
    exact E.measurable
  have hlaw : distLaw n k lam =
      ((Measure.pi fun _ : Fin k => expMeasure lam).map partialSums).map Φ := by
    unfold distLaw
    rw [Measure.map_map hΦ hPS]
    rfl
  have hF : Measurable (fun x : Fin k → ℝ => ∏ i, exponentialPDF lam (x i)) :=
    Finset.measurable_prod _ fun i _ => (hpdf_meas lam).comp (measurable_pi_apply i)
  have hpt : (fun x : Fin k → ℝ => ∏ i, exponentialPDF lam (x i)) ∘ E.symm = H * (D ∘ Φ) := by
    funext v
    have hvg : partialSums (E.symm v) = v := by
      rw [← hE]
      exact E.apply_symm_apply v
    have hsum : v last = ∑ i, E.symm v i := by
      conv_lhs => rw [← hvg]
      unfold partialSums
      congr 1
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      rw [Fin.le_iff_val_le_val, hlast]
      have := j.isLt
      show j.val ≤ k - 1
      omega
    have e1 : ∀ i, exponentialPDF lam (E.symm v i) =
        (if 0 ≤ E.symm v i then 1 else 0) *
          ENNReal.ofReal (lam * Real.exp (-(lam * E.symm v i))) := by
      intro i
      rw [exponentialPDF_eq]
      split_ifs <;> simp
    have hprod : ∏ i, exponentialPDF lam (E.symm v i) =
        H v * ENNReal.ofReal (lam ^ k * Real.exp (-(lam * ∑ i, E.symm v i))) := by
      simp_rw [e1]
      rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
      have hr : ∏ i, lam * Real.exp (-(lam * E.symm v i)) =
          lam ^ k * Real.exp (-(lam * ∑ i, E.symm v i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [hr]
    show ∏ i, exponentialPDF lam (E.symm v i) = H v * D (Φ v)
    rw [hprod]
    by_cases hv : 0 ≤ v last
    · have hb : ballVol n (Φ v last) = ∑ i, E.symm v i := by
        rw [← hsum]
        simp only [ballVol, Φ, radiusOfVolume]
        rw [Real.rpow_inv_natCast_pow (div_nonneg hv hω.le) (by omega)]
        field_simp
      simp only [hDdef, hb]
    · have hH0 : H v = 0 := by
        have hex : ∃ i, E.symm v i < 0 := by
          by_contra hcon
          simp only [not_exists, not_lt] at hcon
          exact hv (hsum ▸ Finset.sum_nonneg fun i _ => hcon i)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [not_le.mpr hi])
      rw [hH0]
      simp
  rw [hlaw, hpi lam hlam, ← hE, hmapE _ hF, hpt, withDensity_mul _ hH (hD.comp hΦ),
    hmapΦ Φ hΦ _ D hD]
