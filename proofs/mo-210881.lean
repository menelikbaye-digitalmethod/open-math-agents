import OMAStatements.S_mo_210881

open MeasureTheory ProbabilityTheory Real OMA.S_mo_210881

private lemma stdNormalPi_singleton_zero {n : ℕ} (hn : 0 < n) :
    stdNormalPi n {0} = 0 := by
  have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsub : ({0} : Set (Fin n → ℝ)) ⊆ (fun y => y ⟨0, hn⟩) ⁻¹' {0} := by
    intro y hy
    simp only [Set.mem_singleton_iff] at hy
    simp [hy]
  refine measure_mono_null hsub ?_
  have hmp : MeasurePreserving (fun y : Fin n → ℝ => y ⟨0, hn⟩) (stdNormalPi n) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) ⟨0, hn⟩
  rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
  simp

private lemma euclidNorm_pos_of_ne_zero {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < euclidNorm y := by
  rw [euclidNorm, Real.sqrt_pos]
  refine Finset.sum_pos' (fun i _ => sq_nonneg (y i)) ?_
  by_contra h
  push Not at h
  apply hy
  ext i
  have hi := h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (y i)))

private lemma sum_sq_sphereProj {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) :
    ∑ i : Fin n, sphereProj y i ^ 2 = 1 := by
  have hpos : 0 < ∑ i : Fin n, y i ^ 2 := by
    have := euclidNorm_pos_of_ne_zero hy
    rwa [euclidNorm, Real.sqrt_pos] at this
  simp only [sphereProj, div_pow, euclidNorm, Real.sq_sqrt hpos.le, ← Finset.sum_div]
  exact div_self hpos.ne'

private lemma sphereProj_bounds {n : ℕ} (hn : 0 < n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    1 / Real.sqrt n ≤ infNorm (sphereProj y) ∧ infNorm (sphereProj y) ≤ 1 := by
  have hsum := sum_sq_sphereProj hy
  have hbdd : BddAbove (Set.range fun i : Fin n => |sphereProj y i|) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hnonneg : 0 ≤ infNorm (sphereProj y) :=
    le_trans (abs_nonneg _) (le_ciSup hbdd ⟨0, hn⟩)
  constructor
  · have h1 : (1 : ℝ) ≤ (n : ℝ) * infNorm (sphereProj y) ^ 2 := by
      calc (1 : ℝ) = ∑ i : Fin n, sphereProj y i ^ 2 := hsum.symm
        _ ≤ ∑ _i : Fin n, infNorm (sphereProj y) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs (sphereProj y i)]
          exact sq_le_sq' (by linarith [abs_nonneg (sphereProj y i), hnonneg]) (le_ciSup hbdd i)
        _ = (n : ℝ) * infNorm (sphereProj y) ^ 2 := by simp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn0)]
    have hsq : 1 ≤ (infNorm (sphereProj y) * Real.sqrt n) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn0.le]
      linarith
    nlinarith [mul_nonneg hnonneg (Real.sqrt_nonneg n)]
  · refine ciSup_le fun i => ?_
    have hsq : sphereProj y i ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (sphereProj y i)]

private lemma cdf_le_inv_sqrt {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ≤ 1 / Real.sqrt n) :
    (stdNormalPi n).real {y | infNorm (sphereProj y) < r} = 0 := by
  have hsub : {y : Fin n → ℝ | infNorm (sphereProj y) < r} ⊆ {0} := by
    intro y hy
    by_contra hy0
    have := (sphereProj_bounds hn hy0).1
    linarith [Set.mem_ofPred_eq.mp hy]
  rw [measureReal_def, measure_mono_null hsub (stdNormalPi_singleton_zero hn), ENNReal.toReal_zero]

private lemma cdf_ge_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 ≤ r) :
    (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} = 1 := by
  have huniv : {y : Fin n → ℝ | infNorm (sphereProj y) ≤ r} = Set.univ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hy : y = 0
    · subst hy
      have : infNorm (sphereProj (0 : Fin n → ℝ)) = 0 := by
        simp [infNorm, sphereProj, euclidNorm]
      rw [this]
      linarith
    · exact le_trans (sphereProj_bounds hn hy).2 hr
  have : IsProbabilityMeasure (stdNormalPi n) := by unfold stdNormalPi; infer_instance
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

private lemma measureReal_swap_coord {n : ℕ} (i j : Fin n) (P : ℝ → Prop)
    (hPm : MeasurableSet {x : ℝ | P x}) :
    (stdNormalPi n).real {y | P |sphereProj y i|} = (stdNormalPi n).real {y | P |sphereProj y j|} := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ).symm
  have hmp : MeasurePreserving e (stdNormalPi n) (stdNormalPi n) :=
    (measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) σ).symm
  have he_apply : ∀ (y : Fin n → ℝ) (k : Fin n), e y k = y (σ k) := fun _ _ => rfl
  have hnorm : ∀ y : Fin n → ℝ, euclidNorm (e y) = euclidNorm y := by
    intro y
    simp only [euclidNorm]
    congr 1
    simp_rw [he_apply]
    exact Fintype.sum_equiv σ _ _ fun _ => rfl
  have hpre : e ⁻¹' {y | P |sphereProj y j|} = {y | P |sphereProj y i|} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, sphereProj, hnorm, he_apply, σ,
      Equiv.swap_apply_right]
  have hmeas : MeasurableSet {y : Fin n → ℝ | P |sphereProj y j|} := by
    have hm : Measurable (fun y : Fin n → ℝ => |sphereProj y j|) := by
      unfold sphereProj euclidNorm
      fun_prop
    exact hPm.preimage hm
  rw [← hpre]
  exact hmp.measureReal_preimage hmeas.nullMeasurableSet

private lemma coord_lt_eq_sq {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) (i : Fin n) :
    (stdNormalPi n).real {y | |sphereProj y i| < r} =
      (stdNormalPi n).real {y | y i ^ 2 < r ^ 2 * ∑ j, y j ^ 2} := by
  have hae : ({y : Fin n → ℝ | |sphereProj y i| < r} : Set (Fin n → ℝ)) =ᵐ[stdNormalPi n]
      {y : Fin n → ℝ | y i ^ 2 < r ^ 2 * ∑ j, y j ^ 2} := by
    have h0 : ∀ᵐ y ∂(stdNormalPi n), y ≠ 0 := by
      rw [ae_iff]
      convert stdNormalPi_singleton_zero hn using 2
      ext y; simp
    filter_upwards [h0] with y hy
    change (|sphereProj y i| < r) = (y i ^ 2 < r ^ 2 * ∑ j, y j ^ 2)
    apply propext
    have hpos : 0 < euclidNorm y := euclidNorm_pos_of_ne_zero hy
    have hsum : ∑ j, y j ^ 2 = euclidNorm y ^ 2 := by
      rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [sphereProj, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, hsum, ← sq_abs (y i),
      ← mul_pow, sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hr.le hpos.le)]
  exact measureReal_congr hae

private lemma non_indep_contrast {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    (hrn : r ≤ 1 / Real.sqrt n) :
    (stdNormalPi n).real {y | infNorm (sphereProj y) < r} <
      ∏ i : Fin n, (stdNormalPi n).real {y | |sphereProj y i| < r} := by
  have hn0 : 0 < n := by omega
  rw [cdf_le_inv_sqrt hn0 hrn]
  refine Finset.prod_pos fun i _ => ?_
  rw [measureReal_swap_coord i ⟨0, hn0⟩ (· < r) measurableSet_Iio]
  let T : Fin n → Set ℝ := fun k =>
    if k = ⟨0, hn0⟩ then Set.Ioo (-(r / 2)) (r / 2)
    else if k = ⟨1, by omega⟩ then Set.Ioi 1
    else Set.univ
  have hsub : Set.univ.pi T ⊆ {y : Fin n → ℝ | |sphereProj y ⟨0, hn0⟩| < r} := by
    intro y hy
    have hy0 : |y ⟨0, hn0⟩| < r / 2 := by
      have := hy ⟨0, hn0⟩ (Set.mem_univ _)
      simpa [T, abs_lt] using this
    have hy1 : (1 : ℝ) < y ⟨1, by omega⟩ := by
      have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, hn0⟩ := by simp [Fin.ext_iff]
      have := hy ⟨1, by omega⟩ (Set.mem_univ _)
      simpa [T, hne] using this
    have hge1 : 1 < euclidNorm y := by
      rw [euclidNorm]
      refine Real.lt_sqrt_of_sq_lt ?_
      have h1 : (1 : ℝ) ^ 2 < y ⟨1, by omega⟩ ^ 2 := by nlinarith
      exact h1.trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ _))
    rw [Set.mem_ofPred_eq, sphereProj, abs_div, abs_of_pos (zero_lt_one.trans hge1)]
    calc |y ⟨0, hn0⟩| / euclidNorm y ≤ |y ⟨0, hn0⟩| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hge1.le
      _ = |y ⟨0, hn0⟩| := div_one _
      _ < r / 2 := hy0
      _ < r := half_lt_self hr
  have hpi : stdNormalPi n (Set.univ.pi T) ≠ 0 := by
    rw [stdNormalPi, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
    intro hzero
    have hv := hac hzero
    dsimp only [T] at hv
    split_ifs at hv
    · have : (volume : Measure ℝ) (Set.Ioo (-(r / 2)) (r / 2)) = ENNReal.ofReal r := by
        rw [Real.volume_Ioo]
        congr 1; ring
      rw [this, ENNReal.ofReal_eq_zero] at hv
      linarith
    · rw [Real.volume_Ioi] at hv
      exact ENNReal.top_ne_zero hv
    · simp at hv
  have hne : stdNormalPi n {y : Fin n → ℝ | |sphereProj y ⟨0, hn0⟩| < r} ≠ 0 :=
    fun h => hpi (measure_mono_null hsub h)
  have : IsProbabilityMeasure (stdNormalPi n) := by unfold stdNormalPi; infer_instance
  rw [measureReal_def]
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

private lemma disjoint_high_r {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 / Real.sqrt 2 ≤ r) :
    (stdNormalPi n).real {y | r < infNorm (sphereProj y)} =
      (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} ∧
    (stdNormalPi n).real {y | infNorm (sphereProj y) ≤ r} =
      1 - (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} := by
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hbdd : ∀ y : Fin n → ℝ, BddAbove (Set.range fun i : Fin n => |sphereProj y i|) :=
    fun _ => Set.Finite.bddAbove (Set.finite_range _)
  have hunion : {y : Fin n → ℝ | r < infNorm (sphereProj y)} =
      ⋃ i : Fin n, {y : Fin n → ℝ | r < |sphereProj y i|} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, infNorm]
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact lt_ciSup_iff (hbdd y)
  have hdisj : Pairwise (fun i j : Fin n => Disjoint {y : Fin n → ℝ | r < |sphereProj y i|}
      {y : Fin n → ℝ | r < |sphereProj y j|}) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp [sphereProj] at hyi
      linarith
    have hsum := sum_sq_sphereProj hy0
    have h2 : 1 < sphereProj y i ^ 2 + sphereProj y j ^ 2 := by
      have hri : r ^ 2 < sphereProj y i ^ 2 := by
        rw [← sq_abs (sphereProj y i)]
        exact sq_lt_sq' (by linarith [abs_nonneg (sphereProj y i)]) hyi
      have hrj : r ^ 2 < sphereProj y j ^ 2 := by
        rw [← sq_abs (sphereProj y j)]
        exact sq_lt_sq' (by linarith [abs_nonneg (sphereProj y j)]) hyj
      have hr2 : (1 : ℝ) / 2 ≤ r ^ 2 := by
        calc (1 : ℝ) / 2 = (1 / Real.sqrt 2) ^ 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
          _ ≤ r ^ 2 := sq_le_sq' (by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]) hr
      linarith
    have hle : sphereProj y i ^ 2 + sphereProj y j ^ 2 ≤ ∑ k : Fin n, sphereProj y k ^ 2 := by
      rw [← Finset.sum_pair hij (f := fun k => sphereProj y k ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    linarith
  have hm : ∀ i : Fin n, MeasurableSet {y : Fin n → ℝ | r < |sphereProj y i|} := fun i => by
    have : Measurable (fun y : Fin n → ℝ => |sphereProj y i|) := by unfold sphereProj euclidNorm; fun_prop
    exact measurableSet_Ioi.preimage this
  have hprob : IsProbabilityMeasure (stdNormalPi n) := by unfold stdNormalPi; infer_instance
  have hfirst : (stdNormalPi n).real {y | r < infNorm (sphereProj y)} =
      (n : ℝ) * (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} := by
    rw [hunion, measureReal_iUnion_fintype hdisj hm]
    have hsym : ∀ i : Fin n, (stdNormalPi n).real {y | r < |sphereProj y i|} =
        (stdNormalPi n).real {y | r < |sphereProj y ⟨0, hn⟩|} :=
      fun i => measureReal_swap_coord i ⟨0, hn⟩ (r < ·) measurableSet_Ioi
    simp_rw [hsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine ⟨hfirst, ?_⟩
  have hcompl : {y : Fin n → ℝ | infNorm (sphereProj y) ≤ r} =
      {y : Fin n → ℝ | r < infNorm (sphereProj y)}ᶜ := by
    ext y; simp [not_lt]
  have hm_inf : MeasurableSet {y : Fin n → ℝ | r < infNorm (sphereProj y)} := by
    rw [hunion]
    exact MeasurableSet.iUnion hm
  rw [hcompl, measureReal_compl hm_inf, measureReal_def, measure_univ, ENNReal.toReal_one, hfirst]

private lemma integrable_exp_neg_sum_sq_div_two (m : ℕ) :
    Integrable (fun y : Fin m → ℝ => rexp (-(∑ j, y j ^ 2) / 2)) := by
  have hfn : (fun y : Fin m → ℝ => rexp (-(∑ j, y j ^ 2) / 2)) =
      fun y => ∏ j : Fin m, rexp (-(1 / 2 : ℝ) * y j ^ 2) := by
    ext y
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum]
    ring
  rw [hfn, MeasureTheory.volume_pi]
  exact Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by norm_num)

private lemma lintegral_pi_gaussianReal_eq {m : ℕ} {f : (Fin m → ℝ) → ENNReal}
    (hf : Measurable f) :
    ∫⁻ u, f u ∂(Measure.pi (fun _ : Fin m => gaussianReal 0 1)) =
      ∫⁻ u, ENNReal.ofReal ((√(2 * π))⁻¹ ^ m * rexp (-(∑ j, u j ^ 2) / 2)) * f u := by
  induction m with
  | zero =>
    have hf0 : ∀ u : Fin 0 → ℝ, f u = f 0 := fun u => by congr; exact Subsingleton.elim u 0
    have hs : ∀ u : Fin 0 → ℝ,
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ 0 * rexp (-(∑ j, u j ^ 2) / 2)) * f u = f 0 := by
      intro u
      simp [hf0 u]
    simp_rw [hs, hf0, lintegral_const]
    have hp : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_of_empty, measure_univ]
    rw [measure_univ, hp]
  | succ d ih =>
    set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    have hmp : MeasurePreserving e
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin d => gaussianReal 0 1)))
        (Measure.pi (fun _ : Fin (d + 1) => gaussianReal 0 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0).symm
    have hmpV : MeasurePreserving e
        (volume.prod (volume : Measure (Fin d → ℝ)))
        (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    rw [lintegral_prod (fun p : ℝ × (Fin d → ℝ) => f (e p)) (hf.comp e.measurable).aemeasurable]
    have hinner : ∀ x : ℝ,
        (∫⁻ u : Fin d → ℝ, f (e (x, u)) ∂(Measure.pi (fun _ : Fin d => gaussianReal 0 1))) =
        ∫⁻ u : Fin d → ℝ, ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-(∑ j, u j ^ 2) / 2)) *
          f (e (x, u)) :=
      fun x => ih (hf.comp (e.measurable.comp measurable_prodMk_left))
    simp_rw [hinner]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable]
    swap
    · exact (Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin d → ℝ) =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-(∑ j, p.2 j ^ 2) / 2)) * f (e p))
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hf.comp e.measurable))).aemeasurable
    have hm : ∀ x : ℝ, Measurable (fun u : Fin d → ℝ =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-(∑ j, u j ^ 2) / 2)) * f (e (x, u))) :=
      fun x => (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hf.comp (e.measurable.comp measurable_prodMk_left))
    simp_rw [Pi.mul_apply, ← lintegral_const_mul _ (hm _)]
    rw [← lintegral_prod (fun p : ℝ × (Fin d → ℝ) =>
        gaussianPDF 0 1 p.1 *
          (ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-(∑ j, p.2 j ^ 2) / 2)) * f (e p)))]
    swap
    · exact ((measurable_gaussianPDF 0 1).comp measurable_fst |>.mul
        ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul (hf.comp e.measurable))).aemeasurable
    rw [← hmpV.lintegral_comp_emb e.measurableEmbedding]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun p : ℝ × (Fin d → ℝ) => ?_)
    dsimp only
    rw [gaussianPDF_def, gaussianPDFReal_def]
    have h1 : 0 ≤ (√(2 * π * (1 : NNReal)))⁻¹ * rexp (-(p.1 - 0) ^ 2 / (2 * (1 : NNReal))) := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul h1]
    congr 2
    have hsum : ∑ j : Fin (d + 1), e p j ^ 2 = p.1 ^ 2 + ∑ j : Fin d, p.2 j ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp [e]
    rw [hsum]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_mul_mul_comm, ← pow_succ', ← Real.exp_add]
    congr 2
    ring

private def coneSet (d : ℕ) (α : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {y | 0 < |y 0| ∧ 0 < Real.sqrt (∑ j : Fin d, y j.succ ^ 2) ∧
    Real.cos α * Real.sqrt (∑ j : Fin d, y j.succ ^ 2) < Real.sin α * |y 0|}

private lemma coneSet_measurable (d : ℕ) (α : ℝ) : MeasurableSet (coneSet d α) := by
  unfold coneSet
  have hm0 : Measurable (fun y : Fin (d + 1) → ℝ => |y 0|) :=
    (measurable_pi_apply 0).abs
  have hm1 : Measurable (fun y : Fin (d + 1) → ℝ => Real.sqrt (∑ j : Fin d, y j.succ ^ 2)) :=
    (Finset.measurable_sum _ fun j _ => (measurable_pi_apply j.succ).pow_const 2).sqrt
  exact (measurableSet_lt measurable_const hm0).inter
    ((measurableSet_lt measurable_const hm1).inter
      (measurableSet_lt (measurable_const.mul hm1) (measurable_const.mul hm0)))

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun s : ℝ => |s| ^ k * rexp (-s ^ 2 / 4)) := by
  have hbound : ∀ s : ℝ, ‖|s| ^ k * rexp (-s ^ 2 / 4)‖ ≤
      (8 ^ k * (k.factorial : ℝ) + 1) * rexp (-s ^ 2 / 8) := by
    intro s
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg s) _) (Real.exp_pos _).le)]
    by_cases hs : |s| ≤ 1
    · have h1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
      have h2 : rexp (-s ^ 2 / 4) ≤ rexp (-s ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by linarith [sq_nonneg s])
      calc |s| ^ k * rexp (-s ^ 2 / 4) ≤ 1 * rexp (-s ^ 2 / 8) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ ≤ (8 ^ k * (k.factorial : ℝ) + 1) * rexp (-s ^ 2 / 8) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            linarith [show (0 : ℝ) ≤ 8 ^ k * (k.factorial : ℝ) by positivity]
    · push Not at hs
      have hpow : |s| ^ k ≤ |s| ^ (2 * k) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg s) (by nlinarith [abs_nonneg s]) k
      have hexp : (s ^ 2 / 8) ^ k / (k.factorial : ℝ) ≤ rexp (s ^ 2 / 8) :=
        Real.pow_div_factorial_le_exp (s ^ 2 / 8) (by positivity) k
      have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h8 : |s| ^ (2 * k) = 8 ^ k * (s ^ 2 / 8) ^ k := by
        rw [← mul_pow, pow_mul, sq_abs]
        congr 1; ring
      have hle : |s| ^ (2 * k) * rexp (-s ^ 2 / 8) ≤ 8 ^ k * (k.factorial : ℝ) := by
        rw [h8, mul_assoc]
        calc 8 ^ k * ((s ^ 2 / 8) ^ k * rexp (-s ^ 2 / 8))
            ≤ 8 ^ k * (rexp (s ^ 2 / 8) * (k.factorial : ℝ) * rexp (-s ^ 2 / 8)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hfac).mp hexp) (Real.exp_pos _).le
          _ = 8 ^ k * (k.factorial : ℝ) := by
              rw [mul_right_comm (rexp (s ^ 2 / 8)), ← Real.exp_add,
                show s ^ 2 / 8 + -s ^ 2 / 8 = 0 by ring, Real.exp_zero, one_mul]
      calc |s| ^ k * rexp (-s ^ 2 / 4)
          ≤ |s| ^ (2 * k) * (rexp (-s ^ 2 / 8) * rexp (-s ^ 2 / 8)) := by
            refine mul_le_mul hpow ?_ (Real.exp_pos _).le (pow_nonneg (abs_nonneg s) _)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = (|s| ^ (2 * k) * rexp (-s ^ 2 / 8)) * rexp (-s ^ 2 / 8) := by ring
        _ ≤ (8 ^ k * (k.factorial : ℝ) + 1) * rexp (-s ^ 2 / 8) := by
            refine mul_le_mul_of_nonneg_right (hle.trans (by linarith)) (Real.exp_pos _).le
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul
      (8 ^ k * (k.factorial : ℝ) + 1)) (by fun_prop) (ae_of_all _ fun s => ?_)
  convert hbound s using 2
  ring_nf

private lemma cone_integral_eq {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2) :
    (stdNormalPi (d + 1)).real (coneSet d α) =
      (2 * (√(2 * π))⁻¹ ^ (d + 1) * (d : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ d * rexp (-ρ ^ 2 / 2)) *
        ∫ θ in (0 : ℝ)..α, Real.sin θ ^ (d - 1) := by
  unfold stdNormalPi
  have hm := coneSet_measurable d α
  have hm_exp : Measurable (fun y : Fin (d + 1) → ℝ => rexp (-(∑ j, y j ^ 2) / 2)) :=
    ((Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).pow_const 2).neg.div_const 2).exp
  have hreal : (Measure.pi (fun _ : Fin (d + 1) => gaussianReal 0 1)).real (coneSet d α) =
      (√(2 * π))⁻¹ ^ (d + 1) *
        ∫ y : Fin (d + 1) → ℝ, (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y := by
    rw [measureReal_def, ← lintegral_indicator_one hm,
      lintegral_pi_gaussianReal_eq (measurable_one.indicator hm)]
    have hconst : (0 : ℝ) ≤ (√(2 * π))⁻¹ ^ (d + 1) := by positivity
    have hint : Integrable (fun y : Fin (d + 1) → ℝ =>
        (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y) := by
      refine Integrable.mono' (integrable_exp_neg_sum_sq_div_two (d + 1))
        (hm_exp.indicator hm).aestronglyMeasurable ?_
      filter_upwards with y
      by_cases hy : y ∈ coneSet d α
      · simp [hy]
      · simp [hy, (Real.exp_pos _).le]
    have hrew : (∫⁻ y : Fin (d + 1) → ℝ,
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ (d + 1) * rexp (-(∑ j, y j ^ 2) / 2)) *
          (coneSet d α).indicator 1 y) =
        ∫⁻ y : Fin (d + 1) → ℝ, ENNReal.ofReal ((√(2 * π))⁻¹ ^ (d + 1)) *
          ENNReal.ofReal ((coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y) := by
      refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      by_cases hy : y ∈ coneSet d α
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Pi.one_apply, mul_one,
          ENNReal.ofReal_mul hconst]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero,
          ENNReal.ofReal_zero, mul_zero]
    rw [hrew]
    have hcm : (∫⁻ y : Fin (d + 1) → ℝ, ENNReal.ofReal ((√(2 * π))⁻¹ ^ (d + 1)) *
          ENNReal.ofReal ((coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y)) =
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ (d + 1)) *
          ∫⁻ y : Fin (d + 1) → ℝ,
            ENNReal.ofReal ((coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y) :=
      lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (hm_exp.indicator hm))
    rw [hcm, ← ofReal_integral_eq_lintegral_ofReal hint]
    · rw [← ENNReal.ofReal_mul hconst, ENNReal.toReal_ofReal]
      exact mul_nonneg hconst (integral_nonneg fun y => by
        by_cases hy : y ∈ coneSet d α
        · simp [hy, (Real.exp_pos _).le]
        · simp [hy])
    · filter_upwards with y
      by_cases hy : y ∈ coneSet d α
      · simp [hy, (Real.exp_pos _).le]
      · simp [hy]
  rw [hreal]
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hmpV : MeasurePreserving e (volume.prod (volume : Measure (Fin d → ℝ)))
      (volume : Measure (Fin (d + 1) → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm
  have hmpL : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    PiLp.volume_preserving_toLp (Fin d)
  have hint_prod : Integrable (fun p : ℝ × (Fin d → ℝ) =>
      (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) (e p)) (volume.prod volume) := by
    change Integrable ((fun y => (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) y) ∘ e)
      (volume.prod volume)
    rw [hmpV.integrable_comp_emb e.measurableEmbedding]
    refine Integrable.mono' (integrable_exp_neg_sum_sq_div_two (d + 1))
      (hm_exp.indicator hm).aestronglyMeasurable ?_
    filter_upwards with y
    by_cases hy : y ∈ coneSet d α
    · simp [hy]
    · simp [hy, (Real.exp_pos _).le]
  rw [← hmpV.integral_comp', integral_prod _ hint_prod]
  let G : ℝ → ℝ → ℝ := fun x r =>
    if 0 < |x| ∧ 0 < r ∧ Real.cos α * r < Real.sin α * |x| then rexp (-(x ^ 2 + r ^ 2) / 2) else 0
  have hinner : ∀ x : ℝ,
      (∫ u : Fin d → ℝ, (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) (e (x, u))) =
      (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (d - 1) * G x s := by
    intro x
    have hfn : ∀ u : Fin d → ℝ,
        (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) (e (x, u)) =
        G x ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ := by
      intro u
      have hnorm : ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ = Real.sqrt (∑ j : Fin d, u j ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs]
      have hsq : ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ ^ 2 = ∑ j : Fin d, u j ^ 2 := by
        rw [hnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have he0 : e (x, u) 0 = x := by simp [e]
      have hesucc : ∀ j : Fin d, e (x, u) j.succ = u j := fun j => by simp [e]
      have hsum : ∑ j : Fin (d + 1), e (x, u) j ^ 2 =
          x ^ 2 + ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ ^ 2 := by
        rw [Fin.sum_univ_succ, he0, hsq]
        simp_rw [hesucc]
      have hmem : e (x, u) ∈ coneSet d α ↔
          0 < |x| ∧ 0 < ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ ∧
            Real.cos α * ‖MeasurableEquiv.toLp 2 (Fin d → ℝ) u‖ < Real.sin α * |x| := by
        simp only [coneSet, Set.mem_ofPred_eq, he0, hesucc, hnorm]
      dsimp only [G]
      by_cases hc : e (x, u) ∈ coneSet d α
      · rw [Set.indicator_of_mem hc, if_pos (hmem.mp hc), hsum]
      · rw [Set.indicator_of_notMem hc, if_neg (fun h => hc (hmem.mpr h))]
    simp_rw [hfn]
    rw [hmpL.integral_comp' (fun v : EuclideanSpace ℝ (Fin d) => G x ‖v‖)]
    have hnonempty : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hnontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  simp_rw [hinner, integral_const_mul]
  let H : ℝ → ℝ := fun x => ∫ s in Set.Ioi (0 : ℝ), s ^ (d - 1) * G x s
  have hH_even : ∀ x : ℝ, H (-x) = H x := fun x => by simp only [H, G, abs_neg, neg_sq]
  have hH_int : Integrable H := by
    have hi : Integrable (fun x : ℝ =>
        ∫ u : Fin d → ℝ, (coneSet d α).indicator (fun y => rexp (-(∑ j, y j ^ 2) / 2)) (e (x, u))) :=
      hint_prod.integral_prod_left
    simp_rw [hinner] at hi
    have hcpos : (d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_pos.mpr hd).ne' ?_
      rw [measureReal_def, @EuclideanSpace.volume_ball (Fin d) (Fin.pos_iff_nonempty.mp hd) _ 0 1]
      simp only [Fintype.card_fin, one_pow, ENNReal.ofReal_one, one_mul, ne_eq, ENNReal.toReal_eq_zero_iff,
        ENNReal.ofReal_eq_zero, ENNReal.ofReal_ne_top, or_false, not_le]
      have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      have hgam : 0 < Gamma ((d : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
      positivity
    simpa [H, mul_div_cancel_left₀ _ hcpos] using
      hi.div_const ((d : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1))
  have hsplit_x : ∫ x : ℝ, H x = 2 * ∫ x in Set.Ioi (0 : ℝ), H x := by
    rw [← integral_add_compl measurableSet_Ioi hH_int]
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic (0 : ℝ) := Set.compl_Ioi
    rw [hcompl, integral_Iic_eq_integral_Iio]
    have hneg : ∫ x in Set.Iio (0 : ℝ), H x = ∫ x in Set.Ioi (0 : ℝ), H x := by
      have hmpN : MeasurePreserving Neg.neg (volume : Measure ℝ) volume := Measure.measurePreserving_neg volume
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      have hemb := hmpN.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding H (Set.Ioi 0)
      simp_rw [hH_even, hpre] at hemb
      exact hemb
    rw [hneg]
    ring
  rw [hsplit_x]
  let F2 : ℝ × ℝ → ℝ := fun p =>
    if 0 < p.1 ∧ 0 < p.2 ∧ Real.cos α * p.2 < Real.sin α * p.1 then
      p.2 ^ (d - 1) * rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
    else 0
  have hF2_int : Integrable F2 (volume.prod volume) := by
    have hbound : Integrable (fun p : ℝ × ℝ =>
        rexp (-(1 / 2 : ℝ) * p.1 ^ 2) * (|p.2| ^ (d - 1) * rexp (-p.2 ^ 2 / 4)))
        (volume.prod volume) :=
      (integrable_exp_neg_mul_sq (by norm_num)).mul_prod (integrable_pow_mul_exp_neg_sq (d - 1))
    refine Integrable.mono' hbound ?_ (ae_of_all _ fun p => ?_)
    · have hmF2 : Measurable F2 := by
        refine Measurable.ite ?_ (by fun_prop) measurable_const
        exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt (measurable_const.mul measurable_snd) (measurable_const.mul measurable_fst)))
      exact hmF2.aestronglyMeasurable
    · dsimp only [F2]
      split_ifs with hp
      · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.2.1.le _) (Real.exp_pos _).le)]
        have hexp : rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2) ≤ rexp (-(1 / 2 : ℝ) * p.1 ^ 2) * rexp (-p.2 ^ 2 / 4) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith [sq_nonneg p.2])
        calc p.2 ^ (d - 1) * rexp (-(p.1 ^ 2 + p.2 ^ 2) / 2)
            ≤ |p.2| ^ (d - 1) * (rexp (-(1 / 2 : ℝ) * p.1 ^ 2) * rexp (-p.2 ^ 2 / 4)) := by
              rw [abs_of_pos hp.2.1]
              exact mul_le_mul_of_nonneg_left hexp (pow_nonneg hp.2.1.le _)
          _ = rexp (-(1 / 2 : ℝ) * p.1 ^ 2) * (|p.2| ^ (d - 1) * rexp (-p.2 ^ 2 / 4)) := by ring
      · rw [norm_zero]
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (abs_nonneg p.2) _) (Real.exp_pos _).le)
  have hF2_eq : ∫ x in Set.Ioi (0 : ℝ), H x = ∫ p : ℝ × ℝ, F2 p := by
    have hprod_vol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hprod_vol, integral_prod _ hF2_int]
    have hzero : ∀ x ≤ (0 : ℝ), ∫ s : ℝ, F2 (x, s) = 0 := fun x hx => by
      have : (fun s => F2 (x, s)) = 0 := by ext s; simp [F2, not_lt.mpr hx]
      rw [this]
      simp
    have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), ∫ s : ℝ, F2 (x, s) = H x := fun x hx => by
      have hx' : 0 < x := Set.mem_Ioi.mp hx
      dsimp only [H]
      rw [← integral_indicator measurableSet_Ioi]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioi (0 : ℝ)
      · have hs' : 0 < s := Set.mem_Ioi.mp hs
        rw [Set.indicator_of_mem hs]
        simp only [F2, G, hx', hs', abs_of_pos hx', true_and]
        split_ifs <;> ring_nf
      · rw [Set.indicator_of_notMem hs]
        simp [F2, show ¬(0 < s) from hs]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx, hpos x hx]
    · rw [Set.indicator_of_notMem hx, hzero x (not_lt.mp hx)]
  rw [hF2_eq, ← integral_comp_polarCoord_symm F2]
  have hpolar_set : ∀ ρ θ : ℝ, 0 < ρ → θ ∈ Set.Ioo (-π) π →
      (0 < ρ * Real.cos θ ∧ 0 < ρ * Real.sin θ ∧
        Real.cos α * (ρ * Real.sin θ) < Real.sin α * (ρ * Real.cos θ) ↔ θ ∈ Set.Ioo 0 α) := by
    intro ρ θ hρ hθ
    have hcos_pos : ∀ t ∈ Set.Ioo 0 (π / 2), 0 < Real.cos t :=
      fun t ht => Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    have hsin_pos : ∀ t ∈ Set.Ioo 0 (π / 2), 0 < Real.sin t :=
      fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    constructor
    · rintro ⟨hc, hs, hcs⟩
      have hc0 : 0 < Real.cos θ := pos_of_mul_pos_right hc hρ.le
      have hs0 : 0 < Real.sin θ := pos_of_mul_pos_right hs hρ.le
      have hθ0 : 0 < θ := by
        by_contra hle
        push Not at hle
        have : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [hθ.1])
        linarith
      have hθpi2 : θ < π / 2 := by
        by_contra hge
        push Not at hge
        have : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hθ.2])
        linarith
      have hdiff : 0 < Real.sin (α - θ) := by
        rw [Real.sin_sub]
        have hmul : ρ * (Real.cos α * Real.sin θ) < ρ * (Real.sin α * Real.cos θ) := by linarith
        linarith [lt_of_mul_lt_mul_left hmul hρ.le]
      have hsub_lt : θ < α := by
        by_contra hle
        push Not at hle
        have : Real.sin (α - θ) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hα0, hθpi2])
        linarith
      exact ⟨hθ0, hsub_lt⟩
    · intro hmem
      have hθpi2 : θ < π / 2 := lt_of_lt_of_le hmem.2 hαpi
      have hc0 : 0 < Real.cos θ := hcos_pos θ ⟨hmem.1, hθpi2⟩
      have hs0 : 0 < Real.sin θ := hsin_pos θ ⟨hmem.1, hθpi2⟩
      refine ⟨mul_pos hρ hc0, mul_pos hρ hs0, ?_⟩
      have hdiff : 0 < Real.sin (α - θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hmem.1, hmem.2])
          (by linarith [hmem.1, hαpi, Real.pi_pos])
      rw [Real.sin_sub] at hdiff
      nlinarith
  have hsub_t : Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 α ⊆ polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    exact ⟨hρ, by linarith [hθ.1, Real.pi_pos], lt_of_lt_of_le hθ.2 (by linarith [hαpi, Real.pi_pos])⟩
  have hrew_p : ∫ p in polarCoord.target, p.1 • F2 (polarCoord.symm p) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 α,
        (p.1 ^ d * rexp (-p.1 ^ 2 / 2)) * (Real.sin p.2 ^ (d - 1)) := by
    rw [← integral_indicator polarCoord.open_target.measurableSet,
      ← integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo)]
    refine integral_congr_ae (ae_of_all _ fun ⟨ρ, θ⟩ => ?_)
    by_cases hp : (ρ, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 α
    · have hp_t : (ρ, θ) ∈ polarCoord.target := hsub_t hp
      rw [Set.indicator_of_mem hp_t, Set.indicator_of_mem hp]
      have hcond := (hpolar_set ρ θ hp.1 hp_t.2).mpr hp.2
      simp only [F2, polarCoord_symm_apply, smul_eq_mul]
      rw [if_pos hcond]
      have hcs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        calc (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2
            = ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = ρ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
          _ = ρ ^ 2 := mul_one _
      have hpow : ρ * (ρ ^ (d - 1) * Real.sin θ ^ (d - 1)) = ρ ^ d * Real.sin θ ^ (d - 1) := by
        rw [← mul_assoc, mul_comm ρ (ρ ^ (d - 1)), ← pow_succ, Nat.sub_add_cancel hd]
      calc ρ * ((ρ * Real.sin θ) ^ (d - 1) * rexp (-((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) / 2))
          = ρ * (ρ ^ (d - 1) * Real.sin θ ^ (d - 1) * rexp (-ρ ^ 2 / 2)) := by
            rw [mul_pow, hcs]
        _ = (ρ * (ρ ^ (d - 1) * Real.sin θ ^ (d - 1))) * rexp (-ρ ^ 2 / 2) := by ring
        _ = (ρ ^ d * Real.sin θ ^ (d - 1)) * rexp (-ρ ^ 2 / 2) := by rw [hpow]
        _ = (ρ ^ d * rexp (-ρ ^ 2 / 2)) * Real.sin θ ^ (d - 1) := by ring
    · rw [Set.indicator_of_notMem hp]
      by_cases hp_t : (ρ, θ) ∈ polarCoord.target
      · rw [Set.indicator_of_mem hp_t]
        have hnot : ¬ (0 < ρ * Real.cos θ ∧ 0 < ρ * Real.sin θ ∧
            Real.cos α * (ρ * Real.sin θ) < Real.sin α * (ρ * Real.cos θ)) := by
          intro h
          exact hp ⟨hp_t.1, (hpolar_set ρ θ hp_t.1 hp_t.2).mp h⟩
        simp [F2, polarCoord_symm_apply, hnot]
      · rw [Set.indicator_of_notMem hp_t]
  have hprod_split : ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo 0 α,
        (p.1 ^ d * rexp (-p.1 ^ 2 / 2)) * (Real.sin p.2 ^ (d - 1)) =
      (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ d * rexp (-ρ ^ 2 / 2)) *
        ∫ θ in Set.Ioo 0 α, Real.sin θ ^ (d - 1) := by
    have hprod_vol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    rw [hprod_vol]
    exact setIntegral_prod_mul (fun ρ => ρ ^ d * rexp (-ρ ^ 2 / 2))
      (fun θ => Real.sin θ ^ (d - 1)) (Set.Ioi 0) (Set.Ioo 0 α)
  rw [hrew_p, hprod_split]
  have hθ_int : ∫ θ in Set.Ioo (0 : ℝ) α, Real.sin θ ^ (d - 1) =
      ∫ θ in (0 : ℝ)..α, Real.sin θ ^ (d - 1) := by
    rw [intervalIntegral.integral_of_le hα0.le, ← integral_Ioc_eq_integral_Ioo]
  rw [hθ_int]
  ring

private lemma polar_marginal_formula {n : ℕ} (hn2 : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (stdNormalPi n).real {y | r < |sphereProj y ⟨0, by omega⟩|} =
      (∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (n - 2)) /
        (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (n - 2)) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have hn_sub : d + 1 - 2 = d - 1 := by omega
  rw [hn_sub]
  have hnull : ∀ i : Fin (d + 1), stdNormalPi (d + 1) {y | y i = 0} = 0 := fun i => by
    have hns : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hmp : MeasurePreserving (fun y : Fin (d + 1) → ℝ => y i) (stdNormalPi (d + 1)) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin (d + 1) => gaussianReal 0 1) i
    change stdNormalPi (d + 1) ((fun y : Fin (d + 1) → ℝ => y i) ⁻¹' {0}) = 0
    rw [hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    simp
  have hae0 : ∀ᵐ y ∂(stdNormalPi (d + 1)), y 0 ≠ 0 ∧ y ⟨1, by omega⟩ ≠ 0 := by
    rw [ae_iff]
    have hsub : {y : Fin (d + 1) → ℝ | ¬(y 0 ≠ 0 ∧ y ⟨1, by omega⟩ ≠ 0)} ⊆
        {y | y 0 = 0} ∪ {y | y ⟨1, by omega⟩ = 0} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_and, not_not, Set.mem_union] at hy ⊢
      tauto
    refine measure_mono_null hsub ?_
    rw [measure_union_null (hnull 0) (hnull ⟨1, by omega⟩)]
  have hcone_r : (stdNormalPi (d + 1)).real {y | r < |sphereProj y ⟨0, by omega⟩|} =
      (stdNormalPi (d + 1)).real (coneSet d (Real.arccos r)) := by
    refine measureReal_congr ?_
    filter_upwards [hae0] with y ⟨hy0, hy1⟩
    change (r < |sphereProj y ⟨0, by omega⟩|) = (y ∈ coneSet d (Real.arccos r))
    apply propext
    have hsum_pos : 0 < ∑ j : Fin d, y j.succ ^ 2 := by
      refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
      change 0 < y ⟨1, by omega⟩ ^ 2
      exact sq_pos_of_ne_zero hy1
    have hnorm_pos : 0 < Real.sqrt (∑ j : Fin (d + 1), y j ^ 2) := by
      rw [Real.sqrt_pos, Fin.sum_univ_succ]
      linarith [sq_pos_of_ne_zero hy0]
    have hsqrt_pos : 0 < Real.sqrt (∑ j : Fin d, y j.succ ^ 2) := Real.sqrt_pos.mpr hsum_pos
    have hy0_pos : 0 < |y 0| := abs_pos.mpr hy0
    have hcos : Real.cos (Real.arccos r) = r := Real.cos_arccos (by linarith) (by linarith)
    have hsin : Real.sin (Real.arccos r) = Real.sqrt (1 - r ^ 2) := Real.sin_arccos r
    simp only [coneSet, Set.mem_ofPred_eq, hy0_pos, hsqrt_pos, hcos, hsin, true_and, sphereProj,
      euclidNorm]
    change r < |y 0 / Real.sqrt (∑ j : Fin (d + 1), y j ^ 2)| ↔ _
    rw [abs_div, abs_of_pos hnorm_pos, lt_div_iff₀ hnorm_pos]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hLHS : (r * Real.sqrt (∑ j : Fin (d + 1), y j ^ 2)) ^ 2 =
        r ^ 2 * (y 0 ^ 2 + ∑ j : Fin d, y j.succ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_succ]
    have hLHS2 : (r * Real.sqrt (∑ j : Fin d, y j.succ ^ 2)) ^ 2 = r ^ 2 * ∑ j : Fin d, y j.succ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsum_pos.le]
    have hRHS2 : (Real.sqrt (1 - r ^ 2) * |y 0|) ^ 2 = (1 - r ^ 2) * y 0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1r2.le, sq_abs]
    constructor
    · intro h
      have hsq : (r * Real.sqrt (∑ j : Fin (d + 1), y j ^ 2)) ^ 2 < |y 0| ^ 2 :=
        sq_lt_sq' (by linarith [mul_nonneg hr0.le hnorm_pos.le]) h
      rw [hLHS, sq_abs] at hsq
      have hsq2 : (r * Real.sqrt (∑ j : Fin d, y j.succ ^ 2)) ^ 2 < (Real.sqrt (1 - r ^ 2) * |y 0|) ^ 2 := by
        rw [hLHS2, hRHS2]
        linarith
      exact (sq_lt_sq₀ (mul_nonneg hr0.le hsqrt_pos.le) (mul_nonneg (Real.sqrt_nonneg _) hy0_pos.le)).mp hsq2
    · intro h
      have hsq2 : (r * Real.sqrt (∑ j : Fin d, y j.succ ^ 2)) ^ 2 < (Real.sqrt (1 - r ^ 2) * |y 0|) ^ 2 :=
        sq_lt_sq' (by linarith [mul_nonneg hr0.le hsqrt_pos.le]) h
      rw [hLHS2, hRHS2] at hsq2
      have hsq : (r * Real.sqrt (∑ j : Fin (d + 1), y j ^ 2)) ^ 2 < |y 0| ^ 2 := by
        rw [hLHS, sq_abs]
        linarith
      exact (sq_lt_sq₀ (mul_nonneg hr0.le hnorm_pos.le) hy0_pos.le).mp hsq
  have hcone_pi : (1 : ℝ) = (stdNormalPi (d + 1)).real (coneSet d (Real.pi / 2)) := by
    have huniv : (stdNormalPi (d + 1)).real (coneSet d (Real.pi / 2)) =
        (stdNormalPi (d + 1)).real Set.univ := by
      refine measureReal_congr ?_
      filter_upwards [hae0] with y ⟨hy0, hy1⟩
      change (y ∈ coneSet d (Real.pi / 2)) = (y ∈ Set.univ)
      apply propext
      have hsum_pos : 0 < ∑ j : Fin d, y j.succ ^ 2 := by
        refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨⟨0, hd⟩, Finset.mem_univ _, ?_⟩
        change 0 < y ⟨1, by omega⟩ ^ 2
        exact sq_pos_of_ne_zero hy1
      simp only [coneSet, Set.mem_ofPred_eq, Set.mem_univ, Real.cos_pi_div_two, zero_mul,
        Real.sin_pi_div_two, one_mul, abs_pos.mpr hy0, Real.sqrt_pos.mpr hsum_pos, and_self]
    have hprob : IsProbabilityMeasure (stdNormalPi (d + 1)) := by unfold stdNormalPi; infer_instance
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
  have hα0 : 0 < Real.arccos r := Real.arccos_pos.mpr hr1
  have hαpi : Real.arccos r ≤ Real.pi / 2 := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_nonneg.mpr hr0.le]
  have heq_r := cone_integral_eq hd hα0 hαpi
  have heq_pi := cone_integral_eq hd Real.pi_div_two_pos le_rfl
  rw [hcone_r, heq_r]
  rw [← hcone_pi] at heq_pi
  have hC : 2 * (√(2 * π))⁻¹ ^ (d + 1) * (d : ℝ) *
      (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
      ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ d * rexp (-ρ ^ 2 / 2) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at heq_pi
    linarith
  have hdenom : ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (d - 1) ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at heq_pi
    linarith
  calc (2 * (√(2 * π))⁻¹ ^ (d + 1) * (d : ℝ) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ d * rexp (-ρ ^ 2 / 2)) *
        ∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (d - 1)
      = ((2 * (√(2 * π))⁻¹ ^ (d + 1) * (d : ℝ) *
          (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) *
          ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ d * rexp (-ρ ^ 2 / 2)) *
          ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (d - 1)) *
          ((∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (d - 1)) /
            (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (d - 1))) := by
          field_simp
    _ = 1 * ((∫ θ in (0 : ℝ)..Real.arccos r, Real.sin θ ^ (d - 1)) /
          (∫ θ in (0 : ℝ)..Real.pi / 2, Real.sin θ ^ (d - 1))) := by rw [← heq_pi]
    _ = _ := one_mul _

private lemma gaussian_exp_sq_integral {a : ℝ} (ha : a < 1 / 2) :
    Integrable (fun x : ℝ => rexp (a * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x : ℝ, rexp (a * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * a))⁻¹ := by
  have hpos : 0 < 1 / 2 - a := by linarith
  have hfn : ∀ x : ℝ, gaussianPDFReal 0 1 x • rexp (a * x ^ 2) =
      (Real.sqrt (2 * π))⁻¹ * rexp (-(1 / 2 - a) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · push_cast; ring
  have hint : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x • rexp (a * x ^ 2)) := by
    simp_rw [hfn]
    exact (integrable_exp_neg_mul_sq hpos).const_mul _
  refine ⟨?_, ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul']
    · refine hint.congr (ae_of_all _ fun y => ?_)
      simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y)]
    · exact measurable_gaussianPDF 0 1
    · exact ae_of_all _ fun _ => gaussianPDF_lt_top
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [hfn]
    rw [integral_const_mul, integral_gaussian]
    have hpi : 0 < π := Real.pi_pos
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    have hsq : (2 * π)⁻¹ * (π / (1 / 2 - a)) = (1 - 2 * a)⁻¹ := by
      have hne : (1 / 2 - a) ≠ 0 := hpos.ne'
      field_simp
    rw [hsq, Real.sqrt_inv]

private lemma chernoff_bound {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr1 : 1 / Real.sqrt n < r) (hr2 : r < 1) :
    (stdNormalPi n).real {y | r ≤ infNorm (sphereProj y)} ≤
      (n : ℝ) * (r * Real.sqrt n *
        ((1 - r ^ 2) / (1 - 1 / (n : ℝ))) ^ (((n : ℝ) - 1) / 2)) := by
  have hn0 : 0 < n := by omega
  have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr1.le
  have hsub : {y : Fin n → ℝ | r ≤ infNorm (sphereProj y)} ⊆
      ⋃ i : Fin n, {y : Fin n → ℝ | r ≤ |sphereProj y i|} := by
    intro y hy
    rw [Set.mem_ofPred_eq, infNorm] at hy
    have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => |sphereProj y i|)
    exact Set.mem_iUnion.mpr ⟨i, by simpa [hi] using hy⟩
  have hm : ∀ i : Fin n, MeasurableSet {y : Fin n → ℝ | r ≤ |sphereProj y i|} := fun i => by
    have : Measurable (fun y : Fin n → ℝ => |sphereProj y i|) := by unfold sphereProj euclidNorm; fun_prop
    exact measurableSet_Ici.preimage this
  have hprob : IsProbabilityMeasure (stdNormalPi n) := by unfold stdNormalPi; infer_instance
  have hunion_le : (stdNormalPi n).real {y | r ≤ infNorm (sphereProj y)} ≤
      (n : ℝ) * (stdNormalPi n).real {y | r ≤ |sphereProj y ⟨0, hn0⟩|} := by
    calc (stdNormalPi n).real {y | r ≤ infNorm (sphereProj y)}
        ≤ (stdNormalPi n).real (⋃ i : Fin n, {y : Fin n → ℝ | r ≤ |sphereProj y i|}) :=
          measureReal_mono hsub
      _ ≤ ∑ i : Fin n, (stdNormalPi n).real {y : Fin n → ℝ | r ≤ |sphereProj y i|} := by
          rw [measureReal_def]
          have hfin : (∑ i : Fin n, stdNormalPi n {y | r ≤ |sphereProj y i|}) ≠ ⊤ :=
            (ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top _ _).ne
          exact (ENNReal.toReal_mono hfin ((measure_iUnion_le _).trans_eq (tsum_fintype _))).trans_eq
            (ENNReal.toReal_sum fun _ _ => measure_ne_top _ _)
      _ = (n : ℝ) * (stdNormalPi n).real {y | r ≤ |sphereProj y ⟨0, hn0⟩|} := by
          have hsym : ∀ i : Fin n, (stdNormalPi n).real {y | r ≤ |sphereProj y i|} =
              (stdNormalPi n).real {y | r ≤ |sphereProj y ⟨0, hn0⟩|} :=
            fun i => measureReal_swap_coord i ⟨0, hn0⟩ (r ≤ ·) measurableSet_Ici
          simp_rw [hsym, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine hunion_le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  have hnr2 : 1 < (n : ℝ) * r ^ 2 := by
    have hns : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
    have h1 : 1 < r * Real.sqrt n := (div_lt_iff₀ hns).mp hr1
    have hsq : 1 ^ 2 < (r * Real.sqrt n) ^ 2 := sq_lt_sq' (by linarith) h1
    rw [one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  let t : ℝ := ((n : ℝ) * r ^ 2 - 1) / (2 * (n : ℝ) * r ^ 2 * (1 - r ^ 2))
  have htpos : 0 < t := by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  let a0 : ℝ := t * (1 - r ^ 2)
  let a1 : ℝ := -(t * r ^ 2)
  have ha0 : a0 < 1 / 2 := by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hnr_pos : 0 < (n : ℝ) * r ^ 2 := by positivity
    have hval : a0 = ((n : ℝ) * r ^ 2 - 1) / (2 * ((n : ℝ) * r ^ 2)) := by
      dsimp only [a0, t]
      field_simp
    rw [hval, div_lt_iff₀ (by positivity)]
    linarith
  have ha1 : a1 < 1 / 2 := by
    have : a1 ≤ 0 := neg_nonpos.mpr (mul_nonneg htpos.le (sq_nonneg r))
    linarith
  obtain ⟨hi0, he0⟩ := gaussian_exp_sq_integral ha0
  obtain ⟨hi1, he1⟩ := gaussian_exp_sq_integral ha1
  let g : Fin n → ℝ → ℝ := fun k x => rexp ((if k = ⟨0, hn0⟩ then a0 else a1) * x ^ 2)
  have hg_int : ∀ k : Fin n, Integrable (g k) (gaussianReal 0 1) := by
    intro k
    dsimp only [g]
    split_ifs <;> assumption
  have hprod_int : Integrable (fun y : Fin n → ℝ => ∏ k : Fin n, g k (y k)) (stdNormalPi n) := by
    unfold stdNormalPi
    exact Integrable.fintype_prod hg_int
  have hmarkov : (stdNormalPi n).real {y | r ≤ |sphereProj y ⟨0, hn0⟩|} ≤
      ∫ y : Fin n → ℝ, ∏ k : Fin n, g k (y k) ∂(stdNormalPi n) := by
    have h0ae : ∀ᵐ y ∂(stdNormalPi n), y ≠ 0 := by
      rw [ae_iff]
      convert stdNormalPi_singleton_zero hn0 using 2
      ext y; simp
    have hind : (stdNormalPi n).real {y | r ≤ |sphereProj y ⟨0, hn0⟩|} =
        ∫ y : Fin n → ℝ,
          ({y : Fin n → ℝ | r ≤ |sphereProj y ⟨0, hn0⟩|}).indicator (fun _ => (1 : ℝ)) y ∂(stdNormalPi n) := by
      rw [integral_indicator (hm ⟨0, hn0⟩)]
      simp [measureReal_def]
    rw [hind]
    refine integral_mono_ae ?_ hprod_int ?_
    · exact (integrable_const (1 : ℝ)).indicator (hm ⟨0, hn0⟩)
    · filter_upwards [h0ae] with y hy
      by_cases hmem : r ≤ |sphereProj y ⟨0, hn0⟩|
      · rw [Set.indicator_of_mem (show y ∈ {y | r ≤ |sphereProj y ⟨0, hn0⟩|} from hmem)]
        have hpos : 0 < euclidNorm y := euclidNorm_pos_of_ne_zero hy
        have hsum : ∑ j, y j ^ 2 = euclidNorm y ^ 2 := by
          rw [euclidNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hsq : r ^ 2 * ∑ j, y j ^ 2 ≤ y ⟨0, hn0⟩ ^ 2 := by
          rw [hsum, ← sq_abs (y ⟨0, hn0⟩), ← mul_pow]
          have hle : r * euclidNorm y ≤ |y ⟨0, hn0⟩| := by
            rwa [sphereProj, abs_div, abs_of_pos hpos, le_div_iff₀ hpos] at hmem
          exact sq_le_sq' (by linarith [mul_nonneg hrpos.le hpos.le]) hle
        have hsplit : ∑ j : Fin n, y j ^ 2 =
            y ⟨0, hn0⟩ ^ 2 + ∑ j ∈ Finset.univ.erase ⟨0, hn0⟩, y j ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn0⟩)]
        have hexp_nonneg : 0 ≤ ∑ k : Fin n, (if k = ⟨0, hn0⟩ then a0 else a1) * y k ^ 2 := by
          have h1 : ∑ k : Fin n, (if k = ⟨0, hn0⟩ then a0 else a1) * y k ^ 2 =
              a0 * y ⟨0, hn0⟩ ^ 2 + a1 * ∑ j ∈ Finset.univ.erase ⟨0, hn0⟩, y j ^ 2 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn0⟩)]
            simp only [ite_true]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j ≠ ⟨0, hn0⟩ := (Finset.mem_erase.mp hj).1
            simp [hne]
          rw [h1]
          dsimp only [a0, a1]
          have hdiff : t * (1 - r ^ 2) * y ⟨0, hn0⟩ ^ 2 +
              -(t * r ^ 2) * ∑ j ∈ Finset.univ.erase ⟨0, hn0⟩, y j ^ 2 =
              t * (y ⟨0, hn0⟩ ^ 2 - r ^ 2 * ∑ j : Fin n, y j ^ 2) := by
            rw [hsplit]; ring
          rw [hdiff]
          exact mul_nonneg htpos.le (sub_nonneg.mpr hsq)
        calc (1 : ℝ) ≤ rexp (∑ k : Fin n, (if k = ⟨0, hn0⟩ then a0 else a1) * y k ^ 2) :=
              Real.one_le_exp hexp_nonneg
          _ = ∏ k : Fin n, g k (y k) := Real.exp_sum _ _
      · rw [Set.indicator_of_notMem (show y ∉ {y | r ≤ |sphereProj y ⟨0, hn0⟩|} from hmem)]
        exact Finset.prod_nonneg fun k _ => (Real.exp_pos _).le
  refine hmarkov.trans_eq ?_
  unfold stdNormalPi
  rw [integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hn0⟩)]
  have hfirst_val : ∫ x : ℝ, g ⟨0, hn0⟩ x ∂gaussianReal 0 1 = r * Real.sqrt n := by
    have : g ⟨0, hn0⟩ = fun x => rexp (a0 * x ^ 2) := by ext x; simp [g]
    rw [this, he0]
    have h12a : 1 - 2 * a0 = 1 / ((n : ℝ) * r ^ 2) := by
      dsimp only [a0, t]
      have h1r2 : (1 - r ^ 2) ≠ 0 := by nlinarith
      have hnr : (n : ℝ) * r ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [h12a, one_div, Real.sqrt_inv, inv_inv, Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq hrpos.le, mul_comm]
  have hrest_val : ∀ k ∈ Finset.univ.erase ⟨0, hn0⟩,
      ∫ x : ℝ, g k x ∂gaussianReal 0 1 = Real.sqrt ((1 - r ^ 2) / (1 - 1 / (n : ℝ))) := by
    intro k hk
    have hne : k ≠ ⟨0, hn0⟩ := (Finset.mem_erase.mp hk).1
    have : g k = fun x => rexp (a1 * x ^ 2) := by ext x; simp [g, hne]
    rw [this, he1]
    have h12a : 1 - 2 * a1 = (1 - 1 / (n : ℝ)) / (1 - r ^ 2) := by
      dsimp only [a1, t]
      have h1r2 : (1 - r ^ 2) ≠ 0 := by nlinarith
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hr_ne : r ≠ 0 := hrpos.ne'
      field_simp
      ring
    rw [h12a, ← Real.sqrt_inv, inv_div]
  rw [hfirst_val, Finset.prod_congr rfl hrest_val, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hratio_nonneg : 0 ≤ (1 - r ^ 2) / (1 - 1 / (n : ℝ)) := by
    have h1 : 0 < 1 - r ^ 2 := by nlinarith
    have h2 : (1 : ℝ) / n < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hn0)]
      exact_mod_cast (by omega : 1 < n)
    positivity
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hratio_nonneg]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_210881.main := by
  intro n hn
  refine ⟨fun y hy => sphereProj_bounds hn hy, fun r hr => cdf_le_inv_sqrt hn hr,
    fun r hr => cdf_ge_one hn hr, fun r hr i => ?_,
    fun hn2 r hr hrn => non_indep_contrast hn2 hr hrn,
    fun r hr => disjoint_high_r hn hr,
    fun hn2 r hr0 hr1 => polar_marginal_formula hn2 hr0 hr1,
    fun hn2 r hr1 hr2 => chernoff_bound hn2 hr1 hr2⟩
  exact ⟨coord_lt_eq_sq hn hr i, measureReal_swap_coord i ⟨0, hn⟩ (· < r) measurableSet_Iio⟩
