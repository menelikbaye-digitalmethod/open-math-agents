import OMAStatements.S_mo_444968

open MeasureTheory Filter Topology
open scoped ContDiff

section Proof

private noncomputable def bumpPhi : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def rho : ℝ → ℝ := bumpPhi.normed volume

private lemma rho_contDiff : ContDiff ℝ ∞ rho :=
  bumpPhi.contDiff_normed (n := ⊤)

private lemma rho_nonneg (t : ℝ) : 0 ≤ rho t := bumpPhi.nonneg_normed t

private lemma rho_int : ∫ t : ℝ, rho t = 1 := bumpPhi.integral_normed

private lemma rho_integrable : Integrable rho := bumpPhi.integrable_normed

private lemma rho_eq_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : rho t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support rho := hne
  unfold rho at hmem
  rw [bumpPhi.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  change |t| < 1 / 2 at hmem
  linarith

private noncomputable def cZero : ℝ := (∫ u : ℝ, bumpPhi u)⁻¹

private lemma cZero_pos : 0 < cZero := inv_pos.mpr bumpPhi.integral_pos

private lemma rho_eq_cZero {t : ℝ} (ht : |t| ≤ 1 / 4) : rho t = cZero := by
  rw [rho, bumpPhi.normed_def, div_eq_mul_inv]
  have hmem : t ∈ Metric.closedBall (0 : ℝ) bumpPhi.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact ht
  rw [bumpPhi.one_of_mem_closedBall hmem, one_mul]
  rfl

private noncomputable def cdfOf (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in Set.Iic t, g u

private lemma cdfOf_nonneg {g : ℝ → ℝ} (hg : ∀ u, 0 ≤ g u) (t : ℝ) : 0 ≤ cdfOf g t :=
  setIntegral_nonneg measurableSet_Iic fun u _ => hg u

private lemma rho_Iic_zero_pos : 0 < cdfOf rho 0 := by
  have hsub : Set.Icc (-1 / 4 : ℝ) 0 ⊆ Set.Iic (0 : ℝ) := fun u hu => hu.2
  have hle : ∫ u in Set.Icc (-1 / 4 : ℝ) 0, rho u ≤ cdfOf rho 0 :=
    setIntegral_mono_set rho_integrable.integrableOn
      (Eventually.of_forall rho_nonneg) (Eventually.of_forall hsub)
  have hcon : ∫ u in Set.Icc (-1 / 4 : ℝ) 0, rho u =
      ∫ _u in Set.Icc (-1 / 4 : ℝ) 0, cZero := by
    refine setIntegral_congr_fun measurableSet_Icc fun u hu => rho_eq_cZero ?_
    rw [abs_le]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [hcon, setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at hle
  have hpos : 0 < max (0 - (-1 / 4 : ℝ)) 0 * cZero := by
    have := cZero_pos
    positivity
  linarith

private lemma cdfOf_contDiff {g : ℝ → ℝ} (hg_smooth : ContDiff ℝ ∞ g)
    (hg_int : Integrable g) (a : ℝ) (ha : ∀ u ≤ a, g u = 0) :
    ContDiff ℝ ∞ (cdfOf g) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (cdfOf g) (g t) t := by
    intro t
    let a₀ : ℝ := min (t - 1) a
    have ha₀_lt : a₀ < t := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ha₀_le : a₀ ≤ a := min_le_right _ _
    have hIic0 : ∫ u in Set.Iic a₀, g u = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => ha u (hu.trans ha₀_le)
    have heq : ∀ s ∈ Set.Ioi a₀, cdfOf g s = ∫ u in a₀..s, g u := by
      intro s hs
      have hsplit : Set.Iic s = Set.Iic a₀ ∪ Set.Ioc a₀ s := by
        ext u
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hus
          rcases le_or_gt u a₀ with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hus⟩
        · rintro (h | ⟨_, h⟩)
          · exact h.trans (le_of_lt hs)
          · exact h
      rw [cdfOf, hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hg_int.integrableOn hg_int.integrableOn, hIic0, zero_add,
        intervalIntegral.integral_of_le (le_of_lt hs)]
    have hIntDeriv : HasDerivAt (fun s => ∫ u in a₀..s, g u) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
        (hg_smooth.continuous.stronglyMeasurableAtFilter _ _) hg_smooth.continuous.continuousAt
    exact hIntDeriv.congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds ha₀_lt) heq)
  have hdif : Differentiable ℝ (cdfOf g) := fun t => (hderiv t).differentiableAt
  have hder : deriv (cdfOf g) = g := funext fun t => (hderiv t).deriv
  exact contDiff_infty_iff_deriv.mpr ⟨hdif, by rw [hder]; exact hg_smooth⟩

private noncomputable def densityMeas (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun u => ENNReal.ofReal (g u))

private lemma densityMeas_isProb {g : ℝ → ℝ} (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : Integrable g) (hg_one : ∫ u, g u = 1) :
    IsProbabilityMeasure (densityMeas g) := by
  refine ⟨?_⟩
  rw [densityMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg), hg_one,
    ENNReal.ofReal_one]

private lemma densityMeas_Iic_toReal {g : ℝ → ℝ} (hg_nonneg : ∀ u, 0 ≤ g u)
    (hg_int : Integrable g) (t : ℝ) :
    (densityMeas g (Set.Iic t)).toReal = cdfOf g t := by
  rw [densityMeas, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (Eventually.of_forall hg_nonneg)]
  exact ENNReal.toReal_ofReal (cdfOf_nonneg hg_nonneg t)

private noncomputable def rhoN (n : ℕ) (t : ℝ) : ℝ := (2 : ℝ) ^ n * rho ((2 : ℝ) ^ n * t)

private lemma rhoN_contDiff (n : ℕ) : ContDiff ℝ ∞ (rhoN n) :=
  contDiff_const.mul (rho_contDiff.comp (contDiff_const.mul contDiff_id))

private lemma rhoN_nonneg (n : ℕ) (t : ℝ) : 0 ≤ rhoN n t :=
  mul_nonneg (by positivity) (rho_nonneg _)

private lemma rhoN_eq_zero_of_abs_ge (n : ℕ) {t : ℝ} (ht : 1 ≤ |t|) : rhoN n t = 0 := by
  unfold rhoN
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have habs : 1 / 2 ≤ |(2 : ℝ) ^ n * t| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith
  rw [rho_eq_zero_of_abs_ge habs, mul_zero]

private lemma rhoN_integrable (n : ℕ) : Integrable (rhoN n) :=
  (rho_integrable.comp_mul_left' (by positivity : (2 : ℝ) ^ n ≠ 0)).const_mul _

private lemma rhoN_integral (n : ℕ) : ∫ t : ℝ, rhoN n t = 1 := by
  have hsupp : Function.support (rhoN n) ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro t ht
    rw [Set.mem_Ioc]
    by_contra hnot
    apply ht
    apply rhoN_eq_zero_of_abs_ge n
    rw [not_and_or, not_lt, not_le] at hnot
    rw [le_abs]
    rcases hnot with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  have h1 : ∫ t : ℝ, rhoN n t = ∫ t in Set.Ioc (-1 : ℝ) 1, rhoN n t :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      Function.notMem_support.mp fun h => ht (hsupp h)).symm
  rw [h1, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h2 : ∫ t in (-1 : ℝ)..1, rhoN n t =
      (2 : ℝ) ^ n * ∫ t in (-1 : ℝ)..1, rho ((2 : ℝ) ^ n * t) := by
    simp only [rhoN, intervalIntegral.integral_const_mul]
  rw [h2, intervalIntegral.integral_comp_mul_left rho (by positivity : (2 : ℝ) ^ n ≠ 0)]
  rw [smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  rw [intervalIntegral.integral_of_le (by linarith), mul_neg_one, mul_one]
  have hsub : Function.support rho ⊆ Set.Ioc (-(2 : ℝ) ^ n) ((2 : ℝ) ^ n) := by
    intro u hu
    rw [Set.mem_Ioc]
    by_contra hnot
    apply hu
    apply rho_eq_zero_of_abs_ge
    rw [not_and_or, not_lt, not_le] at hnot
    rw [le_abs]
    rcases hnot with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu =>
    Function.notMem_support.mp fun h => hu (hsub h), rho_int]

private noncomputable def etaN (n : ℕ) (t : ℝ) : ℝ := rho (t - (n + 1 : ℝ))

private lemma etaN_contDiff (n : ℕ) : ContDiff ℝ ∞ (etaN n) :=
  rho_contDiff.comp (contDiff_id.sub contDiff_const)

private lemma etaN_nonneg (n : ℕ) (t : ℝ) : 0 ≤ etaN n t := rho_nonneg _

private lemma etaN_eq_zero_of_le (n : ℕ) {t : ℝ} (ht : t ≤ (n : ℝ)) : etaN n t = 0 := by
  apply rho_eq_zero_of_abs_ge
  rw [le_abs]
  exact Or.inr (by linarith)

private lemma etaN_integrable (n : ℕ) : Integrable (etaN n) :=
  rho_integrable.comp_sub_right (n + 1 : ℝ)

private lemma etaN_integral (n : ℕ) : ∫ t : ℝ, etaN n t = 1 := by
  unfold etaN
  rw [MeasureTheory.integral_sub_right_eq_self rho (n + 1 : ℝ), rho_int]

private lemma cdfOf_etaN_eq_zero {n N : ℕ} (hn : N ≤ n) {t : ℝ} (ht : t < (N : ℝ)) :
    cdfOf (etaN n) t = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u hu
  apply etaN_eq_zero_of_le n
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith [hu.out]

private noncomputable def coordMeas (k d : ℕ) (n : ℕ) (i : Fin d) : Measure ℝ :=
  if (i : ℕ) = 0 then densityMeas (rhoN n)
  else if (i : ℕ) = k then densityMeas (etaN n)
  else densityMeas rho

private lemma coordMeas_isProb (k d n : ℕ) (i : Fin d) :
    IsProbabilityMeasure (coordMeas k d n i) := by
  unfold coordMeas
  split_ifs
  · exact densityMeas_isProb (rhoN_nonneg n) (rhoN_integrable n) (rhoN_integral n)
  · exact densityMeas_isProb (etaN_nonneg n) (etaN_integrable n) (etaN_integral n)
  · exact densityMeas_isProb rho_nonneg rho_integrable rho_int

private noncomputable def muN (k d n : ℕ) : Measure (Fin d → ℝ) :=
  let _ : ∀ i, IsProbabilityMeasure (coordMeas k d n i) := coordMeas_isProb k d n
  Measure.pi (coordMeas k d n)

private lemma muN_isProb (k d n : ℕ) : IsProbabilityMeasure (muN k d n) := by
  let _ : ∀ i, IsProbabilityMeasure (coordMeas k d n i) := coordMeas_isProb k d n
  exact Measure.pi.instIsProbabilityMeasure _

private noncomputable def mu (k d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • muN k d n)

private lemma mu_isProb (k d : ℕ) : IsProbabilityMeasure (mu k d) := by
  refine ⟨?_⟩
  rw [mu, Measure.sum_apply _ MeasurableSet.univ]
  have h1 : ∀ n : ℕ, (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • muN k d n) Set.univ =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    intro n
    have _ := muN_isProb k d n
    simp [measure_univ]
  simp_rw [h1]
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_two).comp_injective Nat.succ_injective
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
  have hval : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    have h0 := summable_geometric_two.tsum_eq_zero_add
    rw [tsum_geometric_two] at h0
    simp only [pow_zero] at h0
    linarith
  rw [hval, ENNReal.ofReal_one]

private noncomputable def coordCdf (k d n : ℕ) (i : Fin d) (t : ℝ) : ℝ :=
  if (i : ℕ) = 0 then cdfOf (rhoN n) t
  else if (i : ℕ) = k then cdfOf (etaN n) t
  else cdfOf rho t

private lemma coordCdf_contDiff (k d n : ℕ) (i : Fin d) : ContDiff ℝ ∞ (coordCdf k d n i) := by
  unfold coordCdf
  split_ifs
  · exact cdfOf_contDiff (rhoN_contDiff n) (rhoN_integrable n) (-1)
      fun u hu => rhoN_eq_zero_of_abs_ge n (by rw [le_abs]; exact Or.inr (by linarith))
  · exact cdfOf_contDiff (etaN_contDiff n) (etaN_integrable n) n
      fun u hu => etaN_eq_zero_of_le n hu
  · exact cdfOf_contDiff rho_contDiff rho_integrable (-1 / 2)
      fun u hu => rho_eq_zero_of_abs_ge (by rw [le_abs]; exact Or.inr (by linarith))

private lemma coordCdf_nonneg (k d n : ℕ) (i : Fin d) (t : ℝ) : 0 ≤ coordCdf k d n i t := by
  unfold coordCdf
  split_ifs
  · exact cdfOf_nonneg (rhoN_nonneg n) t
  · exact cdfOf_nonneg (etaN_nonneg n) t
  · exact cdfOf_nonneg rho_nonneg t

private lemma coordCdf_le_one (k d n : ℕ) (i : Fin d) (t : ℝ) : coordCdf k d n i t ≤ 1 := by
  have hle : ∀ {g : ℝ → ℝ}, (∀ u, 0 ≤ g u) → Integrable g → ∫ u, g u = 1 → cdfOf g t ≤ 1 := by
    intro g hg0 hgint hg1
    calc cdfOf g t ≤ ∫ u, g u := setIntegral_le_integral hgint (Eventually.of_forall hg0)
      _ = 1 := hg1
  unfold coordCdf
  split_ifs
  · exact hle (rhoN_nonneg n) (rhoN_integrable n) (rhoN_integral n)
  · exact hle (etaN_nonneg n) (etaN_integrable n) (etaN_integral n)
  · exact hle rho_nonneg rho_integrable rho_int

private lemma coordMeas_Iic_toReal (k d n : ℕ) (i : Fin d) (t : ℝ) :
    (coordMeas k d n i (Set.Iic t)).toReal = coordCdf k d n i t := by
  unfold coordMeas coordCdf
  split_ifs
  · exact densityMeas_Iic_toReal (rhoN_nonneg n) (rhoN_integrable n) t
  · exact densityMeas_Iic_toReal (etaN_nonneg n) (etaN_integrable n) t
  · exact densityMeas_Iic_toReal rho_nonneg rho_integrable t

private lemma fx_formula (k d : ℕ) (x : Fin d → ℝ) :
    (mu k d {z | ∀ i, z i ≤ x i}).toReal =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * ∏ i : Fin d, coordCdf k d n i (x i) := by
  have hset : {z : Fin d → ℝ | ∀ i, z i ≤ x i} = Set.univ.pi (fun i => Set.Iic (x i)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Iic, true_implies]
  rw [hset, mu, Measure.sum_apply_of_countable]
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • muN k d n) (Set.univ.pi fun i => Set.Iic (x i)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * ∏ i : Fin d, coordCdf k d n i (x i)) := by
    intro n
    let _ : ∀ i, IsProbabilityMeasure (coordMeas k d n i) := coordMeas_isProb k d n
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, muN, Measure.pi_pi]
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => coordCdf_nonneg k d n i (x i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← coordMeas_Iic_toReal k d n i (x i)]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ∏ i : Fin d, coordCdf k d n i (x i)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => coordCdf_nonneg k d n i (x i))) (fun n => ?_)
      ((summable_geometric_two).comp_injective Nat.succ_injective)
    have hprod_le : ∏ i : Fin d, coordCdf k d n i (x i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => coordCdf_nonneg k d n i (x i))
        (fun i _ => coordCdf_le_one k d n i (x i))
    exact mul_le_of_le_one_right (by positivity) hprod_le
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => coordCdf_nonneg k d n i (x i)))
    hsum, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => coordCdf_nonneg k d n i (x i)))]

private lemma fy_single_formula {k d : ℕ} [NeZero k] (hk1 : 1 ≤ k) (hkd : k < d) (t : ℝ) :
    (mu k d {z : Fin d → ℝ | ∀ j : Fin k, z (Fin.castLT j (lt_trans j.isLt hkd)) ≤
      (Pi.single (M := fun _ => ℝ) 0 t) j}).toReal =
      (cdfOf rho 0) ^ (k - 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) t := by
  let y : Fin k → ℝ := Pi.single 0 t
  let s : Fin d → Set ℝ := fun i =>
    if h : (i : ℕ) < k then Set.Iic (y ⟨i, h⟩) else Set.univ
  have hset : {z : Fin d → ℝ | ∀ j : Fin k, z (Fin.castLT j (lt_trans j.isLt hkd)) ≤ y j} =
      Set.univ.pi s := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, s]
    constructor
    · intro h i
      split_ifs with hik
      · exact h ⟨i, hik⟩
      · trivial
    · intro h j
      have hj := h (Fin.castLT j (lt_trans j.isLt hkd))
      simpa [j.isLt] using hj
  rw [hset, mu, Measure.sum_apply_of_countable]
  have hmeas_eq : ∀ n (i : Fin d) (r : ℝ),
      coordMeas k d n i (Set.Iic r) = ENNReal.ofReal (coordCdf k d n i r) := by
    intro n i r
    have := coordMeas_isProb k d n i
    rw [← coordMeas_Iic_toReal k d n i r]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  let f : ℕ → Fin d → ℝ := fun n i =>
    if _ : (i : ℕ) < k then
      if (i : ℕ) = 0 then cdfOf (rhoN n) t else cdfOf rho 0
    else 1
  have hprod_eq : ∀ n : ℕ,
      ∏ i : Fin d, coordMeas k d n i (s i) =
      ENNReal.ofReal ((cdfOf rho 0) ^ (k - 1) * cdfOf (rhoN n) t) := by
    intro n
    let _ : ∀ i, IsProbabilityMeasure (coordMeas k d n i) := coordMeas_isProb k d n
    have hf_eq : ∀ i : Fin d, coordMeas k d n i (s i) = ENNReal.ofReal (f n i) := by
      intro i
      dsimp only [s, f]
      by_cases hik : (i : ℕ) < k
      · rw [dif_pos hik, dif_pos hik]
        by_cases hi0 : (i : ℕ) = 0
        · rw [if_pos hi0]
          have hpi : y ⟨i, hik⟩ = t := by
            dsimp [y]
            have h0eq : (⟨i, hik⟩ : Fin k) = 0 := Fin.ext hi0
            rw [h0eq, Pi.single_eq_same]
          rw [hpi, hmeas_eq n i t, coordCdf, if_pos hi0]
        · rw [if_neg hi0]
          have hpi : y ⟨i, hik⟩ = 0 := by
            dsimp [y]
            have hne : (⟨i, hik⟩ : Fin k) ≠ 0 := fun h => hi0 (congrArg (Fin.val : Fin k → ℕ) h)
            exact Pi.single_eq_of_ne (M := fun _ => ℝ) hne t
          have hnek : (i : ℕ) ≠ k := hik.ne
          rw [hpi, hmeas_eq n i 0, coordCdf, if_neg hi0, if_neg hnek]
      · rw [dif_neg hik, dif_neg hik, measure_univ, ENNReal.ofReal_one]
    simp_rw [hf_eq]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      dsimp only [f]
      split_ifs
      · exact cdfOf_nonneg (rhoN_nonneg n) t
      · exact cdfOf_nonneg rho_nonneg 0
      · exact zero_le_one)]
    congr 1
    let i0 : Fin d := ⟨0, lt_trans hk1 hkd⟩
    rw [← Finset.mul_prod_erase Finset.univ (f n) (Finset.mem_univ i0)]
    have hf0 : f n i0 = cdfOf (rhoN n) t := by
      dsimp only [f, i0]
      rw [dif_pos (by omega : 0 < k), if_pos rfl]
    rw [hf0, mul_comm]
    congr 1
    have h1 : ∀ i ∈ Finset.univ.erase i0,
        f n i = if (i : ℕ) < k ∧ (i : ℕ) ≠ 0 then cdfOf rho 0 else 1 := by
      intro i hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      dsimp only [f]
      by_cases hik : (i : ℕ) < k
      · rw [dif_pos hik, if_neg hi0, if_pos ⟨hik, hi0⟩]
      · rw [dif_neg hik, if_neg (fun h => hik h.1)]
    rw [Finset.prod_congr rfl h1, ← Finset.prod_filter]
    have hfilt : (Finset.univ.erase i0).filter (fun i : Fin d => (i : ℕ) < k ∧ (i : ℕ) ≠ 0) =
        Finset.univ.filter (fun i : Fin d => (i : ℕ) < k ∧ (i : ℕ) ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, i0, true_and, ne_eq,
        and_iff_right_iff_imp]
      rintro ⟨_, hi0⟩
      exact ⟨fun h => hi0 (congrArg Fin.val h), trivial⟩
    rw [hfilt, Finset.prod_const]
    congr 1
    calc (Finset.univ.filter (fun i : Fin d => (i : ℕ) < k ∧ (i : ℕ) ≠ 0)).card
        = (Finset.Ico 1 k).card := by
          refine Finset.card_bij (fun i _ => (i : ℕ))
            (fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero h.2, h.1⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_trans (Finset.mem_Ico.mp hm).2 hkd⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨(Finset.mem_Ico.mp hm).2, Nat.ne_of_gt (Finset.mem_Ico.mp hm).1⟩⟩, rfl⟩)
      _ = k - 1 := Nat.card_Ico 1 k
  have hterm : ∀ n : ℕ,
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • muN k d n) (Set.univ.pi s) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * ((cdfOf rho 0) ^ (k - 1) * cdfOf (rhoN n) t)) := by
    intro n
    let _ : ∀ i, IsProbabilityMeasure (coordMeas k d n i) := coordMeas_isProb k d n
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, muN, Measure.pi_pi, hprod_eq n,
      ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm]
  have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * ((cdfOf rho 0) ^ (k - 1) * cdfOf (rhoN n) t)) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (cdfOf_nonneg rho_nonneg 0) _) (cdfOf_nonneg (rhoN_nonneg n) t)))
      (fun n => ?_) ((summable_geometric_two).comp_injective Nat.succ_injective)
    have h1 : cdfOf rho 0 ≤ 1 := by
      calc cdfOf rho 0 ≤ ∫ u, rho u := setIntegral_le_integral rho_integrable (Eventually.of_forall rho_nonneg)
        _ = 1 := rho_int
    have h2 : cdfOf (rhoN n) t ≤ 1 := by
      calc cdfOf (rhoN n) t ≤ ∫ u, rhoN n u := setIntegral_le_integral (rhoN_integrable n) (Eventually.of_forall (rhoN_nonneg n))
        _ = 1 := rhoN_integral n
    have hpow : (cdfOf rho 0) ^ (k - 1) ≤ 1 := pow_le_one₀ (cdfOf_nonneg rho_nonneg 0) h1
    have hmul : (cdfOf rho 0) ^ (k - 1) * cdfOf (rhoN n) t ≤ 1 :=
      mul_le_one₀ hpow (cdfOf_nonneg (rhoN_nonneg n) t) h2
    exact mul_le_of_le_one_right (by positivity) hmul
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (cdfOf_nonneg rho_nonneg 0) _) (cdfOf_nonneg (rhoN_nonneg n) t)))
    hsum, ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (cdfOf_nonneg rho_nonneg 0) _) (cdfOf_nonneg (rhoN_nonneg n) t)))]
  rw [← tsum_mul_left]
  congr 1
  ext n
  ring

private lemma cdfOf_rhoN_diff_ge {n m : ℕ} (hm : 2 ≤ m) (hn : n < m - 1) :
    cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0 =
      (2 : ℝ) ^ n * cZero * (2 : ℝ) ^ (-(m : ℤ)) := by
  have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
  have hsplit : Set.Iic ((2 : ℝ) ^ (-(m : ℤ))) = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 ((2 : ℝ) ^ (-(m : ℤ))) := by
    ext u
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      rcases le_or_gt u 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hu⟩
    · rintro (h | ⟨_, h⟩)
      · exact h.trans ht_pos.le
      · exact h
  rw [cdfOf, cdfOf, hsplit, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (rhoN_integrable n).integrableOn (rhoN_integrable n).integrableOn, add_sub_cancel_left]
  have hcon : ∫ u in Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(m : ℤ))), rhoN n u =
      ∫ _u in Set.Ioc (0 : ℝ) ((2 : ℝ) ^ (-(m : ℤ))), (2 : ℝ) ^ n * cZero := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    unfold rhoN
    congr 1
    apply rho_eq_cZero
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n),
      abs_of_pos hu.1]
    have hle1 : (2 : ℝ) ^ n * u ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(m : ℤ)) :=
      mul_le_mul_of_nonneg_left hu.2 (by positivity)
    have hpow : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num), sub_eq_add_neg]
    have hexp : (n : ℤ) - (m : ℤ) ≤ -2 := by omega
    have hle2 : (2 : ℝ) ^ ((n : ℤ) - (m : ℤ)) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    have hval : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    rw [hval] at hle2
    linarith
  rw [hcon, setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, sub_zero,
    max_eq_left ht_pos.le, mul_comm]

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_444968.main := by
  intro k d hk1 hkd
  have : NeZero k := ⟨by omega⟩
  let ΨL : (Fin d → ℝ) →L[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j => x (Fin.castLT j (lt_trans j.isLt hkd))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun j => continuous_apply _ }
  refine ⟨mu k d, mu_isProb k d, ΨL, ΨL.contDiff, ?_, ?_, ?_⟩
  · intro x y
    rw [ΨL.fderiv]
    refine ⟨fun i => if h : (i : ℕ) < k then y ⟨i, h⟩ else 0, ?_⟩
    ext j
    simp [ΨL, j.isLt]
  · rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨N, hN⟩ := exists_nat_gt (x₀ ⟨k, hkd⟩)
    let U : Set (Fin d → ℝ) := {x | x ⟨k, hkd⟩ < (N : ℝ)}
    have hU_open : IsOpen U := isOpen_lt (continuous_apply (⟨k, hkd⟩ : Fin d)) continuous_const
    have hx₀U : x₀ ∈ U := hN
    let G : (Fin d → ℝ) → ℝ :=
      fun x => ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ (n + 1) * ∏ i : Fin d, coordCdf k d n i (x i)
    have hG_smooth : ContDiff ℝ ∞ G := by
      refine ContDiff.sum fun n _ => contDiff_const.mul ?_
      have hprod_smooth : ∀ s : Finset (Fin d),
          ContDiff ℝ ∞ (fun x : Fin d → ℝ => ∏ i ∈ s, coordCdf k d n i (x i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [contDiff_const]
        | @insert a s has ih =>
          simp_rw [Finset.prod_insert has]
          exact ((coordCdf_contDiff k d n a).comp (contDiff_apply ℝ ℝ a)).mul ih
      exact hprod_smooth Finset.univ
    have hEq : Set.EqOn (fun x : Fin d → ℝ => (mu k d {z | ∀ i, z i ≤ x i}).toReal) G U := by
      intro x hx
      dsimp only
      rw [fx_formula]
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      let ik : Fin d := ⟨k, hkd⟩
      have h0 : coordCdf k d n ik (x ik) = 0 := by
        unfold coordCdf
        have hkne : k ≠ 0 := by omega
        simp only [ik, hkne, ↓reduceIte]
        exact cdfOf_etaN_eq_zero hn hx
      have hprod0 : ∏ i : Fin d, coordCdf k d n i (x i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ik) h0
      rw [hprod0, mul_zero]
    exact (hG_smooth.contDiffAt).congr_of_eventuallyEq
      (Eventually.mono (hU_open.mem_nhds hx₀U) hEq)
  · intro hdiff
    let e0 : Fin k → ℝ := Pi.single 0 1
    let FY : (Fin k → ℝ) → ℝ := fun y => (mu k d {z | ∀ j, ΨL z j ≤ y j}).toReal
    let L0 : ℝ →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e0
    let g : ℝ → ℝ := fun t => FY (L0 t)
    have hg_eq : ∀ t : ℝ, g t =
        (mu k d {z : Fin d → ℝ | ∀ j : Fin k, z (Fin.castLT j (lt_trans j.isLt hkd)) ≤
          (Pi.single (M := fun _ => ℝ) 0 t) j}).toReal := by
      intro t
      have hpt : L0 t = Pi.single (M := fun _ => ℝ) 0 t := by
        ext j
        change (t • e0) j = _
        by_cases hj : j = 0
        · subst hj
          rw [Pi.smul_apply, smul_eq_mul]
          dsimp [e0]
          rw [Pi.single_eq_same, mul_one, Pi.single_eq_same]
        · rw [Pi.smul_apply, smul_eq_mul]
          dsimp [e0]
          rw [Pi.single_eq_of_ne hj, mul_zero, (Pi.single_eq_of_ne (M := fun _ => ℝ) hj t).symm]
      change FY (L0 t) = _
      rw [hpt]
      rfl
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have h0 : L0 0 = 0 := map_zero L0
      change DifferentiableAt ℝ (FY ∘ L0) 0
      refine DifferentiableAt.comp 0 ?_ L0.differentiableAt
      rw [h0]
      exact hdiff
    have hg_formula : ∀ t : ℝ,
        g t = (cdfOf rho 0) ^ (k - 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) t :=
      fun t => (hg_eq t).trans (fy_single_formula hk1 hkd t)
    have hslope := hg_diff.hasDerivAt.tendsto_slope_zero
    have ht_tend : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(m : ℤ))) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m => ne_of_gt (by positivity)⟩
      have hpow : Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine hpow.congr fun m => ?_
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    have hcomp_tend := hslope.comp ht_tend
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hcomp_tend.eventually (gt_mem_nhds (lt_add_one (deriv g 0))))
    have hconst_pos : 0 < (cdfOf rho 0) ^ (k - 1) * (cZero / 2) :=
      mul_pos (pow_pos rho_Iic_zero_pos _) (half_pos cZero_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt ((deriv g 0 + 1) / ((cdfOf rho 0) ^ (k - 1) * (cZero / 2)))
    let m : ℕ := max (max M 2) (N + 2)
    have hmM : M ≤ m := (le_max_left M 2).trans (le_max_left _ _)
    have hm2 : 2 ≤ m := (le_max_right M 2).trans (le_max_left _ _)
    have hmN : (N : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : N + 2 ≤ m := le_max_right _ _
      exact_mod_cast (by omega : N < m - 1)
    have hlt := hM m hmM
    dsimp only [Function.comp_def, slope] at hlt
    rw [zero_add] at hlt
    have hsum1 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ)))) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (cdfOf_nonneg (rhoN_nonneg n) _))
        (fun n => ?_) ((summable_geometric_two).comp_injective Nat.succ_injective)
      have hle : cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) ≤ 1 := by
        calc cdfOf (rhoN n) _ ≤ ∫ u, rhoN n u := setIntegral_le_integral (rhoN_integrable n) (Eventually.of_forall (rhoN_nonneg n))
          _ = 1 := rhoN_integral n
      exact mul_le_of_le_one_right (by positivity) hle
    have hsum0 : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) 0) := by
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (cdfOf_nonneg (rhoN_nonneg n) _))
        (fun n => ?_) ((summable_geometric_two).comp_injective Nat.succ_injective)
      have hle : cdfOf (rhoN n) 0 ≤ 1 := by
        calc cdfOf (rhoN n) 0 ≤ ∫ u, rhoN n u := setIntegral_le_integral (rhoN_integrable n) (Eventually.of_forall (rhoN_nonneg n))
          _ = 1 := rhoN_integral n
      exact mul_le_of_le_one_right (by positivity) hle
    have hdiff_g : g ((2 : ℝ) ^ (-(m : ℤ))) - g 0 =
        (cdfOf rho 0) ^ (k - 1) *
          ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0) := by
      rw [hg_formula, hg_formula, ← mul_sub, ← hsum1.tsum_sub hsum0]
      congr 2
      ext n
      ring
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (n + 1) *
        (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0) := by
      intro n
      refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact setIntegral_mono_set (rhoN_integrable n).integrableOn
        (Eventually.of_forall (rhoN_nonneg n))
        (Eventually.of_forall (Set.Iic_subset_Iic.mpr (by positivity)))
    have htsum_ge : (cZero / 2) * (2 : ℝ) ^ (-(m : ℤ)) * ((m - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
          (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0) := by
      have hfin_le := (hsum1.sub hsum0).congr (fun n => by ring : ∀ n,
        (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) -
        (1 / 2 : ℝ) ^ (n + 1) * cdfOf (rhoN n) 0 =
        (1 / 2 : ℝ) ^ (n + 1) * (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0))
      have hsum_range := hfin_le.sum_le_tsum (Finset.range (m - 1)) (fun n _ => hterm_nonneg n)
      refine le_trans ?_ hsum_range
      have hcon : ∑ n ∈ Finset.range (m - 1), (1 / 2 : ℝ) ^ (n + 1) *
            (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0) =
          ∑ _n ∈ Finset.range (m - 1), (cZero / 2) * (2 : ℝ) ^ (-(m : ℤ)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [cdfOf_rhoN_diff_ge hm2 hn]
        have hpow : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n = 1 / 2 := by
          rw [pow_succ, one_div, inv_pow, mul_comm ((2 ^ n)⁻¹) (2⁻¹), mul_assoc,
            inv_mul_cancel₀ (by positivity), mul_one]
        calc (1 / 2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ n * cZero * (2 : ℝ) ^ (-(m : ℤ)))
            = ((1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n) * cZero * (2 : ℝ) ^ (-(m : ℤ)) := by ring
          _ = (cZero / 2) * (2 : ℝ) ^ (-(m : ℤ)) := by rw [hpow]; ring
      rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring_nf; rfl
    have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := by positivity
    have hge_slope : (cdfOf rho 0) ^ (k - 1) * (cZero / 2) * ((m - 1 : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (-(m : ℤ)))⁻¹ • (g ((2 : ℝ) ^ (-(m : ℤ))) - g 0) := by
      rw [smul_eq_mul, hdiff_g]
      have hmul : (cdfOf rho 0) ^ (k - 1) * ((cZero / 2) * (2 : ℝ) ^ (-(m : ℤ)) * ((m - 1 : ℕ) : ℝ)) ≤
          (cdfOf rho 0) ^ (k - 1) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
            (cdfOf (rhoN n) ((2 : ℝ) ^ (-(m : ℤ))) - cdfOf (rhoN n) 0) :=
        mul_le_mul_of_nonneg_left htsum_ge (pow_nonneg (cdfOf_nonneg rho_nonneg 0) _)
      have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht_pos.le)
      calc (cdfOf rho 0) ^ (k - 1) * (cZero / 2) * ((m - 1 : ℕ) : ℝ)
          = ((2 : ℝ) ^ (-(m : ℤ)))⁻¹ *
              ((cdfOf rho 0) ^ (k - 1) * ((cZero / 2) * (2 : ℝ) ^ (-(m : ℤ)) * ((m - 1 : ℕ) : ℝ))) := by
            field_simp [ht_pos.ne']
        _ ≤ _ := hmul2
    have hgt_bound : deriv g 0 + 1 < (cdfOf rho 0) ^ (k - 1) * (cZero / 2) * ((m - 1 : ℕ) : ℝ) := by
      have h1 := (div_lt_iff₀ hconst_pos).mp hN
      have h2 : (N : ℝ) * ((cdfOf rho 0) ^ (k - 1) * (cZero / 2)) <
          ((m - 1 : ℕ) : ℝ) * ((cdfOf rho 0) ^ (k - 1) * (cZero / 2)) :=
        mul_lt_mul_of_pos_right hmN hconst_pos
      linarith
    linarith
