import OMAStatements.S_oeis_a401408

/-!
The Dirichlet series of the differences of A401408 has a pole at a nonreal
zero of the Dirichlet beta function. Two summations by parts turn convergence
of the arithmetic mean into a vanishing Abelian residue at that zero.
-/

open Complex Filter Finset MeasureTheory Metric Set Topology Asymptotics

namespace OMA.A401408
noncomputable section Analytics

open OMA.S_oeis_a401408 (f a)

private def mean (N : ℕ) : ℂ :=
  (((1 / (N : ℝ)) * ∑ n ∈ Icc 1 N, (a n : ℝ) / Real.sqrt n : ℝ) : ℂ)

-- adapted from `χ₄c` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private abbrev χ₄c : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

-- adapted from `L₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private abbrev L₄ : ℂ → ℂ := DirichletCharacter.LFunction χ₄c

-- adapted from `χ₄c_apply_nat` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma χ₄c_apply_nat (n : ℕ) : χ₄c n = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  simp [χ₄c]

-- adapted from `χ₄c_ne_one` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma χ₄c_ne_one : χ₄c ≠ 1 := by
  intro h
  have h3 : χ₄c (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := by rw [h]
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h3
  have hval : χ₄c (3 : ZMod 4) = -1 := by
    have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    simp [χ₄c, this]
  rw [hval] at h3
  norm_num at h3

-- adapted from `χ₄c_odd` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma χ₄c_odd : χ₄c.Odd := by
  change χ₄c (-1 : ZMod 4) = -1
  have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  simp [χ₄c, this]

-- adapted from `χ₄c_inv` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma χ₄c_inv : χ₄c⁻¹ = χ₄c := by
  ext x
  have hinv : χ₄c⁻¹ (x : ZMod 4) = (χ₄c (x : ZMod 4))⁻¹ := by
    simp [MulChar.inv_apply_eq_inv]
  rw [hinv]
  have hq : ZMod.χ₄ (x : ZMod 4) = 0 ∨ ZMod.χ₄ (x : ZMod 4) = 1 ∨ ZMod.χ₄ (x : ZMod 4) = -1 := by
    fin_cases x <;> decide
  rcases hq with h | h | h <;> simp [χ₄c, h]

-- adapted from `χ₄c_isPrimitive` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma χ₄c_isPrimitive : χ₄c.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : χ₄c.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ₄c
  have hpos : 0 < χ₄c.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hne1 : χ₄c.conductor ≠ 1 := by
    intro h1
    exact χ₄c_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1)
  have hne2 : χ₄c.conductor ≠ 2 := by
    intro h2
    have hfac := DirichletCharacter.factorsThrough_conductor χ₄c
    rw [h2] at hfac
    obtain ⟨hd, ψ, hψ⟩ := hfac
    have h13 : χ₄c (3 : ZMod 4) = χ₄c (1 : ZMod 4) := by
      have hu3 : IsUnit (3 : ZMod 4) := by decide
      have hu1 : IsUnit (1 : ZMod 4) := by decide
      rw [hψ, ← hu3.unit_spec, ← hu1.unit_spec,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu3.unit,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu1.unit]
      congr 1
      rw [hu3.unit_spec, hu1.unit_spec]
      decide
    have h3 : χ₄c (3 : ZMod 4) = -1 := by
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      simp [χ₄c, this]
    have h1 : χ₄c (1 : ZMod 4) = 1 := by simp
    rw [h3, h1] at h13
    norm_num at h13
  have hle : χ₄c.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : χ₄c.conductor <;> omega

-- adapted from `differentiable_L₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma differentiable_L₄ : Differentiable ℂ L₄ :=
  DirichletCharacter.differentiable_LFunction χ₄c_ne_one

-- adapted from `Sχ₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private def Sχ₄ (n : ℕ) : ℝ :=
  if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

-- adapted from `sum_χ₄_eq_Sχ₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma sum_χ₄_eq_Sχ₄ (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (χ₄c k : ℂ)) = (Sχ₄ n : ℂ) := by
  induction n with
  | zero => simp [Sχ₄]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, χ₄c_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
    unfold Sχ₄
    have hmod : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, hmod, show (n + 1) % 2 = (n + 1) % 4 % 2 by omega]

-- adapted from `Sχ₄_nonneg` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma Sχ₄_nonneg (n : ℕ) : 0 ≤ Sχ₄ n := by
  unfold Sχ₄; split_ifs <;> norm_num

-- adapted from `Sχ₄_le_one` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma Sχ₄_le_one (n : ℕ) : Sχ₄ n ≤ 1 := by
  unfold Sχ₄; split_ifs <;> norm_num

-- adapted from `aestronglyMeasurable_ofReal_cpow_Ioi` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma aestronglyMeasurable_ofReal_cpow_Ioi (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt

-- adapted from `measurable_Sχ₄_floor` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma measurable_Sχ₄_floor : Measurable (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ)) :=
  (measurable_of_countable (fun n : ℕ ↦ (Sχ₄ n : ℂ))).comp Nat.measurable_floor

-- adapted from `L₄_eq_mul_integral` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma L₄_eq_mul_integral {s : ℂ} (hs : 0 < s.re) :
    L₄ s = s * ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hI_diff : DifferentiableOn ℂ I U := by
    intro z hz
    have hzre : 0 < z.re := hz
    let δ : ℝ := z.re / 2
    have hδ : 0 < δ := half_pos hzre
    have hbound_int : IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-(δ + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : LocallyIntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-(δ + 1))) (Set.Ici (1 : ℝ)) := by
        refine ContinuousOn.locallyIntegrableOn (fun t ht ↦ ?_) measurableSet_Ici
        have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
        exact (Real.continuousAt_log ht0).continuousWithinAt.mul
          (Real.continuousAt_rpow_const t _ (Or.inl ht0)).continuousWithinAt
      rw [← integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.integrableOn_of_isBigO_atTop (g := fun t : ℝ ↦ t ^ (-(δ / 2 + 1))) ?_ ?_
      · have hlog := (isLittleO_log_rpow_atTop (half_pos hδ)).isBigO
        refine (hlog.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (-(δ + 1))) atTop)).trans ?_
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [one_mul, ← Real.rpow_add ht]
        have heq : δ / 2 + -(δ + 1) = -(δ / 2 + 1) := by ring
        rw [heq]
      · rw [integrableAtFilter_rpow_atTop_iff]
        linarith
    have hderiv : HasDerivAt I
        (∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1)))) z := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
        (F := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (F' := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1))))
        (bound := fun t ↦ Real.log t * t ^ (-(δ + 1)))
        (Metric.ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
      · refine Eventually.of_forall fun w ↦ ?_
        exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(w + 1)))
      · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) zero_lt_one) ?_ ?_
        · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one ⌊t⌋₊)
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.aestronglyMeasurable).mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1))))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
        have hwre : δ < w.re := by
          have habs := Complex.abs_re_le_norm (w - z)
          rw [Metric.mem_ball, dist_eq_norm] at hw
          simp only [sub_re] at habs
          have h1 := (abs_lt.mp (habs.trans_lt hw)).1
          dsimp only [δ] at h1 ⊢
          linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Sχ₄_nonneg _), Real.norm_of_nonneg hlog0,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        calc Sχ₄ ⌊t⌋₊ * (Real.log t * t ^ (-(w + 1)).re)
            ≤ 1 * (Real.log t * t ^ (-(w + 1)).re) := by
              gcongr; exact Sχ₄_le_one _
          _ = Real.log t * t ^ (-(w.re + 1)) := by simp
          _ ≤ Real.log t * t ^ (-(δ + 1)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hlog0
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
            ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ) * (-1)) w := by
          have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
            ((hasDerivAt_id w).add_const (1 : ℂ)).neg
          simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
        have hlogt : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
          (Complex.ofReal_log (zero_lt_one.trans ht).le).symm
        have hmul := hcpow.const_mul (Sχ₄ ⌊t⌋₊ : ℂ)
        simpa only [hlogt, neg_mul, mul_neg, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    exact hderiv.differentiableAt.differentiableWithinAt
  have hEq : Set.EqOn L₄ (fun z ↦ z * I z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_L₄.differentiableOn.analyticOnNhd hU_open)
      ((differentiableOn_id.mul hI_diff).analyticOnNhd hU_open)
      hU_conn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hnbhd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnbhd] with z hz
    rw [L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hz]
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (χ₄c k : ℂ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      rw [sum_χ₄_eq_Sχ₄, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _), Real.rpow_zero]
      simpa using Sχ₄_le_one n
    have hrep := LSeries_eq_mul_integral (fun n ↦ (χ₄c n : ℂ)) le_rfl (by linarith : (0 : ℝ) < z.re)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄c hz) hO
    rw [hrep]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sum_χ₄_eq_Sχ₄]
  exact hEq hs

-- adapted from `integrableOn_Sχ₄_rpow` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma integrableOn_Sχ₄_rpow {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num : (0 : ℝ) < 1)) ?_ ?_
  · refine ((measurable_of_countable Sχ₄).comp Nat.measurable_floor).aestronglyMeasurable.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Sχ₄_le_one _)

-- adapted from `L₄_ofReal_eq_integral` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma L₄_ofReal_eq_integral {σ : ℝ} (hσ : 0 < σ) :
    L₄ (σ : ℂ) = Complex.ofReal (σ * ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) := by
  have hrep := L₄_eq_mul_integral (s := (σ : ℂ)) (by simpa using hσ)
  have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
      (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    intro t ht
    rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_mul]
  have hint : ∫ t in Set.Ioi (1 : ℝ), Complex.ofReal (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) =
      Complex.ofReal (∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_Sχ₄_rpow hσ)
  rw [setIntegral_congr_fun measurableSet_Ioi hcast] at hrep
  change L₄ ↑σ = ↑σ * ∫ t in Set.Ioi (1 : ℝ), Complex.ofReal (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) at hrep
  rw [hint, ← Complex.ofReal_mul] at hrep
  exact hrep

-- adapted from `L₄_real_pos` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma L₄_real_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (L₄ (σ : ℂ)).re ∧ (L₄ (σ : ℂ)).im = 0 := by
  rw [L₄_ofReal_eq_integral hσ]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  refine mul_pos hσ ?_
  have hint_all := integrableOn_Sχ₄_rpow hσ
  have hsub : Set.Ioo (1 : ℝ) 3 ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ ht.1
  have hpos_sub : 0 < ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) := by
    have h_eq : Set.EqOn (fun t : ℝ ↦ Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)))
        (fun t : ℝ ↦ t ^ (-(σ + 1))) (Set.Ioo (1 : ℝ) 3) := by
      intro t ht
      have hf : ⌊t⌋₊ = 1 ∨ ⌊t⌋₊ = 2 := by
        have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.1.le)
        have h3 : ⌊t⌋₊ < 3 := (Nat.floor_lt (by linarith [ht.1])).mpr ht.2
        omega
      have hs1 : Sχ₄ ⌊t⌋₊ = 1 := by
        unfold Sχ₄
        rcases hf with h | h <;> simp [h]
      simp [hs1]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Set.Ioo (1 : ℝ) 3 ⊆ Function.support (fun t : ℝ ↦ t ^ (-(σ + 1))) := by
        intro t ht
        exact (Real.rpow_pos_of_pos (zero_lt_one.trans ht.1) _).ne'
      have hmeas : volume (Set.Ioo (1 : ℝ) 3) = ENNReal.ofReal (3 - 1) := Real.volume_Ioo
      calc (0 : ENNReal) < ENNReal.ofReal (3 - 1) := by norm_num
        _ = volume (Set.Ioo (1 : ℝ) 3) := hmeas.symm
        _ ≤ volume (Function.support (fun t : ℝ ↦ t ^ (-(σ + 1))) ∩ Set.Ioo (1 : ℝ) 3) := by
            apply measure_mono; intro t ht; exact ⟨hsupp ht, ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg (zero_lt_one.trans ht.1).le _
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one).mono_set hsub
  refine lt_of_lt_of_le hpos_sub ?_
  refine setIntegral_mono_set hint_all ?_ hsub.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

-- adapted from `L₄_real_ne_zero` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma L₄_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : L₄ (σ : ℂ) ≠ 0 := by
  intro h
  have := (L₄_real_pos hσ).1
  rw [h, zero_re] at this
  linarith

-- adapted from `norm_L₄_le` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma norm_L₄_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖L₄ s‖ ≤ 2 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [L₄_eq_mul_integral hs0, norm_mul]
  have hint_le : ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
    have hint_f : IntegrableOn (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      refine Integrable.mono'
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one) ?_ ?_
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one _)
    calc ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
          refine setIntegral_mono_on hint_f.integrable.norm
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one _)
      _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one]
          simp [neg_div, one_div]
      _ ≤ 2 := by
          rw [div_le_iff₀ hs0]; linarith
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * 2 := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = 2 * ‖s‖ := mul_comm _ _

-- adapted from `L₄_real_ge_half` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma L₄_real_ge_half {σ : ℝ} (hσ : 2 ≤ σ) : (1 : ℝ) / 2 ≤ (L₄ (σ : ℂ)).re := by
  have hσ0 : 0 < σ := by linarith
  rw [L₄_ofReal_eq_integral hσ0, Complex.ofReal_re]
  have hint_all := integrableOn_Sχ₄_rpow hσ0
  have hsub : Set.Ioo (1 : ℝ) 3 ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ ht.1
  have hge : ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) ≤
      ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) := by
    refine setIntegral_mono_set hint_all ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have heq : ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) =
      ∫ t in (1 : ℝ)..3, t ^ (-(σ + 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hf : ⌊t⌋₊ = 1 ∨ ⌊t⌋₊ = 2 := by
      have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.1.le)
      have h3 : ⌊t⌋₊ < 3 := (Nat.floor_lt (by linarith [ht.1])).mpr ht.2
      omega
    have hs1 : Sχ₄ ⌊t⌋₊ = 1 := by unfold Sχ₄; rcases hf with h | h <;> simp [h]
    simp [hs1]
  have hval : ∫ t in (1 : ℝ)..3, t ^ (-(σ + 1)) = (1 - (3 : ℝ) ^ (-σ)) / σ := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at h; linarith [h.1]⟩)]
    have h1 : -(σ + 1) + 1 = -σ := by ring
    rw [h1, Real.one_rpow]
    field_simp
    ring
  have h3 : (3 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    calc (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 9 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  have hmul : σ * ((1 - (3 : ℝ) ^ (-σ)) / σ) = 1 - (3 : ℝ) ^ (-σ) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left (heq.symm.le.trans hge) hσ0.le]

-- adapted from `ξ₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private def ξ₄ (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * DirichletCharacter.completedLFunction χ₄c s

-- adapted from `differentiable_ξ₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma differentiable_ξ₄ : Differentiable ℂ ξ₄ := by
  unfold ξ₄
  exact (Differentiable.const_cpow differentiable_id (by norm_num)).mul
    (DirichletCharacter.differentiable_completedLFunction χ₄c_ne_one)

-- adapted from `ξ₄_eq_mul_L₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma ξ₄_eq_mul_L₄ (s : ℂ) (hs : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ))) :
    ξ₄ s = (2 : ℂ) ^ s * Complex.Gammaℝ (s + 1) * L₄ s := by
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₄c s (Or.inr (by norm_num))
  rw [χ₄c_odd.gammaFactor_def] at hL
  have hG : Complex.Gammaℝ (s + 1) ≠ 0 := by
    intro h0
    rw [Complex.Gammaℝ_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact hs n hn
  unfold ξ₄ L₄
  rw [hL]
  field_simp [hG]

-- adapted from `ξ₄_eq_mul_L₄_of_re_gt` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma ξ₄_eq_mul_L₄_of_re_gt {s : ℂ} (hs : -1 < s.re) :
    ξ₄ s = (2 : ℂ) ^ s * Complex.Gammaℝ (s + 1) * L₄ s := by
  refine ξ₄_eq_mul_L₄ s fun n hn ↦ ?_
  have := congrArg Complex.re hn
  simp at this
  linarith

-- adapted from `ξ₄_half_ne_zero` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma ξ₄_half_ne_zero : ξ₄ (1 / 2 : ℂ) ≠ 0 := by
  rw [ξ₄_eq_mul_L₄_of_re_gt (by norm_num)]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  · convert L₄_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num

-- adapted from `ξ₄_one_sub` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma ξ₄_one_sub (s : ℂ) : ξ₄ (1 - s) = ξ₄ s := by
  have hfe : ∀ z : ℂ, ξ₄ (1 - z) = DirichletCharacter.rootNumber χ₄c * ξ₄ z := by
    intro z
    unfold ξ₄
    rw [χ₄c_isPrimitive.completedLFunction_one_sub z, χ₄c_inv]
    have h4 : (4 : ℂ) ^ (z - 1 / 2) = (2 : ℂ) ^ (2 * z - 1) := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log (2 : ℂ) := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
          show Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
        push_cast; ring
      rw [hlog4]; congr 1; ring
    have hpow : (2 : ℂ) ^ (1 - z) * (4 : ℂ) ^ (z - 1 / 2) = (2 : ℂ) ^ z := by
      rw [h4, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 1; ring
    calc (2 : ℂ) ^ (1 - z) * ((4 : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z)
        = ((2 : ℂ) ^ (1 - z) * (4 : ℂ) ^ (z - 1 / 2)) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by ring
      _ = (2 : ℂ) ^ z * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by rw [hpow]
      _ = DirichletCharacter.rootNumber χ₄c *
          ((2 : ℂ) ^ z * DirichletCharacter.completedLFunction χ₄c z) := by ring
  have hroot : DirichletCharacter.rootNumber χ₄c = 1 := by
    have h12 := hfe (1 / 2 : ℂ)
    have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
    rw [hsub] at h12
    have hmul : DirichletCharacter.rootNumber χ₄c * ξ₄ (1 / 2 : ℂ) = 1 * ξ₄ (1 / 2 : ℂ) := by
      rw [one_mul]; exact h12.symm
    exact mul_right_cancel₀ ξ₄_half_ne_zero hmul
  rw [hfe s, hroot, one_mul]

-- adapted from `exists_holomorphic_log_on_convex` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ U ∧ ∀ z ∈ U, Complex.exp (ℓ z) = f z := by
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hUc.contractibleSpace hUne
    exact SimplyConnectedSpace.ofContractible U
  have h0 : (0 : ℂ) ∉ f '' U := by
    rintro ⟨z, hz, hfz⟩
    exact hf0 z hz hfz
  obtain ⟨ℓ, hℓc, hℓexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hUo hf.continuousOn h0
  have hℓexp' : ∀ z ∈ U, Complex.exp (ℓ z) = f z := fun z hz ↦ hℓexp hz
  refine ⟨ℓ, ?_, hℓexp'⟩
  intro z hz
  have hU_nhds : U ∈ 𝓝 z := hUo.mem_nhds hz
  have hcont_at : ContinuousAt ℓ z := hℓc.continuousAt hU_nhds
  have hball : {w : ℂ | ‖ℓ w - ℓ z‖ < Real.pi} ∈ 𝓝 z := by
    have hcont_sub : ContinuousAt (fun w ↦ ℓ w - ℓ z) z := hcont_at.sub continuousAt_const
    have hmem : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (ℓ z - ℓ z) := by
      rw [sub_self]; exact Metric.ball_mem_nhds 0 Real.pi_pos
    have hpre := hcont_sub.preimage_mem_nhds hmem
    filter_upwards [hpre] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have heq_nhds : ℓ =ᶠ[𝓝 z] fun w ↦ ℓ z + Complex.log (f w / f z) := by
    filter_upwards [hU_nhds, hball] with w hwU hwb
    have hexp_sub : Complex.exp (ℓ w - ℓ z) = f w / f z := by
      rw [Complex.exp_sub, hℓexp' w hwU, hℓexp' z hz]
    have him : |(ℓ w - ℓ z).im| < Real.pi :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hwb
    have hlog : Complex.log (Complex.exp (ℓ w - ℓ z)) = ℓ w - ℓ z := by
      apply Complex.log_exp
      · linarith [(abs_lt.mp him).1]
      · linarith [(abs_lt.mp him).2]
    rw [← hexp_sub, hlog]
    ring
  have hdiff_at : DifferentiableAt ℂ (fun w ↦ ℓ z + Complex.log (f w / f z)) z := by
    have hfz : f z ≠ 0 := hf0 z hz
    have hdiv : DifferentiableAt ℂ (fun w ↦ f w / f z) z :=
      (hf.differentiableAt hU_nhds).div_const (f z)
    have h1 : f z / f z ∈ Complex.slitPlane := by
      rw [div_self hfz]; exact Complex.one_mem_slitPlane
    have hclog : DifferentiableAt ℂ (fun w ↦ Complex.log (f w / f z)) z :=
      DifferentiableAt.clog hdiv h1
    exact (differentiableAt_const (ℓ z)).add hclog
  exact (hdiff_at.congr_of_eventuallyEq heq_nhds).differentiableWithinAt

-- adapted from `g₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private def g₄ (s : ℂ) : ℂ := ξ₄ (1 / 2 + s)

-- adapted from `differentiable_g₄` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma differentiable_g₄ : Differentiable ℂ g₄ :=
  differentiable_ξ₄.comp (differentiable_const _ |>.add differentiable_id)

-- adapted from `g₄_neg` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma g₄_neg (s : ℂ) : g₄ (-s) = g₄ s := by
  dsimp only [g₄]
  rw [show (1 : ℂ) / 2 + -s = 1 - (1 / 2 + s) by ring, ξ₄_one_sub]

-- adapted from `iteratedDeriv_g₄_odd` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma iteratedDeriv_g₄_odd (k : ℕ) : iteratedDeriv (2 * k + 1) g₄ 0 = 0 := by
  have hcomp : (fun s ↦ g₄ (-s)) = g₄ := funext g₄_neg
  have h := congrArg (fun f ↦ iteratedDeriv (2 * k + 1) f 0) hcomp
  rw [iteratedDeriv_comp_neg (2 * k + 1) g₄ 0, neg_zero] at h
  have hneg : ((-1 : ℂ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
  rw [smul_eq_mul, hneg, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h.symm

-- adapted from `F_half` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private def F_half (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0) * z ^ n

-- adapted from `F_half_sq` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma F_half_sq (s : ℂ) : F_half (s ^ 2) = g₄ s := by
  have htsum := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := ‖s‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  let a : ℕ → ℂ := fun m ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s ^ m
  have hsum : HasSum a (g₄ s) := by
    refine htsum.congr_fun fun m ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have heven : Summable (fun n : ℕ ↦ a (2 * n)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N), a m = ∑ n ∈ Finset.range N, a (2 * n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      have hodd0 : a (2 * N + 1) = 0 := by simp [a, iteratedDeriv_g₄_odd]
      rw [hodd0, add_zero]
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), a m) atTop (𝓝 (g₄ s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a (2 * n)) atTop (𝓝 (∑' n : ℕ, a (2 * n))) :=
    heven.hasSum.tendsto_sum_nat
  have heq : ∑' n : ℕ, a (2 * n) = g₄ s := tendsto_nhds_unique hlim2 (hlim1.congr hpartial)
  unfold F_half
  simpa [a, pow_mul] using heq

-- adapted from `differentiable_F_half` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma differentiable_F_half : Differentiable ℂ F_half := by
  intro z
  let R : ℝ := ‖z‖ + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let s₀ : ℂ := ((Real.sqrt (2 * R) : ℝ) : ℂ)
  have htsum := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := ‖s₀‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖ ≤ M := by
    have hsum : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m) (g₄ s₀) := by
      refine htsum.congr_fun fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul]; ring
    have hnorm : Tendsto (fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖) atTop (𝓝 0) := by
      simpa using hsum.summable.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnorm.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let a : ℕ → ℝ := fun m ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ a
    refine ⟨max 1 M₀, by positivity, fun m ↦ ?_⟩
    by_cases hm : m ≤ N
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right 1 M₀)
    · have hlt := hN m (by omega)
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left 1 M₀)
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hdiff_ball : DifferentiableOn ℂ F_half (Metric.ball (0 : ℂ) R) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left M) (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · exact ((differentiable_pow n).const_mul _).differentiableOn
    · rw [mem_ball_zero_iff] at hw
      have hs0_sq : ‖s₀‖ ^ 2 = 2 * R := by
        dsimp only [s₀]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have hpow_eq : ‖s₀ ^ (2 * n)‖ = (2 * R) ^ n := by rw [norm_pow, pow_mul, hs0_sq]
      have h2R_pos : 0 < (2 * R) ^ n := by positivity
      have hMn := hM (2 * n)
      rw [norm_mul, hpow_eq] at hMn
      rw [norm_mul, norm_pow]
      have hcoef : ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ ≤ M / (2 * R) ^ n :=
        (le_div_iff₀ h2R_pos).mpr hMn
      calc ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ * ‖w‖ ^ n
          ≤ (M / (2 * R) ^ n) * R ^ n :=
            mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (pow_nonneg (norm_nonneg _) n) (by positivity)
        _ = M * (R / (2 * R)) ^ n := by rw [div_pow]; ring
        _ = M * (1 / 2 : ℝ) ^ n := by congr 2; field_simp [hR_pos.ne']
  exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith))

-- adapted from `norm_complex_Gamma_le_real_Gamma` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma norm_complex_Gamma_le_real_Gamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  calc ‖∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-x) • (x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hx
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp

-- adapted from `real_Gamma_le_four_add_factorial` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma real_Gamma_le_four_add_factorial {x : ℝ} {N : ℕ} (hx1 : (3 : ℝ) / 4 ≤ x) (hx2 : x ≤ (N : ℝ) + 1) :
    Real.Gamma x ≤ 4 + (N.factorial : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hx0]
  have hint := Real.GammaIntegral_convergent hx0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hUnion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hI1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1) ≤ 4 := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 4)) (Set.Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    calc ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(1 : ℝ) / 4) := by
          refine setIntegral_mono_on (hint.mono_set hsub1) hdom measurableSet_Ioc fun t ht ↦ ?_
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have hrpow : t ^ (x - 1) ≤ t ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
          calc Real.exp (-t) * t ^ (x - 1) ≤ 1 * t ^ (x - 1) :=
                mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ht.1.le _)
            _ = t ^ (x - 1) := one_mul _
            _ ≤ t ^ (-(1 : ℝ) / 4) := hrpow
      _ = ∫ t in (0 : ℝ)..1, t ^ (-(1 : ℝ) / 4) := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = 4 / 3 := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num
      _ ≤ 4 := by norm_num
  have hI2 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤ (N.factorial : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hintN := Real.GammaIntegral_convergent hNpos
    have hGe : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
    rw [← hGe, Real.Gamma_eq_integral hNpos]
    calc ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_on (hint.mono_set hsub2)
            (hintN.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_set hintN ?_ hsub2.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  linarith

-- adapted from `real_Gamma_ge_half_factorial` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma real_Gamma_ge_half_factorial {x : ℝ} {k : ℕ} (hk : 2 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    (k.factorial : ℝ) / 2 ≤ Real.Gamma x := by
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint_x := Real.GammaIntegral_convergent hx0
  have hint_k := Real.GammaIntegral_convergent hk0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsplit_k : (k.factorial : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)) := by
    rw [← Real.Gamma_nat_eq_factorial k, Real.Gamma_eq_integral hk0, hUnion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_k.mono_set hsub1) (hint_k.mono_set hsub2)]
  have hI1_le : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ 1 := by
    calc ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub1)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun t ht ↦ ?_
          have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have h2 : t ^ (((k : ℝ) + 1) - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le ht.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
          nlinarith [Real.exp_pos (-t), Real.rpow_nonneg ht.1.le (((k : ℝ) + 1) - 1)]
      _ = 1 := by simp
  have hI2_le : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ Real.Gamma x := by
    rw [Real.Gamma_eq_integral hx0]
    calc ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub2)
            (hint_x.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_set hint_x ?_ hsub2.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hfac2 : (2 : ℝ) ≤ (k.factorial : ℝ) := by
    have : 2 ≤ k.factorial := (show 2 = Nat.factorial 2 by decide) ▸ Nat.factorial_le hk
    exact_mod_cast this
  linarith

-- adapted from `norm_F_half_upper` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma norm_F_half_upper :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ ρ : ℝ, 16 ≤ ρ → ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖F_half z‖ ≤ Real.exp ((Real.sqrt ρ / 2) * Real.log (Real.sqrt ρ) + C_up * Real.sqrt ρ) := by
  refine ⟨10, by norm_num, fun ρ hρ z hz ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let r₀ : ℝ := Real.sqrt ρ
  have hr₀_ge4 : 4 ≤ r₀ := by
    have : (4 : ℝ) = Real.sqrt 16 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hρ
  have hr₀_pos : 0 < r₀ := by linarith
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_eq_mul_self z
  let s : ℂ := if 0 ≤ s₀.re then s₀ else -s₀
  have hs_sq : s ^ 2 = z := by
    dsimp only [s]; split_ifs <;> [simpa [sq] using hs₀.symm; simpa [sq] using hs₀.symm]
  have hs_re_nn : 0 ≤ s.re := by dsimp only [s]; split_ifs with h; exact h; simp; linarith
  have hs_norm : ‖s‖ ≤ r₀ := by
    rw [mem_closedBall_zero_iff] at hz
    have hsq : ‖s‖ ^ 2 ≤ r₀ ^ 2 := by rw [← norm_pow, hs_sq, Real.sq_sqrt hρ_pos.le]; exact hz
    nlinarith [norm_nonneg s, hr₀_pos]
  have hs_re_le : s.re ≤ r₀ := (Complex.re_le_norm s).trans hs_norm
  rw [← hs_sq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have h2_bd : ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + s)‖ ≤ Real.exp r₀ := by
    have h2eq : (2 : ℂ) ^ ((1 : ℂ) / 2 + s) = ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) := by norm_num
    rw [h2eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [add_re, div_ofNat_re, one_re]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpi_bd : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hexp_le : (-((1 : ℂ) / 2 + s + 1) / 2).re ≤ 0 := by
      simp only [div_ofNat_re, neg_re, add_re, one_re]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hexp_le
  have hL_bd : ‖L₄ (1 / 2 + s)‖ ≤ 3 * r₀ := by
    have h1 := norm_L₄_le (s := 1 / 2 + s) (by simp; linarith)
    have hnorm : ‖(1 : ℂ) / 2 + s‖ ≤ 1 / 2 + r₀ := by
      calc ‖(1 : ℂ) / 2 + s‖ ≤ ‖(1 : ℂ) / 2‖ + ‖s‖ := norm_add_le _ _
        _ ≤ 1 / 2 + r₀ := by norm_num; linarith
    linarith
  let N : ℕ := ⌈r₀ / 2 + 3 / 4⌉₊
  have hN_ge : r₀ / 2 + 3 / 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ r₀ / 2 + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r₀ / 2 + 3 / 4 by positivity)
    linarith
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hG_re : ((1 / 2 + s + 1) / 2 : ℂ).re = (3 / 2 + s.re) / 2 := by
    simp only [div_ofNat_re, add_re, one_re]; ring
  have hG_bd : ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
    have hre1 : (3 : ℝ) / 4 ≤ (((1 : ℂ) / 2 + s + 1) / 2).re := by rw [hG_re]; linarith
    have hre2 : (((1 : ℂ) / 2 + s + 1) / 2).re ≤ (N : ℝ) + 1 := by rw [hG_re]; linarith
    calc ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖
        ≤ Real.Gamma (((1 : ℂ) / 2 + s + 1) / 2).re := norm_complex_Gamma_le_real_Gamma (by linarith)
      _ ≤ 4 + (N.factorial : ℝ) := real_Gamma_le_four_add_factorial hre1 hre2
      _ ≤ 4 + (N : ℝ) ^ N := by
          have : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
          linarith [show (N.factorial : ℝ) ≤ (N : ℝ) ^ N by exact_mod_cast this]
      _ ≤ 5 * (N : ℝ) ^ N := by
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hN_pos)
          linarith
  have hprod : ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + s) *
      ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2) * Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)) *
      L₄ (1 / 2 + s)‖ ≤ Real.exp r₀ * (5 * (N : ℝ) ^ N) * (3 * r₀) := by
    rw [norm_mul, norm_mul, norm_mul]
    have hmid : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2)‖ *
        ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
      calc _ ≤ 1 * (5 * (N : ℝ) ^ N) := mul_le_mul hpi_bd hG_bd (norm_nonneg _) zero_le_one
        _ = 5 * (N : ℝ) ^ N := one_mul _
    exact mul_le_mul (mul_le_mul h2_bd hmid (by positivity) (Real.exp_pos _).le) hL_bd
      (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  have hlogN : Real.log (N : ℝ) ≤ Real.log r₀ := Real.log_le_log (by positivity) (by linarith)
  have hlog_r₀_le : Real.log r₀ ≤ r₀ := by linarith [Real.log_le_sub_one_of_pos hr₀_pos]
  have h15 : 15 * r₀ ≤ Real.exp (4 * r₀) := by
    have h2 : (4 * r₀) ^ 2 / 2 ≤ Real.exp (4 * r₀) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * r₀ by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    nlinarith
  have hpowN : (N : ℝ) ^ N ≤ Real.exp ((r₀ / 2) * Real.log r₀ + 2 * r₀) := by
    rw [← Real.exp_log (show 0 < (N : ℝ) ^ N by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    calc (N : ℝ) * Real.log (N : ℝ)
        ≤ (r₀ / 2 + 2) * Real.log r₀ :=
          mul_le_mul hN_le hlogN (Real.log_nonneg (by exact_mod_cast hN_pos)) (by positivity)
      _ = (r₀ / 2) * Real.log r₀ + 2 * Real.log r₀ := by ring
      _ ≤ (r₀ / 2) * Real.log r₀ + 2 * r₀ := by linarith
  calc Real.exp r₀ * (5 * (N : ℝ) ^ N) * (3 * r₀)
      = Real.exp r₀ * (15 * r₀) * (N : ℝ) ^ N := by ring
    _ ≤ Real.exp r₀ * Real.exp (4 * r₀) * Real.exp ((r₀ / 2) * Real.log r₀ + 2 * r₀) := by gcongr
    _ = Real.exp ((r₀ / 2) * Real.log r₀ + 7 * r₀) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((r₀ / 2) * Real.log r₀ + 10 * r₀) := by apply Real.exp_le_exp.mpr; linarith

-- adapted from `log_norm_F_half_lower` in proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean
private lemma log_norm_F_half_lower :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ R : ℝ, 10 ≤ R →
      F_half ((R ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      (R / 2) * Real.log R - C_lo * R ≤ Real.log ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ := by
  refine ⟨10, by norm_num, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hsq : ((R ^ 2 : ℝ) : ℂ) = (R : ℂ) ^ 2 := by push_cast; rfl
  rw [hsq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have hL_ge : (1 : ℝ) / 2 ≤ ‖L₄ (1 / 2 + (R : ℂ))‖ := by
    have h1 := L₄_real_ge_half (σ := 1 / 2 + R) (by linarith)
    have hcast : ((1 / 2 + R : ℝ) : ℂ) = 1 / 2 + (R : ℂ) := by push_cast; rfl
    rw [hcast] at h1
    exact h1.trans (Complex.re_le_norm _)
  have hL_ne : L₄ (1 / 2 + (R : ℂ)) ≠ 0 := by intro h0; rw [h0, norm_zero] at hL_ge; linarith
  have h2_ge : (1 : ℝ) ≤ ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ := by
    have h2eq : (2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) = ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) := by norm_num
    rw [h2eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [add_re, div_ofNat_re, one_re, ofReal_re]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hpi_eq : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ =
      Real.pi ^ (-(3 / 2 + R) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1; simp only [div_ofNat_re, neg_re, add_re, one_re, ofReal_re]; ring
  have hG_real : ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ =
      Real.Gamma ((3 / 2 + R) / 2) := by
    have hcast : (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) = (((3 / 2 + R) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
  let k : ℕ := ⌊R / 2⌋₊ - 1
  have hk_ge2 : 2 ≤ k := by
    have h5 : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hk_ge_R : R / 2 - 2 ≤ (k : ℝ) := by
    have hfl : R / 2 - 1 < (⌊R / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor (R / 2)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub h1]; simp
    linarith
  have hk_le_R : (k : ℝ) + 1 ≤ (3 / 2 + R) / 2 := by
    have hfl : (⌊R / 2⌋₊ : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub h1]; simp
    linarith
  have hG_ge : (k.factorial : ℝ) / 2 ≤ ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ := by
    rw [hG_real]; exact real_Gamma_ge_half_factorial hk_ge2 hk_le_R
  have hG_ne : Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hG_ge
    have : (0 : ℝ) < (k.factorial : ℝ) / 2 := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ hG_ne)) hL_ne
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · have hnorm_ge : Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) * (1 / 2) ≤
        ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) *
          ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) *
            Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)) *
          L₄ (1 / 2 + (R : ℂ))‖ := by
      rw [norm_mul, norm_mul, norm_mul, hpi_eq]
      have hmid : Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) ≤
          ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
            (Real.pi ^ (-(3 / 2 + R) / 2) * ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖) := by
        calc Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)
            = 1 * (Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)) := (one_mul _).symm
          _ ≤ ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
                (Real.pi ^ (-(3 / 2 + R) / 2) * ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖) :=
              mul_le_mul h2_ge (mul_le_mul_of_nonneg_left hG_ge (Real.rpow_nonneg Real.pi_pos.le _))
                (by positivity) (by positivity)
      exact mul_le_mul hmid hL_ge (by positivity) (by positivity)
    have hlog_ge := Real.log_le_log (by positivity) hnorm_ge
    refine le_trans ?_ hlog_ge
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow Real.pi_pos, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hstirl := Stirling.le_log_factorial_stirling (n := k) (by omega)
    have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hlog_2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hk_stirl : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k.factorial : ℝ) := by linarith
    have hk_ge_quarter : R / 4 ≤ (k : ℝ) := by linarith
    have hlogk_ge : Real.log R - Real.log 4 ≤ Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hk_ge_quarter
      rw [Real.log_div hR_pos.ne' (by norm_num)] at h1
      exact h1
    have hlogR_le : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR_pos]
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hlogpi_le : Real.log Real.pi ≤ 2 :=
      (Real.log_le_log Real.pi_pos Real.pi_lt_four.le).trans hlog4_le
    have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hklogk : (R / 2) * Real.log R - 4 * R ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have h1 : (R / 2 - 2) * (Real.log R - Real.log 4) ≤ (k : ℝ) * Real.log (k : ℝ) := by
        by_cases hneg : Real.log R - Real.log 4 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans (mul_nonneg (by positivity) hlog_k_nn)
        · push Not at hneg
          exact mul_le_mul hk_ge_R hlogk_ge hneg.le (by positivity)
      nlinarith
    have hk_le : (k : ℝ) ≤ R / 2 := by linarith
    nlinarith


/-- The completed beta function, expressed as a function of the square of the
distance from the center, has sublinear logarithmic growth. -/
private lemma F_half_has_zero : ∃ z : ℂ, F_half z = 0 := by
  by_contra! hzero
  obtain ⟨C, hC, hupper⟩ := norm_F_half_upper
  obtain ⟨ℓ, hℓ, hexp⟩ := exists_holomorphic_log_on_convex isOpen_univ
    (convex_univ : Convex ℝ (Set.univ : Set ℂ)) Set.univ_nonempty
    differentiable_F_half.differentiableOn (fun z _ ↦ hzero z)
  let g : ℂ → ℂ := fun z ↦ ℓ z - ℓ 0
  have hg : Differentiable ℂ g := (differentiableOn_univ.mp hℓ).sub (differentiable_const _)
  have hconst (z : ℂ) : ℓ z = ℓ 0 := by
    have hM (r : ℝ) (hr : 4 ≤ r) (w : ℂ) (hw : w ∈ ball 0 (r ^ 2)) :
        (g w).re ≤ r / 2 * Real.log r + C * r + (‖ℓ 0‖ + 1) := by
      have hb := hupper (r ^ 2) (by nlinarith) w (ball_subset_closedBall hw)
      rw [Real.sqrt_sq (by linarith : 0 ≤ r), ← hexp w (mem_univ _), Complex.norm_exp,
        Real.exp_le_exp] at hb
      simp only [g, sub_re]
      linarith [Complex.abs_re_le_norm (ℓ 0), neg_le_abs (ℓ 0).re]
    let B : ℝ → ℝ := fun r ↦
      2 * (r / 2 * Real.log r + C * r + (‖ℓ 0‖ + 1)) * ‖z‖ / (r ^ 2 - ‖z‖)
    have hB : Tendsto B atTop (𝓝 0) := by
      have hl : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
        exact (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.congr
          (fun r ↦ by rw [Real.rpow_one])
      have hi : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hp : Tendsto (fun r : ℝ ↦ r⁻¹ ^ 2) atTop (𝓝 0) := by simpa using hi.pow 2
      have hn : Tendsto (fun r : ℝ ↦ Real.log r / r / 2 + C * r⁻¹ +
          (‖ℓ 0‖ + 1) * r⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using ((hl.div_const 2).add (hi.const_mul C)).add
          (hp.const_mul (‖ℓ 0‖ + 1))
      have hd : Tendsto (fun r : ℝ ↦ 1 - ‖z‖ * r⁻¹ ^ 2) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (hp.const_mul ‖z‖)
      have H := ((hn.const_mul 2).mul_const ‖z‖).div hd one_ne_zero
      simp only [mul_zero, zero_mul, zero_div] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop (‖z‖ + 4)] with r hr
      have hr0 : 0 < r := by linarith [norm_nonneg z]
      have hrz : ‖z‖ < r ^ 2 := by nlinarith [norm_nonneg z]
      dsimp [B]
      field_simp [hr0.ne', (sub_pos.mpr hrz).ne']
    have hzB : ∀ᶠ r : ℝ in atTop, ‖g z‖ ≤ B r := by
      filter_upwards [eventually_gt_atTop (‖z‖ + 4)] with r hr
      have hr4 : 4 ≤ r := by linarith [norm_nonneg z]
      have hr0 : 0 < r := by linarith
      have hrz : ‖z‖ < r ^ 2 := by nlinarith [norm_nonneg z]
      have hlog : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
      exact Complex.borelCaratheodory_zero (by positivity) hg.differentiableOn
        (fun w hw ↦ hM r hr4 w hw) (by positivity)
        (mem_ball_zero_iff.mpr hrz) (by simp [g])
    have hz0 := le_of_tendsto_of_tendsto tendsto_const_nhds hB hzB
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hz0)
  obtain ⟨D, hD, hlower⟩ := log_norm_F_half_lower
  obtain ⟨R, hR, hlogR⟩ : ∃ R : ℝ, max 10 (Real.log ‖F_half 0‖ + 1) ≤ R ∧
      2 * (D + 1) ≤ Real.log R := by
    exact ((eventually_ge_atTop _).and (Real.tendsto_log_atTop.eventually_ge_atTop _)).exists
  have hR10 : 10 ≤ R := (le_max_left _ _).trans hR
  have hl := (hlower R hR10).2
  have heq : F_half ((R ^ 2 : ℝ) : ℂ) = F_half 0 := by
    rw [← hexp _ (mem_univ _), ← hexp 0 (mem_univ _), hconst]
  rw [heq] at hl
  have hR' := (le_max_right (10 : ℝ) (Real.log ‖F_half 0‖ + 1)).trans hR
  have hprod := mul_le_mul_of_nonneg_left hlogR (show 0 ≤ R / 2 by linarith)
  linarith

/-- Reflection across the center puts a nonreal zero in the closed right half of the strip. -/
private lemma beta_has_nonreal_zero :
    ∃ ρ : ℂ, 1 / 2 ≤ ρ.re ∧ ρ.im ≠ 0 ∧ L₄ ρ = 0 := by
  obtain ⟨w, hw⟩ := F_half_has_zero
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_eq_mul_self w
  have hv0 : ξ₄ (1 / 2 + v) = 0 := by
    rw [← show v ^ 2 = w by simpa [sq] using hv.symm, F_half_sq, g₄] at hw
    exact hw
  have hex : ∃ ρ : ℂ, 1 / 2 ≤ ρ.re ∧ ξ₄ ρ = 0 := by
    by_cases h : 0 ≤ v.re
    · exact ⟨1 / 2 + v, by simp; linarith, hv0⟩
    · refine ⟨1 - (1 / 2 + v), ?_, by rwa [ξ₄_one_sub]⟩
      simp
      linarith
  obtain ⟨ρ, hρ, hξ⟩ := hex
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₄c ρ
    (Or.inr (by norm_num))
  have hz : L₄ ρ = 0 := by
    have htwo : (2 : ℂ) ^ ρ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    exact hL.trans (by rw [(mul_eq_zero.mp hξ).resolve_left htwo, zero_div])
  refine ⟨ρ, hρ, fun him ↦ ?_, hz⟩
  have hr : ((ρ.re : ℝ) : ℂ) = ρ := Complex.ext (by simp) (by simp [him])
  exact L₄_real_ne_zero (by linarith : 0 < ρ.re) (hr ▸ hz)

private lemma f_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : f (m * n) = f m * f n := by
  have h := (Nat.perm_primeFactorsList_mul hm hn).filter (fun p : ℕ ↦ p % 4 = 1)
  simp only [List.filter_append] at h
  unfold f
  rw [h.length_eq, List.length_append, pow_add]

private lemma norm_f (n : ℕ) : ‖(f n : ℂ)‖ = 1 := by
  simp [f, norm_pow]

private def summandHom {s : ℂ} (hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := (f n : ℂ) * riemannZetaSummandHom hs n
  map_zero' := by simp
  map_one' := by simp [f]
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [f_mul hm hn, Int.cast_mul, map_mul]
    ring

private def coeff (n : ℕ) : ℂ := (f n : ℂ)

private lemma summandHom_norm {s : ℂ} (hs : s ≠ 0) (n : ℕ) :
    ‖summandHom hs n‖ = ‖riemannZetaSummandHom hs n‖ := by
  change ‖(f n : ℂ) * _‖ = _
  rw [norm_mul, norm_f, one_mul]

private lemma term_coeff {s : ℂ} (hs : s ≠ 0) :
    LSeries.term coeff s = summandHom hs := by
  funext n
  simp [LSeries.term_of_ne_zero' hs, coeff, summandHom, riemannZetaSummandHom, cpow_neg, div_eq_mul_inv]

private lemma summandHom_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖summandHom (ne_zero_of_one_lt_re hs) n‖) :=
  (summable_riemannZetaSummand hs).congr (fun n ↦ (summandHom_norm _ n).symm)

private lemma f_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable coeff s := by
  rw [LSeriesSummable, term_coeff (ne_zero_of_one_lt_re hs)]
  exact (summandHom_summable hs).of_norm

private lemma f_euler {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (f p : ℂ) * (p : ℂ) ^ (-s))⁻¹)
      (LSeries coeff s) := by
  rw [LSeries, term_coeff (ne_zero_of_one_lt_re hs)]
  let H := summandHom (ne_zero_of_one_lt_re hs)
  change HasProd (fun p : Nat.Primes ↦ (1 - H p)⁻¹) (∑' n, H n)
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := H) (summandHom_summable hs)

private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The prime two contributes the extra factor in the Euler product. -/
private lemma euler_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries coeff s * L₄ s = riemannZeta (2 * s) * (1 + (2 : ℂ) ^ (-s)) := by
  have hs2 : 1 < (2 * s).re := by rw [show 2 * s = s + s by ring, add_re]; linarith
  have hβ := χ₄c.LSeries_eulerProduct_hasProd hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ₄c hs] at hβ
  have hl := (f_euler hs).mul hβ
  have hr := (riemannZeta_eulerProduct_hasProd hs2).mul
    (hasProd_ite_eq twoPrime (1 + (2 : ℂ) ^ (-s)))
  apply hl.unique (hr.congr_fun ?_)
  intro p
  symm
  change (1 - ((p : ℕ) : ℂ) ^ (-(2 * s)))⁻¹ *
    (if p = twoPrime then 1 + (2 : ℂ) ^ (-s) else 1) =
    (1 - (f p : ℂ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹ *
      (1 - χ₄c (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s))⁻¹
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  let z : ℂ := ((p : ℕ) : ℂ) ^ (-s)
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [Complex.norm_natCast_cpow_of_pos (mod_cast p.prop.pos), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.prop.one_lt) (by linarith)
  have hm : 1 - z ≠ 0 := by
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  have hplus : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := eq_neg_of_add_eq_zero_right h
    simp [he] at hz
  rw [show -(2 * s) = -s + -s by ring, Complex.cpow_add _ _ hp0]
  change (1 - z * z)⁻¹ * (if p = twoPrime then 1 + (2 : ℂ) ^ (-s) else 1) =
    (1 - (f p : ℂ) * z)⁻¹ * (1 - χ₄c (p : ℕ) * z)⁻¹
  rw [show 1 - z * z = (1 - z) * (1 + z) by ring]
  by_cases h : p = twoPrime
  · subst p
    have hχ : χ₄c (twoPrime : ℕ) = 0 := by
      rw [χ₄c_apply_nat]
      have hval : ZMod.χ₄ (2 : ZMod 4) = 0 := by decide
      simp [twoPrime, hval]
    have hf : f (twoPrime : ℕ) = 1 := by
      change f 2 = 1
      simp [f, Nat.primeFactorsList_prime Nat.prime_two]
    simp only [hf, Int.cast_one, one_mul, hχ, zero_mul, sub_zero, inv_one, mul_one]
    change ((1 - z) * (1 + z))⁻¹ * (1 + z) = (1 - z)⁻¹
    field_simp
  · have hp2 : (p : ℕ) ≠ 2 := fun hp ↦ h (Subtype.ext hp)
    have hpodd := p.prop.mod_two_eq_one_iff_ne_two.mpr hp2
    rw [if_neg h, mul_one, χ₄c_apply_nat, ZMod.χ₄_nat_eq_if_mod_four,
      f, Nat.primeFactorsList_prime p.prop]
    by_cases hp1 : (p : ℕ) % 4 = 1
    · simp [hp1, hpodd, mul_inv_rev]
    · simp [hp1, hpodd, mul_inv_rev, mul_comm]

private def powerWeight (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)

private def firstWeight (s : ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt x : ℂ) * (powerWeight s x - powerWeight s (x + 1))

private def secondWeight (s : ℂ) (n : ℕ) : ℂ :=
  firstWeight s ((n : ℝ) + 1) - firstWeight s ((n : ℝ) + 2)

private def weightBound (s : ℂ) : ℝ := ‖s‖ * (1 + ‖s + 1‖)

private lemma powerWeight_norm (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖powerWeight s x‖ = x ^ (-s.re) := by
  rw [powerWeight, Complex.norm_cpow_eq_rpow_re_of_pos hx, neg_re]

private lemma powerWeight_deriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerWeight s) (-s * powerWeight (s + 1) x) x := by
  by_cases hz : s = 0
  · subst s
    have he : powerWeight 0 = fun _ ↦ 1 := by
      funext y
      simp [powerWeight]
    rw [he, neg_zero, zero_mul]
    exact hasDerivAt_const x (1 : ℂ)
  · unfold powerWeight
    rw [show -(s + 1) = -s - 1 by ring]
    exact hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hz)

private lemma step_bound {g : ℝ → ℂ} {g' : ℝ → ℂ} {x C : ℝ}
    (h : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Set.Ico x (x + 1), ‖g' t‖ ≤ C) :
    ‖g x - g (x + 1)‖ ≤ C := by
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht ↦ (h t ht).hasDerivWithinAt) hb _ (right_mem_Icc.mpr (by linarith : x ≤ x + 1))
  rw [show x + 1 - x = 1 by ring, mul_one, norm_sub_rev] at H
  exact H

private lemma powerWeight_step (s : ℂ) (hs : 0 ≤ s.re) {x : ℝ} (hx : 0 < x) :
    ‖powerWeight s x - powerWeight s (x + 1)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  refine step_bound (fun t ht ↦ powerWeight_deriv s (hx.trans_le ht.1)) ?_
  intro t ht
  rw [norm_mul, norm_neg, powerWeight_norm _ (hx.trans_le ht.1), add_re, one_re]
  rw [show -(s.re + 1) = -s.re - 1 by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith))
    (norm_nonneg _)

private lemma firstWeight_norm (s : ℂ) (hs : 0 ≤ s.re) {x : ℝ} (hx : 0 < x) :
    ‖firstWeight s x‖ ≤ ‖s‖ * x ^ (-s.re - 1 / 2) := by
  rw [firstWeight, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt x * (‖s‖ * x ^ (-s.re - 1)) :=
      mul_le_mul_of_nonneg_left (powerWeight_step s hs hx) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hx]
      congr 2
      ring

private def firstWeightDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.sqrt x) : ℝ) * (powerWeight s x - powerWeight s (x + 1)) +
    (Real.sqrt x : ℂ) * (-s * (powerWeight (s + 1) x - powerWeight (s + 1) (x + 1)))

private lemma firstWeight_hasDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstWeight s) (firstWeightDeriv s x) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const _
  have houter := powerWeight_deriv s (x := x + 1) (by linarith)
  have hshift : HasDerivAt (fun t : ℝ ↦ powerWeight s (t + 1))
      (-s * powerWeight (s + 1) (x + 1)) x := by
    simpa only [one_smul, Function.comp_def] using houter.scomp x hinner
  have hd := ((Real.hasDerivAt_sqrt hx.ne').ofReal_comp).mul
    ((powerWeight_deriv s hx).sub hshift)
  have he : firstWeightDeriv s x =
      (1 / (2 * Real.sqrt x) : ℝ) * (powerWeight s x - powerWeight s (x + 1)) +
        (Real.sqrt x : ℂ) * (-s * powerWeight (s + 1) x - -s * powerWeight (s + 1) (x + 1)) := by
    unfold firstWeightDeriv
    ring
  rw [he]
  exact hd

private lemma firstWeight_deriv_norm (s : ℂ) (hs : 0 ≤ s.re) {x : ℝ} (hx : 0 < x) :
    ‖firstWeightDeriv s x‖ ≤ weightBound s * x ^ (-s.re - 3 / 2) := by
  have h1 := powerWeight_step s hs hx
  have hp : 0 ≤ (s + 1).re := by simp; linarith
  have h2 := powerWeight_step (s + 1) hp hx
  calc
    _ ≤ ‖(1 / (2 * Real.sqrt x) : ℝ)‖ * (‖s‖ * x ^ (-s.re - 1)) +
          Real.sqrt x * (‖s‖ * (‖s + 1‖ * x ^ (-(s + 1).re - 1))) := by
      unfold firstWeightDeriv
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_real,
        norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
          (Real.sqrt_nonneg _))
    _ = ‖s‖ * (1 / 2 + ‖s + 1‖) * x ^ (-s.re - 3 / 2) := by
      rw [Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow,
        show -(s + 1).re - 1 = -s.re - 2 by simp; ring]
      have e₁ : (x ^ (1 / 2 : ℝ))⁻¹ * x ^ (-s.re - 1) = x ^ (-s.re - 3 / 2) := by
        rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx]
        congr 1
        ring
      have e₂ : x ^ (1 / 2 : ℝ) * x ^ (-s.re - 2) = x ^ (-s.re - 3 / 2) := by
        rw [← Real.rpow_add hx]
        congr 1
        ring
      rw [show 1 / (2 * x ^ (1 / 2 : ℝ)) = (1 / 2) * (x ^ (1 / 2 : ℝ))⁻¹ by ring]
      linear_combination (‖s‖ / 2) * e₁ + (‖s‖ * ‖s + 1‖) * e₂
    _ ≤ _ := by unfold weightBound; gcongr; norm_num

private lemma secondWeight_norm (s : ℂ) (hs : 0 ≤ s.re) (n : ℕ) :
    ‖secondWeight s n‖ ≤ weightBound s * ((n : ℝ) + 1) ^ (-s.re - 3 / 2) := by
  have hx : 0 < (n : ℝ) + 1 := by positivity
  rw [secondWeight, show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring]
  refine step_bound (fun t ht ↦ firstWeight_hasDeriv s (hx.trans_le ht.1)) ?_
  intro t ht
  refine (firstWeight_deriv_norm s hs (hx.trans_le ht.1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)) (by unfold weightBound; positivity)

private lemma secondWeight_differentiable (n : ℕ) :
    Differentiable ℂ (fun s ↦ secondWeight s n) := by
  have hp (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun s ↦ powerWeight s x) :=
    differentiable_id.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hw (x : ℝ) (hx : 0 < x) : Differentiable ℂ (fun s ↦ firstWeight s x) :=
    ((hp x hx).sub (hp (x + 1) (by linarith))).const_mul _
  exact (hw _ (by positivity)).sub (hw _ (by positivity))

private def sqrtN (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)

private def centered (c : ℂ) (n : ℕ) : ℂ := (a n : ℂ) - c * sqrtN n

private def centeredSum (c : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), centered c (j + 1) / sqrtN (j + 1)

private def sqrtDiff (n : ℕ) : ℂ := sqrtN n - sqrtN (n - 1)

private lemma sqrtN_ne {n : ℕ} (hn : 0 < n) : sqrtN n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by exact_mod_cast hn)).ne'

private lemma a_zero : a 0 = 0 := by simp [a]

private lemma a_succ (n : ℕ) : a (n + 1) = a n + f (n + 1) := by
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma norm_a (n : ℕ) : ‖(a n : ℂ)‖ ≤ n := by
  rw [a, Int.cast_sum]
  exact (norm_sum_le _ _).trans (by simp only [norm_f, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel_right, le_refl])

private lemma norm_centered (c : ℂ) (n : ℕ) : ‖centered c n‖ ≤ (1 + ‖c‖) * n := by
  cases n with
  | zero => simp [centered, a_zero, sqrtN]
  | succ n =>
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hsq : Real.sqrt (n + 1 : ℕ) ≤ (n + 1 : ℕ) := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      nlinarith
    have hf := norm_sub_le (a (n + 1) : ℂ) (c * sqrtN (n + 1))
    rw [norm_mul, sqrtN, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hf
    exact hf.trans (by nlinarith [norm_a (n + 1), mul_le_mul_of_nonneg_left hsq (norm_nonneg c)])

private lemma centered_zero (c : ℂ) : centered c 0 = 0 := by simp [centered, a_zero, sqrtN]

private lemma centered_succ_sub (c : ℂ) (n : ℕ) :
    centered c (n + 1) - centered c n = coeff (n + 1) - c * sqrtDiff (n + 1) := by
  simp only [centered, a_succ, Int.cast_add, coeff, sqrtDiff, Nat.add_sub_cancel]
  ring

private lemma centeredSum_eq (c : ℂ) (n : ℕ) :
    centeredSum c n = ∑ k ∈ Icc 1 (n + 1), (a k : ℂ) / sqrtN k - c * (n + 1 : ℕ) := by
  have hsum (j : ℕ) : centered c (j + 1) / sqrtN (j + 1) =
      (a (j + 1) : ℂ) / sqrtN (j + 1) - c := by
    rw [centered, sub_div, mul_div_cancel_right₀ _ (sqrtN_ne (Nat.succ_pos _))]
  simp only [centeredSum, hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [mul_comm c]
  congr 1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]

private lemma centeredSum_tendsto {c : ℂ} (h : Tendsto mean atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ centeredSum c n / (n + 1 : ℕ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ ↦ mean (n + 1) - c) atTop (𝓝 (c - c)) :=
    (h.comp (tendsto_add_atTop_nat 1)).sub_const _
  rw [sub_self] at hs
  refine hs.congr fun n ↦ ?_
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [centeredSum_eq, sub_div, mul_div_cancel_right₀ _ hn]
  unfold mean
  push_cast
  simp only [sqrtN, div_eq_mul_inv]
  ring

private lemma centeredSum_bound {c : ℂ} (h : Tendsto mean atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖centeredSum c n‖ ≤ ε * ((n : ℝ) + 1) + C := by
  have H := (centeredSum_tendsto h).norm.eventually (eventually_lt_nhds (by simpa using hε : ‖(0 : ℂ)‖ < ε))
  obtain ⟨N, hN⟩ := eventually_atTop.mp H
  refine ⟨∑ n ∈ range N, ‖centeredSum c n‖, by positivity, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · have htail := hN n hn
    rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one,
      div_lt_iff₀ (by positivity)] at htail
    exact htail.le.trans (le_add_of_nonneg_right (by positivity))
  · have hi := single_le_sum (f := fun k ↦ ‖centeredSum c k‖)
      (fun _ _ ↦ norm_nonneg _) (mem_range.mpr (Nat.lt_of_not_ge hn))
    exact hi.trans (le_add_of_nonneg_left (by positivity))

private lemma centeredSum_linear_bound {c : ℂ} (h : Tendsto mean atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖centeredSum c n‖ ≤ C * ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hbound⟩ := centeredSum_bound h one_pos
  refine ⟨1 + C, by positivity, fun n ↦ (hbound n).trans ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma summation_by_parts (u S v : ℕ → ℂ) (h0 : S 0 = u 0)
    (hs : ∀ n, S (n + 1) = S n + u (n + 1)) (n : ℕ) :
    ∑ k ∈ range (n + 1), u k * v k =
      (∑ k ∈ range (n + 1), S k * (v k - v (k + 1))) + S n * v (n + 1) := by
  induction n with
  | zero => simp [h0]; ring
  | succ n ih =>
    rw [sum_range_succ (fun k ↦ u k * v k) (n + 1), ih,
      sum_range_succ (fun k ↦ S k * (v k - v (k + 1))) (n + 1), hs n]
    ring

private def sqrtCorrection (n : ℕ) : ℂ := sqrtDiff n - (1 / 2 : ℂ) / sqrtN n

private lemma norm_sqrtCorrection {n : ℕ} (hn : n ≠ 0) :
    ‖sqrtCorrection n‖ ≤ (n : ℝ)⁻¹ := by
  let u := Real.sqrt (n : ℝ)
  let v := Real.sqrt ((n - 1 : ℕ) : ℝ)
  have hu2 : u ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hnv : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hu : 1 ≤ u := by
    change 1 ≤ Real.sqrt (n : ℝ)
    simpa using Real.sqrt_le_sqrt hn1
  have hu0 : 0 < u := by linarith
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have huv : v ≤ u := by
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hprod : (u - v) * (u + v) = 1 := by nlinarith
  have hd : u - v ≤ u⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hu0).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) hv]
  have heq : u - v - (1 / 2 : ℝ) / u = (u - v) ^ 2 / (2 * u) := by
    field_simp
    nlinarith
  have hcast : sqrtCorrection n = ((u - v - (1 / 2 : ℝ) / u : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, norm_real, heq, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (u - v) ^ 2 := div_le_self (by positivity) (by linarith)
    _ ≤ (u⁻¹) ^ 2 := pow_le_pow_left₀ (sub_nonneg.mpr huv) hd 2
    _ = _ := by rw [inv_pow, hu2]

private lemma sqrtCorrection_bigO :
    sqrtCorrection =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((0 : ℝ) - 1) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simpa [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    using norm_sqrtCorrection hn

private lemma sqrtCorrection_summable {s : ℂ} (hs : 0 < s.re) : LSeriesSummable sqrtCorrection s :=
  LSeriesSummable_of_isBigO_rpow hs sqrtCorrection_bigO

private lemma sqrtCorrection_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (LSeries sqrtCorrection) s := by
  refine (LSeries_hasDerivAt ?_).differentiableAt
  have H := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (f := sqrtCorrection) (x := 0) (fun y hy ↦ sqrtCorrection_summable (by simpa using hy))
  exact H.trans_lt (by exact_mod_cast hs)

private def baseSeries (s : ℂ) : ℂ :=
  LSeries sqrtCorrection s + (1 / 2 : ℂ) * riemannZeta (s + 1 / 2)

private lemma baseSeries_differentiableAt {s : ℂ} (hs : 0 < s.re) (hne : s + 1 / 2 ≠ 1) :
    DifferentiableAt ℂ baseSeries s := by
  exact (sqrtCorrection_differentiableAt hs).add
    (((differentiableAt_riemannZeta hne).comp s (differentiableAt_id.add_const _)).const_mul _)

private lemma sqrtDiff_hasSum {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun n : ℕ ↦ sqrtDiff (n + 1) * powerWeight s ((n : ℝ) + 1)) (baseSeries s) := by
  have hs0 : 0 < s.re := by linarith
  have hz : 1 < (s + 1 / 2).re := by simp; linarith
  have hq : HasSum (LSeries.term sqrtCorrection s) (LSeries sqrtCorrection s) :=
    (sqrtCorrection_summable hs0).LSeriesHasSum
  have hq' : HasSum (fun n : ℕ ↦ LSeries.term sqrtCorrection s (n + 1))
      (LSeries sqrtCorrection s) := by
    refine (hasSum_nat_add_iff 1).mpr ?_
    simpa only [sum_range_one, LSeries.term_zero, add_zero] using hq
  let z := s + 1 / 2
  have hsum := (summable_riemannZetaSummand hz).of_norm.hasSum
  rw [tsum_riemannZetaSummand hz] at hsum
  have hsum' : HasSum (fun n : ℕ ↦ riemannZetaSummandHom (ne_zero_of_one_lt_re hz) (n + 1))
      (riemannZeta z) := by
    refine (hasSum_nat_add_iff 1).mpr ?_
    simpa only [sum_range_one, map_zero, add_zero, z] using hsum
  refine (hq'.add (hsum'.mul_left (1 / 2 : ℂ))).congr_fun fun n ↦ ?_
  have hnc : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp : 0 ≤ ((n : ℝ) + 1) := by positivity
  have he : ((n + 1 : ℕ) : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = sqrtN (n + 1) := by
    rw [sqrtN, Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg (n + 1)), ofReal_natCast]
  symm
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  change sqrtCorrection (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s +
    (1 / 2 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-z) = _
  have hpow : ((n + 1 : ℕ) : ℂ) ^ (-z) =
      (((n + 1 : ℕ) : ℂ) ^ s)⁻¹ * (sqrtN (n + 1))⁻¹ := by
    dsimp [z]
    rw [neg_add, Complex.cpow_add _ _ hnc, Complex.cpow_neg, Complex.cpow_neg]
    congr 2
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using he
  rw [hpow, sqrtCorrection, div_eq_mul_inv]
  have hw : powerWeight s ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℂ) ^ s)⁻¹ := by
    simp [powerWeight, Complex.cpow_neg]
  rw [hw]
  ring

private def centeredSeries (c s : ℂ) : ℂ :=
  ∑' n : ℕ, centeredSum c n * secondWeight s n

private lemma shifted_rpow_summable {r : ℝ} (hr : r < -1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ r) := by
  have hinj : Function.Injective (fun n : ℕ ↦ n + 1) := fun _ _ h ↦ Nat.add_right_cancel h
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (Real.summable_nat_rpow.mpr hr).comp_injective hinj

private lemma centeredSeries_term_bound {c s : ℂ} {C r : ℝ}
    (hC : 0 ≤ C) (hB : ∀ n : ℕ, ‖centeredSum c n‖ ≤ C * ((n : ℝ) + 1))
    (hr : 0 ≤ r) (hs : r ≤ s.re) (n : ℕ) :
    ‖centeredSum c n * secondWeight s n‖ ≤
      (C * weightBound s) * ((n : ℝ) + 1) ^ (-r - 1 / 2) := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [norm_mul]
  calc
    _ ≤ (C * ((n : ℝ) + 1)) *
        (weightBound s * ((n : ℝ) + 1) ^ (-s.re - 3 / 2)) :=
      mul_le_mul (hB _) (secondWeight_norm _ (hr.trans hs) _) (norm_nonneg _) (by positivity)
    _ = (C * weightBound s) * ((n : ℝ) + 1) ^ (-s.re - 1 / 2) := by
      have hp := Real.rpow_add hn 1 (-s.re - 3 / 2)
      rw [Real.rpow_one, show (1 : ℝ) + (-s.re - 3 / 2) = -s.re - 1 / 2 by ring] at hp
      rw [mul_mul_mul_comm, ← hp]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith))
        (mul_nonneg hC (by unfold weightBound; positivity))

private lemma centeredSeries_summable {c s : ℂ} (h : Tendsto mean atTop (𝓝 c))
    (hs : 1 / 2 < s.re) : Summable (fun n : ℕ ↦ ‖centeredSum c n * secondWeight s n‖) := by
  obtain ⟨C, hC, hB⟩ := centeredSum_linear_bound h
  refine ((shifted_rpow_summable (r := -s.re - 1 / 2) (by linarith)).mul_left
    (C * weightBound s)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  exact centeredSeries_term_bound hC hB (by linarith) le_rfl

private lemma centeredSeries_differentiableAt {c s : ℂ} (h : Tendsto mean atTop (𝓝 c))
    (hs : 1 / 2 < s.re) : DifferentiableAt ℂ (centeredSeries c) s := by
  obtain ⟨C, hC, hB⟩ := centeredSum_linear_bound h
  let δ : ℝ := (s.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r := s.re - δ
  have hr : 1 / 2 < r := by dsimp [r, δ]; linarith
  let M : ℝ := (‖s‖ + δ) * (2 + ‖s‖ + δ)
  have hM {w : ℂ} (hw : w ∈ ball s δ) : weightBound w ≤ M := by
    have hw' : ‖w - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hn : ‖w‖ ≤ ‖s‖ + δ := (norm_le_norm_sub_add w s).trans (by linarith)
    have hn' : ‖w + 1‖ ≤ ‖s‖ + δ + 1 := (norm_add_le w 1).trans (by simp; linarith)
    unfold weightBound M
    exact mul_le_mul hn (by linarith) (by positivity) (by positivity)
  have hd : DifferentiableOn ℂ (centeredSeries c) (ball s δ) := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ ↦ (C * M) * ((n : ℝ) + 1) ^ (-r - 1 / 2))
      ((shifted_rpow_summable (by linarith : -r - 1 / 2 < -1)).mul_left _) ?_
      isOpen_ball ?_
    · exact fun n ↦ ((secondWeight_differentiable n).const_mul _).differentiableOn
    · intro n w hw
      have hw' : ‖w - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hwr : r ≤ w.re := by
        have hp := Complex.re_le_norm (s - w)
        rw [sub_re, norm_sub_rev] at hp
        dsimp [r]
        linarith
      refine (centeredSeries_term_bound hC hB (by linarith : 0 ≤ r) hwr n).trans ?_
      gcongr
      exact hM hw
  exact hd.differentiableAt (Metric.ball_mem_nhds _ hδ)

private def extension (c s : ℂ) : ℂ := centeredSeries c s + c * baseSeries s

private lemma extension_differentiableOn {c : ℂ} (h : Tendsto mean atTop (𝓝 c)) :
    DifferentiableOn ℂ (extension c) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  change 1 / 2 < s.re at hs
  have hne : s + 1 / 2 ≠ 1 := by
    intro he
    have he' := congrArg Complex.re he
    simp at he'
    linarith
  exact ((centeredSeries_differentiableAt h hs).add
    ((baseSeries_differentiableAt (by linarith) hne).const_mul _)).differentiableWithinAt

private lemma finite_centered_identity (c s : ℂ) (n : ℕ) :
    (∑ j ∈ range (n + 1), (coeff (j + 1) - c * sqrtDiff (j + 1)) *
      powerWeight s ((j : ℝ) + 1)) =
      (∑ j ∈ range (n + 1), centeredSum c j * secondWeight s j) +
        centeredSum c n * firstWeight s ((n : ℝ) + 2) +
        centered c (n + 1) * powerWeight s ((n : ℝ) + 2) := by
  have h₁ := summation_by_parts
    (fun j ↦ coeff (j + 1) - c * sqrtDiff (j + 1)) (fun j ↦ centered c (j + 1))
    (fun j ↦ powerWeight s ((j : ℝ) + 1))
    (by simpa [centered_zero] using centered_succ_sub c 0)
    (fun j ↦ (sub_eq_iff_eq_add.mp (centered_succ_sub c (j + 1))).trans (add_comm _ _)) n
  have h₂ := summation_by_parts
    (fun j ↦ centered c (j + 1) / sqrtN (j + 1)) (centeredSum c)
    (fun j ↦ firstWeight s ((j : ℝ) + 1))
    (by simp [centeredSum])
    (fun j ↦ by rw [centeredSum, sum_range_succ]; rfl) n
  have hadd (j : ℕ) : (↑(j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
  simp only [hadd] at h₁ h₂
  have hpoint (j : ℕ) : centered c (j + 1) / sqrtN (j + 1) *
      firstWeight s ((j : ℝ) + 1) =
      centered c (j + 1) * (powerWeight s ((j : ℝ) + 1) - powerWeight s ((j : ℝ) + 2)) := by
    unfold firstWeight
    rw [show (j : ℝ) + 1 + 1 = (j : ℝ) + 2 by ring]
    have hsq : sqrtN (j + 1) = (Real.sqrt ((j : ℝ) + 1) : ℂ) := by simp [sqrtN]
    rw [← hsq, ← mul_assoc, div_mul_cancel₀ _ (sqrtN_ne (Nat.succ_pos j))]
  simp only [hpoint] at h₂
  change _ = (∑ j ∈ range (n + 1), centeredSum c j * secondWeight s j) +
    centeredSum c n * firstWeight s ((n : ℝ) + 2) at h₂
  rw [h₁, h₂]

private lemma norm_weighted_of_linear {u : ℕ → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ n : ℕ, ‖u n‖ ≤ C * ((n : ℝ) + 1))
    {v : ℝ → ℂ} {D r : ℝ} (hr : r < -1)
    (hv : ∀ x : ℝ, 0 < x → ‖v x‖ ≤ D * x ^ r) :
    Tendsto (fun n : ℕ ↦ u n * v ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hshift : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hrpow := tendsto_rpow_neg_atTop (by linarith : 0 < -(1 + r))
  simp only [neg_neg] at hrpow
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ (1 + r)) atTop (𝓝 0) := hrpow.comp hshift
  have hlim' : Tendsto (fun n : ℕ ↦ (C * D) * ((n : ℝ) + 2) ^ (1 + r)) atTop (𝓝 0) := by
    simpa using hlim.const_mul (C * D)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim'
  have hn : 0 < (n : ℝ) + 2 := by positivity
  rw [norm_mul]
  calc
    _ ≤ (C * ((n : ℝ) + 2)) * (D * ((n : ℝ) + 2) ^ r) := by
      refine mul_le_mul ((hu _).trans ?_) (hv _ hn) (norm_nonneg _) (by positivity)
      gcongr
      norm_num
    _ = _ := by rw [Real.rpow_add hn, Real.rpow_one, mul_mul_mul_comm]

private lemma extension_eq {c s : ℂ} (h : Tendsto mean atTop (𝓝 c)) (hs : 1 < s.re) :
    extension c s = LSeries coeff s := by
  have hhalf : 1 / 2 < s.re := by linarith
  have h₁ := (centeredSeries_summable h hhalf).of_norm.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have h₁' : Tendsto (fun n : ℕ ↦ ∑ j ∈ range (n + 1), centeredSum c j * secondWeight s j)
      atTop (𝓝 (centeredSeries c s)) := h₁
  have h₂ := ((sqrtDiff_hasSum hhalf).mul_left c).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  obtain ⟨C, hC, hB⟩ := centeredSum_linear_bound h
  have h₃ : Tendsto (fun n : ℕ ↦ centeredSum c n * firstWeight s ((n : ℝ) + 2)) atTop (𝓝 0) :=
    norm_weighted_of_linear (D := ‖s‖) (r := -s.re - 1 / 2) hC hB (by linarith)
      (fun _ hx ↦ firstWeight_norm s (by linarith) hx)
  have h₄ : Tendsto (fun n : ℕ ↦ centered c (n + 1) * powerWeight s ((n : ℝ) + 2)) atTop (𝓝 0) :=
    norm_weighted_of_linear (C := 1 + ‖c‖) (D := 1) (r := -s.re) (by positivity)
      (fun n ↦ by simpa using norm_centered c (n + 1))
      (by linarith) (fun _ hx ↦ by rw [powerWeight_norm s hx, one_mul])
  have hsums : HasSum (LSeries.term coeff s) (LSeries coeff s) := (f_summable hs).LSeriesHasSum
  have ht : HasSum (fun n : ℕ ↦ LSeries.term coeff s (n + 1)) (LSeries coeff s) := by
    refine (hasSum_nat_add_iff 1).mpr ?_
    simpa only [sum_range_one, LSeries.term_zero, add_zero] using hsums
  have hsum := ht.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique ?_ hsum
  have hlim := ((h₁'.add h₃).add h₄).add h₂
  simp only [add_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  change ((∑ j ∈ range (n + 1), centeredSum c j * secondWeight s j) +
        centeredSum c n * firstWeight s ((n : ℝ) + 2) +
        centered c (n + 1) * powerWeight s ((n : ℝ) + 2)) +
        (∑ j ∈ range (n + 1), c * (sqrtDiff (j + 1) * powerWeight s ((j : ℝ) + 1))) = _
  rw [← finite_centered_identity c s n, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero j)]
  have hw : powerWeight s ((j : ℝ) + 1) = (((j + 1 : ℕ) : ℂ) ^ s)⁻¹ := by
    simp [powerWeight, Complex.cpow_neg]
  rw [hw, div_eq_mul_inv]
  ring

private def numerator (s : ℂ) : ℂ := riemannZeta (2 * s) * (1 + (2 : ℂ) ^ (-s))

private lemma numerator_differentiableAt {s : ℂ} (hs : 2 * s ≠ 1) :
    DifferentiableAt ℂ numerator s := by
  refine ((differentiableAt_riemannZeta hs).comp s ?_).mul
    ((differentiableAt_const _).add (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num))))
  exact differentiableAt_id.const_mul _

private lemma extension_identity {c : ℂ} (h : Tendsto mean atTop (𝓝 c)) :
    Set.EqOn (fun s ↦ extension c s * L₄ s) numerator {s : ℂ | 1 / 2 < s.re} := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hN : DifferentiableOn ℂ numerator U := by
    intro s hs
    change 1 / 2 < s.re at hs
    refine (numerator_differentiableAt ?_).differentiableWithinAt
    intro he
    have he' := congrArg Complex.re he
    rw [show 2 * s = s + s by ring, add_re, one_re] at he'
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (((extension_differentiableOn h).mul differentiable_L₄.differentiableOn).analyticOnNhd hU)
    (hN.analyticOnNhd hU) (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]; norm_num) ?_
  have hnbhd : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  filter_upwards [hnbhd] with s hs
  change 1 < s.re at hs
  rw [extension_eq h hs]
  exact euler_identity hs

private def pSeries (r : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-r)

private lemma pSeries_antitone {r t : ℝ} (hr : 1 < r) (hrt : r ≤ t) :
    pSeries t ≤ pSeries r := by
  refine Summable.tsum_le_tsum (fun n ↦ Real.rpow_le_rpow_of_exponent_le
    (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by linarith))
    (shifted_rpow_summable (by linarith)) (shifted_rpow_summable (by linarith))

private lemma tendsto_pos_shift {x : ℝ} :
    Tendsto (fun t : ℝ ↦ t + x) (𝓝[>] 0) (𝓝[>] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [zero_add] using h0.add_const x
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
    exact lt_add_of_pos_left x (show 0 < t from ht)

private lemma pSeries_eq {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (x + 1)) = pSeries (1 + x) := by
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) ^ (x + 1))⁻¹
  have hx1 : 1 < x + 1 := by linarith
  have hg : Summable g := (Real.summable_nat_rpow_inv (p := x + 1)).2 hx1
  have h0 : g 0 = 0 := by
    simp only [g, Nat.cast_zero, Real.zero_rpow (by linarith : x + 1 ≠ 0), inv_zero]
  have he : (∑' n, g n) = ∑' n, g (n + 1) := by
    rw [hg.tsum_eq_zero_add, h0, zero_add]
  simp only [one_div]
  change (∑' n, g n) = pSeries (1 + x)
  rw [he]
  refine tsum_congr fun n ↦ ?_
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  change (((n + 1 : ℕ) : ℝ) ^ (x + 1))⁻¹ = ((n : ℝ) + 1) ^ (-(1 + x))
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg hn, add_comm x (1 : ℝ)]

private lemma pSeries_residue :
    Tendsto (fun x : ℝ ↦ x * pSeries (1 + x)) (𝓝[>] 0) (𝓝 1) := by
  have H : Tendsto (fun x : ℝ ↦ (x + 1 - 1) * ∑' n : ℕ, 1 / (n : ℝ) ^ (x + 1))
      (𝓝[>] 0) (𝓝 1) := tendsto_sub_mul_tsum_nat_rpow.comp (tendsto_pos_shift (x := 1))
  refine H.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with x hx
  rw [add_sub_cancel_right, pSeries_eq (show 0 < x from hx)]

private lemma centeredSeries_bound_near {c ρ : ℂ} (h : Tendsto mean atTop (𝓝 c))
    (hρ : 1 / 2 ≤ ρ.re) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, ‖centeredSum c n‖ ≤ ε * ((n : ℝ) + 1) + C)
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖centeredSeries c (ρ + (x : ℂ))‖ ≤
      ((‖ρ‖ + 1) * (3 + ‖ρ‖)) * (ε * pSeries (1 + x) + C * pSeries 2) := by
  let s := ρ + (x : ℂ)
  let M := (‖ρ‖ + 1) * (3 + ‖ρ‖)
  have hs : s.re = ρ.re + x := by simp [s]
  have hs' : 1 / 2 < s.re := by linarith
  have hsn : ‖s‖ ≤ ‖ρ‖ + 1 := (norm_add_le _ _).trans
    (by simp [Complex.norm_real, Real.norm_of_nonneg hx.le, hx1])
  have hsn' : ‖s + 1‖ ≤ ‖ρ‖ + 2 := (norm_add_le _ _).trans (by simp; linarith)
  have hM : weightBound s ≤ M := by
    unfold weightBound M
    exact mul_le_mul hsn (by linarith) (by positivity) (by positivity)
  have hn (n : ℕ) : ‖centeredSum c n * secondWeight s n‖ ≤
      M * (ε * ((n : ℝ) + 1) ^ (-(1 + x)) + C * ((n : ℝ) + 1) ^ (-(2 + x))) := by
    let t := (n : ℝ) + 1
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hw : ‖secondWeight s n‖ ≤ M * t ^ (-(2 + x)) := by
      refine (secondWeight_norm s (by linarith) n).trans ?_
      exact mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
        (Real.rpow_nonneg ht.le _) (by dsimp [M]; positivity)
    rw [norm_mul]
    calc
      _ ≤ (ε * t + C) * (M * t ^ (-(2 + x))) :=
        mul_le_mul (hB n) hw (norm_nonneg _) (by positivity)
      _ = _ := by
        have hr := Real.rpow_add ht 1 (-(2 + x))
        rw [Real.rpow_one, show (1 : ℝ) + -(2 + x) = -(1 + x) by ring] at hr
        change (ε * t + C) * (M * t ^ (-(2 + x))) =
          M * (ε * t ^ (-(1 + x)) + C * t ^ (-(2 + x)))
        rw [hr]
        ring
  have H₁ := (shifted_rpow_summable (r := -(1 + x)) (by linarith)).mul_left ε
  have H₂ := (shifted_rpow_summable (r := -(2 + x)) (by linarith)).mul_left C
  have H := centeredSeries_summable h hs'
  calc
    _ ≤ ∑' n, ‖centeredSum c n * secondWeight s n‖ := norm_tsum_le_tsum_norm H
    _ ≤ ∑' n : ℕ, M * (ε * ((n : ℝ) + 1) ^ (-(1 + x)) + C * ((n : ℝ) + 1) ^ (-(2 + x))) :=
      H.tsum_le_tsum hn ((H₁.add H₂).mul_left M)
    _ = M * (ε * pSeries (1 + x) + C * pSeries (2 + x)) := by
      rw [tsum_mul_left, H₁.tsum_add H₂, tsum_mul_left, tsum_mul_left]
      rfl
    _ ≤ _ := by
      have hh := pSeries_antitone (by norm_num : (1 : ℝ) < 2) (by linarith : 2 ≤ 2 + x)
      dsimp [M]
      gcongr

/-- A vanishing Cesàro remainder has zero Abelian residue along the positive real direction. -/
private lemma centeredSeries_residue {c ρ : ℂ} (h : Tendsto mean atTop (𝓝 c))
    (hρ : 1 / 2 ≤ ρ.re) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) * centeredSeries c (ρ + (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  let M := (‖ρ‖ + 1) * (3 + ‖ρ‖)
  have hM : 0 < M := by dsimp [M]; positivity
  let ε := η / (2 * M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C, hC, hB⟩ := centeredSum_bound h hε
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ht := (((pSeries_residue.const_mul ε).add (hid.mul_const (C * pSeries 2))).const_mul M)
  have hlim : Tendsto (fun x : ℝ ↦ M * (ε * (x * pSeries (1 + x)) + x * (C * pSeries 2)))
      (𝓝[>] 0) (𝓝 (η / 2)) := by
    simp only [mul_one, zero_mul, add_zero] at ht
    convert ht using 1
    dsimp [ε]
    field_simp [hM.ne']
  have hx1 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := hid (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hx1,
    hlim (Iio_mem_nhds (by linarith : η / 2 < η))] with x hx hx1 hη'
  change 0 < x at hx
  rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  refine ((mul_le_mul_of_nonneg_left (centeredSeries_bound_near h hρ hε.le hC hB hx hx1.le) hx.le).trans_lt ?_)
  change M * (ε * (x * pSeries (1 + x)) + x * (C * pSeries 2)) < η at hη'
  calc
    _ = M * (ε * (x * pSeries (1 + x)) + x * (C * pSeries 2)) := by dsimp [M]; ring
    _ < η := hη'

private lemma horizontal_approach (ρ : ℂ) :
    Tendsto (fun x : ℝ ↦ ρ + (x : ℂ)) (𝓝[>] 0) (𝓝 ρ) := by
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [add_zero] using hx.const_add ρ

private lemma extension_residue {c ρ : ℂ} (h : Tendsto mean atTop (𝓝 c))
    (hρ : 1 / 2 ≤ ρ.re) (hi : ρ.im ≠ 0) :
    Tendsto (fun x : ℝ ↦ (x : ℂ) * extension c (ρ + (x : ℂ))) (𝓝[>] 0) (𝓝 0) := by
  have hne : ρ + 1 / 2 ≠ 1 := by
    intro he
    exact hi (by simpa using congrArg Complex.im he)
  have hb : ContinuousAt baseSeries ρ := (baseSeries_differentiableAt (by linarith) hne).continuousAt
  have hs := horizontal_approach ρ
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have H := (centeredSeries_residue h hρ).add (hx.mul ((hb.tendsto.comp hs).const_mul c))
  simp only [zero_mul, add_zero] at H
  refine H.congr fun x ↦ ?_
  simp only [extension, Function.comp_apply, mul_add]

private lemma numerator_ne_zero {ρ : ℂ} (hρ : 1 / 2 ≤ ρ.re) :
    numerator ρ ≠ 0 := by
  have hpow : ‖(2 : ℂ) ^ (-ρ)‖ < 1 := by
    have hw := powerWeight_norm ρ (x := 2) (by norm_num)
    rw [show (2 : ℂ) ^ (-ρ) = powerWeight ρ 2 by norm_num [powerWeight], hw]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine mul_ne_zero (riemannZeta_ne_zero_of_one_le_re ?_) ?_
  · rw [show 2 * ρ = ρ + ρ by ring, add_re]
    linarith
  · intro hh
    have he : (2 : ℂ) ^ (-ρ) = -1 := eq_neg_of_add_eq_zero_right hh
    simp [he] at hpow

/-- A nonreal zero of the Dirichlet beta function obstructs convergence of the mean. -/
private theorem mean_diverges (c : ℂ) : ¬ Tendsto mean atTop (nhds c) := by
  intro h
  obtain ⟨ρ, hρ, hi, hz⟩ := beta_has_nonreal_zero
  let b := 𝓝[>] (0 : ℝ)
  have hpos : ∀ᶠ x : ℝ in b, 0 < x := eventually_mem_nhdsWithin
  have hshift : Tendsto (fun x : ℝ ↦ ρ + (x : ℂ)) b (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨horizontal_approach ρ, ?_⟩
    filter_upwards [hpos] with x hx
    have hxc := Complex.ofReal_ne_zero.mpr hx.ne'
    simpa using hxc
  have hder := (differentiable_L₄ ρ).hasDerivAt.tendsto_slope.comp hshift
  have hq : Tendsto (fun x : ℝ ↦ L₄ (ρ + (x : ℂ)) / (x : ℂ)) b (𝓝 (deriv L₄ ρ)) := by
    refine hder.congr fun x ↦ ?_
    rw [Function.comp_apply, slope_def_field, hz, sub_zero, add_sub_cancel_left]
  have hprod := (extension_residue h hρ hi).mul hq
  simp only [zero_mul] at hprod
  have hlim : Tendsto (fun x : ℝ ↦ numerator (ρ + (x : ℂ))) b (𝓝 0) := by
    refine hprod.congr' ?_
    filter_upwards [hpos] with x hx
    have hx0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hs : ρ + (x : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by
      change 1 / 2 < (ρ + (x : ℂ)).re
      rw [add_re, ofReal_re]
      linarith
    rw [show (x : ℂ) * extension c (ρ + (x : ℂ)) *
        (L₄ (ρ + (x : ℂ)) / (x : ℂ)) = extension c (ρ + (x : ℂ)) *
        L₄ (ρ + (x : ℂ)) by field_simp [hx0]]
    exact extension_identity h hs
  have htwo : 2 * ρ ≠ 1 := by
    intro he
    have he' := congrArg Complex.im he
    rw [show 2 * ρ = ρ + ρ by ring, add_im, one_im] at he'
    exact hi (by linarith)
  have hlim' := (numerator_differentiableAt htwo).continuousAt.tendsto.comp (horizontal_approach ρ)
  exact numerator_ne_zero hρ (tendsto_nhds_unique hlim' hlim)

end Analytics

end OMA.A401408

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a401408.main) := by
  exact OMA.A401408.mean_diverges _
