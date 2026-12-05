import OMAStatements.S_mo_426184

namespace OMA_mo_426184

open MeasureTheory ProbabilityTheory Matrix
open OMA.S_mo_426184

private noncomputable def μX (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

private noncomputable def μK (n : ℕ) (hn : 2 ≤ n) : Measure (PairSubset n × ℝ) :=
  (unifPairMeasure n hn).prod unifUnitMeasure

private noncomputable def μY (n m : ℕ) (hn : 2 ≤ n) : Measure (Fin m → PairSubset n × ℝ) :=
  Measure.pi fun _ : Fin m => μK n hn

private lemma isProb_unifUnit : IsProbabilityMeasure unifUnitMeasure := by
  constructor
  rw [unifUnitMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private lemma isProb_unifPair (n : ℕ) (hn : 2 ≤ n) : IsProbabilityMeasure (unifPairMeasure n hn) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma isProb_μK (n : ℕ) (hn : 2 ≤ n) : IsProbabilityMeasure (μK n hn) := by
  have := isProb_unifPair n hn
  have := isProb_unifUnit
  dsimp [μK]
  infer_instance

private lemma isProb_μY (n m : ℕ) (hn : 2 ≤ n) : IsProbabilityMeasure (μY n m hn) := by
  have := isProb_μK n hn
  dsimp [μY]
  infer_instance

private lemma isProb_μX (n : ℕ) : IsProbabilityMeasure (μX n) := by
  dsimp [μX]
  infer_instance

private lemma map_eval_μX {n : ℕ} (a : Fin n) :
    (μX n).map (Function.eval a) = gaussianReal 0 1 := by
  rw [μX, Measure.pi_map_eval]
  simp

private lemma map_eval_μY {n m : ℕ} (hn : 2 ≤ n) (k : Fin m) :
    (μY n m hn).map (Function.eval k) = μK n hn := by
  have := isProb_μK n hn
  rw [μY, Measure.pi_map_eval]
  simp

private lemma memLp_eval_μX {n : ℕ} (a : Fin n) : MemLp (fun x : Fin n → ℝ => x a) 2 (μX n) := by
  have h : MemLp (id : ℝ → ℝ) 2 ((μX n).map (Function.eval a)) := by
    rw [map_eval_μX]
    simpa using ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact (memLp_map_measure_iff h.aestronglyMeasurable
    (measurable_pi_apply a).aemeasurable).mp h

private lemma integrable_eval_μX {n : ℕ} (a : Fin n) :
    Integrable (fun x : Fin n → ℝ => x a) (μX n) := by
  have := isProb_μX n
  exact (memLp_eval_μX a).integrable one_le_two

private lemma integrable_mul_μX {n : ℕ} (a b : Fin n) :
    Integrable (fun x : Fin n → ℝ => x a * x b) (μX n) :=
  (memLp_eval_μX a).integrable_mul (memLp_eval_μX b)

private lemma integral_eval_μX {n : ℕ} (a : Fin n) : ∫ x, x a ∂μX n = 0 := by
  have h := integral_map (μ := μX n) (measurable_pi_apply a).aemeasurable
    (aestronglyMeasurable_id (μ := (μX n).map (Function.eval a)))
  rw [map_eval_μX] at h
  simpa [ProbabilityTheory.integral_id_gaussianReal] using h.symm

private lemma integral_mul_μX {n : ℕ} (a b : Fin n) :
    ∫ x, x a * x b ∂μX n = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hsq : ∫ r : ℝ, r ^ 2 ∂gaussianReal 0 1 = 1 := by
      have hv := ProbabilityTheory.variance_eq_sub
        (ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      rw [ProbabilityTheory.variance_id_gaussianReal] at hv
      simp only [Pi.pow_apply, id_eq, ProbabilityTheory.integral_id_gaussianReal] at hv
      simpa using hv.symm
    have h := integral_map (μ := μX n) (measurable_pi_apply a).aemeasurable
      ((continuous_pow 2).aestronglyMeasurable (μ := (μX n).map (Function.eval a)))
    rw [map_eval_μX, hsq] at h
    simpa [sq] using h.symm
  · simp only [hab, ↓reduceIte]
    have hind : (fun x : Fin n → ℝ => x a) ⟂ᵢ[μX n] (fun x : Fin n → ℝ => x b) := by
      have hi := ProbabilityTheory.iIndepFun_pi
        (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ => (id : ℝ → ℝ))
        (fun _ => measurable_id.aemeasurable)
      exact hi.indepFun hab
    have hm := hind.integral_mul_eq_mul_integral
      (measurable_pi_apply a).aestronglyMeasurable (measurable_pi_apply b).aestronglyMeasurable
    simpa [Pi.mul_apply, integral_eval_μX] using hm

private lemma pairSubset_eq_pair {n : ℕ} (s : PairSubset n) :
    fstIdx s ≠ sndIdx s ∧ s.1 = {fstIdx s, sndIdx s} := by
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp s.2
  have h1 : fstIdx s = min x y := by
    apply le_antisymm
    · exact le_min (Finset.min'_le _ x (by simp [hEq])) (Finset.min'_le _ y (by simp [hEq]))
    · exact Finset.le_min' _ _ _ fun z hz => by
        rcases Finset.mem_insert.mp (hEq ▸ hz) with rfl | hz'
        · exact min_le_left _ _
        · rw [Finset.mem_singleton.mp hz']; exact min_le_right _ _
  have h2 : sndIdx s = max x y := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun z hz => by
        rcases Finset.mem_insert.mp (hEq ▸ hz) with rfl | hz'
        · exact le_max_left _ _
        · rw [Finset.mem_singleton.mp hz']; exact le_max_right _ _
    · exact max_le (Finset.le_max' _ x (by simp [hEq])) (Finset.le_max' _ y (by simp [hEq]))
  rw [h1, h2, hEq]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨by rw [min_eq_left hlt.le, max_eq_right hlt.le]; exact hxy,
      by rw [min_eq_left hlt.le, max_eq_right hlt.le]⟩
  · exact ⟨by rw [min_eq_right hgt.le, max_eq_left hgt.le]; exact hxy.symm,
      by rw [min_eq_right hgt.le, max_eq_left hgt.le, Finset.pair_comm]⟩

private def wt {n : ℕ} (p : PairSubset n × ℝ) (a : Fin n) : ℝ :=
  (if fstIdx p.1 = a then p.2 else 0) + (if sndIdx p.1 = a then 1 - p.2 else 0)

private lemma xPrime_eq_sum {n m : ℕ} (ω : SampleSpace n m) (k : Fin m) :
    xPrime ω k = ∑ a : Fin n, ω.1 a * wt (ω.2 k) a := by
  simp only [xPrime, wt, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private lemma measurable_wt {n : ℕ} (a : Fin n) : Measurable (fun p : PairSubset n × ℝ => wt p a) := by
  unfold wt
  have h1 : MeasurableSet { p : PairSubset n × ℝ | fstIdx p.1 = a } :=
    (MeasurableSet.of_discrete (s := { s : PairSubset n | fstIdx s = a })).preimage measurable_fst
  have h2 : MeasurableSet { p : PairSubset n × ℝ | sndIdx p.1 = a } :=
    (MeasurableSet.of_discrete (s := { s : PairSubset n | sndIdx s = a })).preimage measurable_fst
  exact (Measurable.ite h1 measurable_snd measurable_const).add
    (Measurable.ite h2 (measurable_const.sub measurable_snd) measurable_const)

private lemma ae_mem_Icc_μK {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ p ∂μK n hn, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  have := isProb_unifPair n hn
  have := isProb_unifUnit
  rw [μK, Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
  exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Icc

private lemma ae_wt_bound_μY {n m : ℕ} (hn : 2 ≤ n) (k : Fin m) (a : Fin n) :
    ∀ᵐ y ∂μY n m hn, ‖wt (y k) a‖ ≤ 1 := by
  have hmem : ∀ᵐ y ∂μY n m hn, (y k).2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← ae_map_iff (measurable_pi_apply k).aemeasurable (measurableSet_Icc.preimage measurable_snd),
      map_eval_μY]
    exact ae_mem_Icc_μK hn
  filter_upwards [hmem] with y hy
  have hne := (pairSubset_eq_pair (y k).1).1
  unfold wt
  rw [Real.norm_eq_abs]
  split_ifs with h1 h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [add_zero, abs_of_nonneg hy.1]; exact hy.2
  · rw [zero_add, abs_of_nonneg (sub_nonneg.mpr hy.2)]; linarith [hy.1]
  · simp

private lemma integrable_wt_μY {n m : ℕ} (hn : 2 ≤ n) (k : Fin m) (a : Fin n) :
    Integrable (fun y => wt (y k) a) (μY n m hn) := by
  have := isProb_μY n m hn
  exact Integrable.of_bound
    ((measurable_wt a).comp (measurable_pi_apply k)).aestronglyMeasurable 1 (ae_wt_bound_μY hn k a)

private lemma integrable_wt_mul_μY {n m : ℕ} (hn : 2 ≤ n) (k ℓ : Fin m) (a b : Fin n) :
    Integrable (fun y => wt (y k) a * wt (y ℓ) b) (μY n m hn) := by
  have := isProb_μY n m hn
  refine Integrable.of_bound
    ((((measurable_wt a).comp (measurable_pi_apply k)).mul
      ((measurable_wt b).comp (measurable_pi_apply ℓ))).aestronglyMeasurable) 1 ?_
  filter_upwards [ae_wt_bound_μY hn k a, ae_wt_bound_μY hn ℓ b] with y h1 h2
  rw [norm_mul]
  exact mul_le_one₀ h1 (norm_nonneg _) h2

private lemma integral_unifUnit_id : ∫ t, t ∂unifUnitMeasure = (1 : ℝ) / 2 := by
  rw [unifUnitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num

private lemma integral_unifUnit_sub : ∫ t, (1 - t) ∂unifUnitMeasure = (1 : ℝ) / 2 := by
  rw [unifUnitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1)]
  norm_num

private lemma integral_unifUnit_diag : ∫ t, (t ^ 2 + (1 - t) ^ 2) ∂unifUnitMeasure = (2 : ℝ) / 3 := by
  rw [unifUnitMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have h : (fun t : ℝ => t ^ 2 + (1 - t) ^ 2) = fun t => 2 * t ^ 2 - 2 * t + 1 := by
    ext t; ring
  have h1 : IntervalIntegrable (fun t : ℝ => 2 * t ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ => 2 * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [h, intervalIntegral.integral_add (h1.sub h2) (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

private lemma card_pairSubset (n : ℕ) : Fintype.card (PairSubset n) = n.choose 2 := by
  let e : PairSubset n ≃ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) :=
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

private lemma card_pairSubset_mem {n : ℕ} (a : Fin n) :
    (Finset.univ.filter fun s : PairSubset n => a ∈ s.1).card = n - 1 := by
  have hbij : (Finset.univ.filter fun s : PairSubset n => a ∈ s.1).card =
      (Finset.univ.erase a : Finset (Fin n)).card := by
    symm
    refine Finset.card_bij (fun b hb => ⟨{a, b}, Finset.card_pair (Finset.mem_erase.mp hb).1.symm⟩)
      ?_ ?_ ?_
    · intro b hb; simp
    · intro b1 hb1 b2 hb2 hEq
      have hset : ({a, b1} : Finset (Fin n)) = {a, b2} := congrArg Subtype.val hEq
      have hmem : b1 ∈ ({a, b2} : Finset (Fin n)) := hset ▸ by simp
      rcases Finset.mem_insert.mp hmem with hba | hb12
      · exact absurd hba (Finset.mem_erase.mp hb1).1
      · exact Finset.mem_singleton.mp hb12
    · intro s hs
      have ha : a ∈ s.1 := (Finset.mem_filter.mp hs).2
      obtain ⟨hne, hpair⟩ := pairSubset_eq_pair s
      rw [hpair] at ha
      rcases Finset.mem_insert.mp ha with ha1 | ha2
      · refine ⟨sndIdx s, Finset.mem_erase.mpr ⟨ha1 ▸ hne.symm, Finset.mem_univ _⟩,
          Subtype.ext ?_⟩
        dsimp only
        rw [hpair, ha1]
      · have ha2' : a = sndIdx s := Finset.mem_singleton.mp ha2
        refine ⟨fstIdx s, Finset.mem_erase.mpr ⟨ha2' ▸ hne, Finset.mem_univ _⟩,
          Subtype.ext ?_⟩
        dsimp only
        rw [hpair, ha2', Finset.pair_comm]
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]

private lemma integral_wt_μK {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∫ p, wt p a ∂μK n hn = 1 / (n : ℝ) := by
  have := isProb_unifPair n hn
  have := isProb_unifUnit
  have := isProb_μK n hn
  have hint : Integrable (fun p => wt p a) (μK n hn) := by
    refine Integrable.of_bound (measurable_wt a).aestronglyMeasurable 1 ?_
    filter_upwards [ae_mem_Icc_μK hn] with p hp
    have hne := (pairSubset_eq_pair p.1).1
    unfold wt
    rw [Real.norm_eq_abs]
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [add_zero, abs_of_nonneg hp.1]; exact hp.2
    · rw [zero_add, abs_of_nonneg (sub_nonneg.mpr hp.2)]; linarith [hp.1]
    · simp
  rw [μK, integral_prod _ hint]
  have hinner : ∀ s : PairSubset n,
      ∫ t, wt (s, t) a ∂unifUnitMeasure = if a ∈ s.1 then (1 : ℝ) / 2 else 0 := by
    intro s
    obtain ⟨hne, hpair⟩ := pairSubset_eq_pair s
    unfold wt
    rw [hpair]
    by_cases h1 : fstIdx s = a
    · have h2 : sndIdx s ≠ a := fun h => hne (h1.trans h.symm)
      simp only [h1, h2, ↓reduceIte, add_zero, Finset.mem_insert, true_or]
      exact integral_unifUnit_id
    · by_cases h2 : sndIdx s = a
      · simp only [h1, h2, ↓reduceIte, zero_add, Finset.mem_insert, Finset.mem_singleton, or_true]
        exact integral_unifUnit_sub
      · have hnot : a ∉ ({fstIdx s, sndIdx s} : Finset (Fin n)) := by
          simp [Ne.symm h1, Ne.symm h2]
        simp [h1, h2, hnot]
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ s : PairSubset n,
      (unifPairMeasure n hn).real {s} = ((n.choose 2 : ℝ))⁻¹ := by
    intro s
    have : Nonempty (PairSubset n) :=
      ⟨⟨{⟨0, by omega⟩, ⟨1, by omega⟩}, Finset.card_pair (by simp [Fin.ext_iff])⟩⟩
    rw [Measure.real, unifPairMeasure,
      PMF.toMeasure_apply_singleton _ s (measurableSet_singleton s),
      PMF.uniformOfFintype_apply, card_pairSubset, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, card_pairSubset_mem]
  have h2ch : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    exact_mod_cast hnat
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : (n.choose 2 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2ch
    exact mul_ne_zero hn0 hnm1 h2ch.symm
  field_simp [hn0, hch0]
  linarith

private lemma covMatrix_entry {n m : ℕ} (hn : 2 ≤ n) (k ℓ : Fin m) :
    covMatrix n m hn k ℓ = if k = ℓ then (2 : ℝ) / 3 else 1 / (n : ℝ) := by
  have := isProb_unifPair n hn
  have := isProb_unifUnit
  have := isProb_μK n hn
  have := isProb_μY n m hn
  have := isProb_μX n
  have hprob : probMeasure n m hn = (μX n).prod (μY n m hn) := rfl
  have hmean : ∀ j : Fin m, ∫ ω, xPrime ω j ∂probMeasure n m hn = 0 := by
    intro j
    simp_rw [xPrime_eq_sum]
    rw [hprob, integral_finsetSum _ fun a _ =>
      (integrable_eval_μX a).mul_prod (integrable_wt_μY hn j a)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_prod_mul (f := fun x : Fin n → ℝ => x a)
      (g := fun y : Fin m → PairSubset n × ℝ => wt (y j) a), integral_eval_μX, zero_mul]
  rw [covMatrix, Matrix.of_apply]
  simp only [covariance, hmean, sub_zero]
  have hexp : ∀ ω : SampleSpace n m,
      xPrime ω k * xPrime ω ℓ =
        ∑ a : Fin n, ∑ b : Fin n, (ω.1 a * ω.1 b) * (wt (ω.2 k) a * wt (ω.2 ℓ) b) := by
    intro ω
    rw [xPrime_eq_sum, xPrime_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexp]
  rw [hprob, integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (integrable_mul_μX a b).mul_prod (integrable_wt_mul_μY hn k ℓ a b)]
  have hstep : ∀ a : Fin n,
      ∫ ω, (∑ b : Fin n, (ω.1 a * ω.1 b) * (wt (ω.2 k) a * wt (ω.2 ℓ) b)) ∂(μX n).prod (μY n m hn) =
        ∫ y, wt (y k) a * wt (y ℓ) a ∂μY n m hn := by
    intro a
    rw [integral_finsetSum _ fun b _ =>
      (integrable_mul_μX a b).mul_prod (integrable_wt_mul_μY hn k ℓ a b)]
    have hprod : ∀ b : Fin n,
        ∫ ω, (ω.1 a * ω.1 b) * (wt (ω.2 k) a * wt (ω.2 ℓ) b) ∂(μX n).prod (μY n m hn) =
          (∫ x, x a * x b ∂μX n) * ∫ y, wt (y k) a * wt (y ℓ) b ∂μY n m hn := fun b =>
      integral_prod_mul (f := fun x : Fin n → ℝ => x a * x b)
        (g := fun y : Fin m → PairSubset n × ℝ => wt (y k) a * wt (y ℓ) b)
    simp only [hprod, integral_mul_μX, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hstep]
  by_cases hkl : k = ℓ
  · subst hkl
    simp only [↓reduceIte]
    rw [← integral_finsetSum _ fun a _ => integrable_wt_mul_μY hn k k a a]
    have hdiag_pt : ∀ y : Fin m → PairSubset n × ℝ,
        ∑ a : Fin n, wt (y k) a * wt (y k) a = (y k).2 ^ 2 + (1 - (y k).2) ^ 2 := by
      intro y
      have hne := (pairSubset_eq_pair (y k).1).1
      have hterm : ∀ a : Fin n,
          wt (y k) a * wt (y k) a =
            (if fstIdx (y k).1 = a then (y k).2 ^ 2 else 0) +
            (if sndIdx (y k).1 = a then (1 - (y k).2) ^ 2 else 0) := by
        intro a
        unfold wt
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hne
        · ring
        · ring
        · ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hdiag_pt]
    have hmap1 : ∫ y, ((y k).2 ^ 2 + (1 - (y k).2) ^ 2) ∂μY n m hn =
        ∫ p, (p.2 ^ 2 + (1 - p.2) ^ 2) ∂μK n hn := by
      have hm := integral_map (μ := μY n m hn) (measurable_pi_apply k).aemeasurable
        (f := fun p : PairSubset n × ℝ => p.2 ^ 2 + (1 - p.2) ^ 2)
        (((measurable_snd.pow_const 2).add
          ((measurable_const.sub measurable_snd).pow_const 2)).aestronglyMeasurable)
      rw [map_eval_μY] at hm
      exact hm.symm
    rw [hmap1, μK]
    have hconst : ∫ p : PairSubset n × ℝ, (1 : ℝ) * (p.2 ^ 2 + (1 - p.2) ^ 2) ∂
        (unifPairMeasure n hn).prod unifUnitMeasure = (2 : ℝ) / 3 := by
      rw [integral_prod_mul (f := fun _ : PairSubset n => (1 : ℝ))
          (g := fun t : ℝ => t ^ 2 + (1 - t) ^ 2),
        integral_const, probReal_univ, one_smul, one_mul, integral_unifUnit_diag]
    simpa using hconst
  · simp only [hkl, ↓reduceIte]
    have hoff : ∀ a : Fin n, ∫ y, wt (y k) a * wt (y ℓ) a ∂μY n m hn = (1 / (n : ℝ)) ^ 2 := by
      intro a
      have hind : (fun y : Fin m → PairSubset n × ℝ => wt (y k) a) ⟂ᵢ[μY n m hn]
          (fun y : Fin m → PairSubset n × ℝ => wt (y ℓ) a) := by
        have hi := ProbabilityTheory.iIndepFun_pi
          (μ := fun _ : Fin m => μK n hn) (X := fun _ p => wt p a)
          (fun _ => (measurable_wt a).aemeasurable)
        exact hi.indepFun hkl
      have hmul := hind.integral_mul_eq_mul_integral
        ((measurable_wt a).comp (measurable_pi_apply k)).aestronglyMeasurable
        ((measurable_wt a).comp (measurable_pi_apply ℓ)).aestronglyMeasurable
      have hsingle : ∀ j : Fin m, ∫ y, wt (y j) a ∂μY n m hn = 1 / (n : ℝ) := by
        intro j
        have hm := integral_map (μ := μY n m hn) (measurable_pi_apply j).aemeasurable
          (measurable_wt a).aestronglyMeasurable
        rw [map_eval_μY, integral_wt_μK] at hm
        exact hm.symm
      simpa only [Pi.mul_apply, hsingle k, hsingle ℓ, sq] using hmul
    simp_rw [hoff, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]

private lemma spectrum_of_entry {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : ∀ k ℓ, C k ℓ = if k = ℓ then (2 : ℝ) / 3 else 1 / (n : ℝ)) :
    IsGreatest (eigenvalueSet C) ((2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ)) ∧
    (2 ≤ m → IsLeast (eigenvalueSet C) ((2 : ℝ) / 3 - 1 / (n : ℝ))) ∧
    ∃ hH : C.IsHermitian,
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hH.eigenvalues =
        (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) ∧
      (2 ≤ m →
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) hH.eigenvalues =
          (2 : ℝ) / 3 - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmulVec : ∀ (v : Fin m → ℝ) (k : Fin m),
      (C *ᵥ v) k = ((2 : ℝ) / 3 - 1 / (n : ℝ)) * v k + (1 / (n : ℝ)) * ∑ ℓ, v ℓ := by
    intro v k
    simp only [Matrix.mulVec, dotProduct, hC]
    have hsplit : ∀ ℓ : Fin m,
        (if k = ℓ then (2 : ℝ) / 3 else 1 / (n : ℝ)) * v ℓ =
          (if k = ℓ then ((2 : ℝ) / 3 - 1 / (n : ℝ)) * v ℓ else 0) + (1 / (n : ℝ)) * v ℓ := by
      intro ℓ; split_ifs <;> ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ← Finset.mul_sum]
  have heig_mem : ∀ μ ∈ eigenvalueSet C,
      μ = (2 : ℝ) / 3 - 1 / (n : ℝ) ∨ μ = (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) := by
    rintro μ ⟨v, hv0, hv⟩
    by_cases hS : ∑ ℓ, v ℓ = 0
    · left
      have ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv0
      have h1 := congrFun hv k
      rw [hmulVec, hS, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at h1
      exact (mul_right_cancel₀ hk h1).symm
    · right
      have hsum := congrArg (fun f : Fin m → ℝ => ∑ k, f k) hv
      simp_rw [hmulVec, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      have hfac : (((2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ)) - μ) * ∑ ℓ, v ℓ = 0 := by
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hcoef : ((2 : ℝ) / 3 - 1 / (n : ℝ)) + (m : ℝ) * (1 / (n : ℝ)) =
            (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) := by field_simp [hn0]; ring
        linear_combination hsum - hcoef * ∑ ℓ, v ℓ
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hS)).symm
  have hle_eig : (2 : ℝ) / 3 - 1 / (n : ℝ) ≤ (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have : (0 : ℝ) ≤ (m : ℝ) / (n : ℝ) := div_nonneg hm0 hn_pos.le
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hdiff : ((2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ)) - ((2 : ℝ) / 3 - 1 / (n : ℝ)) =
        (m : ℝ) / (n : ℝ) := by field_simp [hn0]; ring
    linarith
  have hmax_mem : (2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ) ∈ eigenvalueSet C := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, by omega⟩
      norm_num at this
    · ext k
      rw [hmulVec, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn0]
      ring
  have hgreatest : IsGreatest (eigenvalueSet C) ((2 : ℝ) / 3 + ((m : ℝ) - 1) / (n : ℝ)) := by
    refine ⟨hmax_mem, fun μ hμ => ?_⟩
    rcases heig_mem μ hμ with rfl | rfl
    · exact hle_eig
    · exact le_rfl
  have hmin_mem : 2 ≤ m → (2 : ℝ) / 3 - 1 / (n : ℝ) ∈ eigenvalueSet C := by
    intro hm2
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let v : Fin m → ℝ := fun k => if k = i0 then 1 else if k = i1 then -1 else 0
    have hv0 : v ≠ 0 := by
      intro h0
      have := congrFun h0 i0
      simp [v] at this
    have hvsum : ∑ ℓ, v ℓ = 0 := by
      have h1 : ∀ ℓ : Fin m, v ℓ = (if ℓ = i0 then (1 : ℝ) else 0) + (if ℓ = i1 then -1 else 0) := by
        intro ℓ
        dsimp [v]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hi01
        · ring
        · ring
        · ring
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    refine ⟨v, hv0, ?_⟩
    ext k
    rw [hmulVec, hvsum, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
  have hleast : 2 ≤ m → IsLeast (eigenvalueSet C) ((2 : ℝ) / 3 - 1 / (n : ℝ)) := by
    intro hm2
    refine ⟨hmin_mem hm2, fun μ hμ => ?_⟩
    rcases heig_mem μ hμ with rfl | rfl
    · exact le_rfl
    · exact hle_eig
  have hH : C.IsHermitian := by
    ext k ℓ
    simp [Matrix.conjTranspose_apply, hC, eq_comm]
  have hrange : ∀ μ, μ ∈ eigenvalueSet C ↔ ∃ j : Fin m, hH.eigenvalues j = μ := by
    intro μ
    constructor
    · rintro ⟨v, hv0, hv⟩
      let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
      have hx0 : x ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
      have hex : ∃ j : Fin m, inner ℝ (hH.eigenvectorBasis j) x ≠ 0 := by
        by_contra hall
        push Not at hall
        have := hH.eigenvectorBasis.sum_repr' x
        simp only [hall, zero_smul, Finset.sum_const_zero] at this
        exact hx0 this.symm
      obtain ⟨j, hj⟩ := hex
      refine ⟨j, ?_⟩
      let bj : Fin m → ℝ := (hH.eigenvectorBasis j).ofLp
      have hinner_eq : inner ℝ (hH.eigenvectorBasis j) x = bj ⬝ᵥ v := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [x, bj, dotProduct_comm]
      have hne_dot : bj ⬝ᵥ v ≠ 0 := hinner_eq ▸ hj
      have hsymm : bj ⬝ᵥ (C *ᵥ v) = (C *ᵥ bj) ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        have hT : Cᵀ = C := by ext k ℓ; simp [hC, eq_comm]
        rw [hT]
      have h1 : bj ⬝ᵥ (C *ᵥ v) = μ * (bj ⬝ᵥ v) := by
        rw [hv, dotProduct_smul, smul_eq_mul]
      have h2 : (C *ᵥ bj) ⬝ᵥ v = hH.eigenvalues j * (bj ⬝ᵥ v) := by
        rw [hH.mulVec_eigenvectorBasis j, smul_dotProduct, smul_eq_mul]
      exact mul_right_cancel₀ hne_dot (by linarith)
    · rintro ⟨j, rfl⟩
      refine ⟨(hH.eigenvectorBasis j).ofLp, ?_, hH.mulVec_eigenvectorBasis j⟩
      intro h0
      exact hH.eigenvectorBasis.orthonormal.ne_zero j (WithLp.ofLp_injective 2 h0)
  refine ⟨hgreatest, hleast, hH, ?_, ?_⟩
  · apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => hgreatest.2 ((hrange _).mpr ⟨j, rfl⟩)
    · obtain ⟨j, hj⟩ := (hrange _).mp hgreatest.1
      exact hj ▸ Finset.le_sup' hH.eigenvalues (Finset.mem_univ j)
  · intro hm2
    apply le_antisymm
    · obtain ⟨j, hj⟩ := (hrange _).mp (hleast hm2).1
      exact hj ▸ Finset.inf'_le hH.eigenvalues (Finset.mem_univ j)
    · exact Finset.le_inf' _ _ fun j _ => (hleast hm2).2 ((hrange _).mpr ⟨j, rfl⟩)

end OMA_mo_426184

theorem OMA.solution : type_of% @OMA.S_mo_426184.main := by
  intro n m hn hm
  have hC := OMA_mo_426184.covMatrix_entry (m := m) hn
  exact ⟨hC, OMA_mo_426184.spectrum_of_entry hn hm hC⟩
