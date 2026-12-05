import OMAStatements.S_mo_395569

open MeasureTheory Set Filter

namespace OMA.P_mo_395569

open OMA.S_mo_395569

section Geometry

private noncomputable def a (k : ℕ) : ℝ := (5 / 4 : ℝ) * (1 / 2 : ℝ) ^ k

private noncomputable def b (k : ℕ) : ℝ := (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k

private noncomputable def L (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k

private def I (k : ℕ) : Set ℝ := Set.Ioo (a k) (b k)

private def Ω : Set ℝ := ⋃ k : ℕ, I k

private lemma pow_half_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity

private lemma L_pos (k : ℕ) : 0 < L k := by
  unfold L
  positivity

private lemma b_sub_a (k : ℕ) : b k - a k = L k := by
  unfold a b L
  ring

private lemma a_lt_b (k : ℕ) : a k < b k := by
  linarith [b_sub_a k, L_pos k]

private lemma L_le_quarter (k : ℕ) : L k ≤ 1 / 4 := by
  unfold L
  have h : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma L_le_of_le {K k : ℕ} (h : K ≤ k) : L k ≤ L K := by
  unfold L
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

private lemma L_tendsto_zero : Tendsto L atTop (nhds 0) := by
  have h : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h' : Tendsto (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) atTop (nhds ((1 / 4 : ℝ) * 0)) :=
    h.const_mul (1 / 4 : ℝ)
  rw [mul_zero] at h'
  exact h'

private lemma b_lt_a_of_lt {k m : ℕ} (h : k < m) : b m < a k := by
  unfold a b
  have hm : k + 1 ≤ m := h
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hpow' : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [pow_succ']
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_half_pos k
  linarith

private lemma I_disjoint : Pairwise (fun k m => Disjoint (I k) (I m)) := by
  intro k m hne
  rw [Set.disjoint_left]
  intro x hxk hxm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hxk.1, hxm.2, b_lt_a_of_lt hlt]
  · linarith [hxm.1, hxk.2, b_lt_a_of_lt hgt]

private lemma I_subset_Ω (k : ℕ) : I k ⊆ Ω :=
  Set.subset_iUnion I k

private lemma a_notMem_Ω (k : ℕ) : a k ∉ Ω := by
  intro hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · linarith [hxm.2, b_lt_a_of_lt hlt]
  · linarith [hxm.1]
  · linarith [hxm.1, b_lt_a_of_lt hgt, a_lt_b k]

private lemma b_notMem_Ω (k : ℕ) : b k ∉ Ω := by
  intro hx
  rcases Set.mem_iUnion.mp hx with ⟨m, hxm⟩
  rcases lt_trichotomy k m with hlt | rfl | hgt
  · linarith [hxm.2, b_lt_a_of_lt hlt, a_lt_b k]
  · linarith [hxm.2]
  · linarith [hxm.1, b_lt_a_of_lt hgt]

private lemma Ω_isOpen : IsOpen Ω :=
  isOpen_iUnion fun _ => isOpen_Ioo

private lemma Ω_subset_Ioo : Ω ⊆ Set.Ioo (0 : ℝ) 2 := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_half_pos k
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · unfold I a at hxk
    linarith [hxk.1]
  · unfold I b at hxk
    linarith [hxk.2]

private lemma Ω_isBounded : Bornology.IsBounded Ω :=
  (Metric.isBounded_Ioo (0 : ℝ) 2).subset Ω_subset_Ioo

private lemma Ω_nonempty : Ω.Nonempty := by
  refine ⟨(11 / 8 : ℝ), I_subset_Ω 0 ?_⟩
  constructor <;> norm_num [a, b]

private lemma isFiniteMeasure_Ω : IsFiniteMeasure (volume.restrict Ω) := by
  constructor
  rw [Measure.restrict_apply_univ]
  calc
    volume Ω ≤ volume (Set.Ioo (0 : ℝ) 2) := measure_mono Ω_subset_Ioo
    _ = ENNReal.ofReal (2 - 0) := Real.volume_Ioo
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma volume_Ω_toReal_le : (volume Ω).toReal ≤ 2 := by
  have h1 : volume Ω ≤ volume (Set.Ioo (0 : ℝ) 2) := measure_mono Ω_subset_Ioo
  have h2 : volume (Set.Ioo (0 : ℝ) 2) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioo]
    norm_num
  rw [h2] at h1
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  simpa using h3

end Geometry

section L2Helpers

private lemma L2_norm_sq (f : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f‖ ^ 2 = ∫ x in Ω, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  congr 1
  ext x
  simp [sq]

private lemma L2_norm_sub_sq (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ‖f - g‖ ^ 2 = ∫ x in Ω, (f x - g x) ^ 2 := by
  rw [L2_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx, Pi.sub_apply]

private lemma memLp_of_bounded_measurable {f : ℝ → ℝ} (hm : Measurable f)
    (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  exact MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

private lemma memLp_testFun {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ) :
    MemLp φ 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  obtain ⟨C, hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  exact MemLp.of_bound hφ.1.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma memLp_deriv_testFun {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ) :
    MemLp (deriv φ) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  have hcont : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv φ) := hφ.2.1.deriv
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integrable_sq_testFun {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ) :
    IntegrableOn (fun x => (φ x) ^ 2) Ω volume := by
  have h := (memLp_testFun hφ).integrable_sq
  simpa [IntegrableOn] using h

private lemma integrable_sq_deriv_testFun {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ) :
    IntegrableOn (fun x => (deriv φ x) ^ 2) Ω volume := by
  have h := (memLp_deriv_testFun hφ).integrable_sq
  simpa [IntegrableOn] using h

private lemma L2_dist_sq_toLp {f : Lp ℝ 2 (volume.restrict Ω)} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict Ω)) :
    ‖f - hg.toLp g‖ ^ 2 = ∫ x in Ω, (f x - g x) ^ 2 := by
  rw [L2_norm_sub_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

private lemma L2_toLp_sub_norm_sq {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x in Ω, (f x - g x) ^ 2 := by
  rw [L2_norm_sub_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

end L2Helpers

section NonCompactH1

private noncomputable def basisFun (k : ℕ) : ℝ → ℝ :=
  Set.indicator (I k) (fun _ => (Real.sqrt (L k))⁻¹)

private lemma memLp_basisFun (k : ℕ) : MemLp (basisFun k) 2 (volume.restrict Ω) := by
  refine memLp_of_bounded_measurable
    (measurable_const.indicator measurableSet_Ioo) (Real.sqrt (L k))⁻¹ fun x => ?_
  by_cases hx : x ∈ I k
  · simp [basisFun, hx, abs_of_nonneg (Real.sqrt_nonneg _)]
  · simp [basisFun, hx, inv_nonneg.mpr (Real.sqrt_nonneg _)]

private noncomputable def basisLp (k : ℕ) : Lp ℝ 2 (volume.restrict Ω) :=
  (memLp_basisFun k).toLp (basisFun k)

private lemma integral_sq_basisFun (k : ℕ) : ∫ x in Ω, (basisFun k x) ^ 2 = 1 := by
  have h1 : (fun x => (basisFun k x) ^ 2) =
      Set.indicator (I k) (fun _ => (L k)⁻¹) := by
    ext x
    by_cases hx : x ∈ I k
    · simp only [basisFun, Set.indicator_of_mem hx, inv_pow, Real.sq_sqrt (le_of_lt (L_pos k))]
    · simp only [basisFun, Set.indicator_of_notMem hx, sq, mul_zero]
  have hIm : MeasurableSet (I k) := measurableSet_Ioo
  rw [h1, setIntegral_indicator hIm, Set.inter_eq_right.mpr (I_subset_Ω k)]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  unfold I
  rw [Real.volume_Ioo, b_sub_a, ENNReal.toReal_ofReal (le_of_lt (L_pos k))]
  exact mul_inv_cancel₀ (ne_of_gt (L_pos k))

private lemma basisLp_norm_sq (k : ℕ) : ‖basisLp k‖ ^ 2 = 1 := by
  rw [L2_norm_sq]
  have hcongr : ∫ x in Ω, (basisLp k x) ^ 2 = ∫ x in Ω, (basisFun k x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_basisFun k).coeFn_toLp] with x hx
    unfold basisLp
    rw [hx]
  rw [hcongr, integral_sq_basisFun]

private lemma basisLp_weakDeriv (k : ℕ) : IsWeakDeriv Ω (basisLp k) 0 := by
  intro φ hφ
  have hzero : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ x = 0 := by
    have hcongr : ∫ x in Ω, (0 : Lp ℝ 2 (volume.restrict Ω)) x * φ x = ∫ _x in Ω, (0 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [hcongr, integral_zero]
  rw [hzero, neg_zero]
  have hcongr : ∫ x in Ω, basisLp k x * deriv φ x = ∫ x in Ω, basisFun k x * deriv φ x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_basisFun k).coeFn_toLp] with x hx
    unfold basisLp
    rw [hx]
  rw [hcongr]
  have hind : (fun x => basisFun k x * deriv φ x) =
      Set.indicator (I k) (fun x => (Real.sqrt (L k))⁻¹ * deriv φ x) := by
    ext x
    by_cases hx : x ∈ I k <;> simp [basisFun, hx]
  have hIm : MeasurableSet (I k) := measurableSet_Ioo
  rw [hind, setIntegral_indicator hIm, Set.inter_eq_right.mpr (I_subset_Ω k)]
  rw [integral_const_mul]
  have hIoo : ∫ x in I k, deriv φ x = ∫ x in a k..b k, deriv φ x := by
    rw [intervalIntegral.integral_of_le (le_of_lt (a_lt_b k)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rfl
  rw [hIoo]
  have hftc : ∫ x in a k..b k, deriv φ x = φ (b k) - φ (a k) := by
    refine intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.1.differentiable (by simp) x) ?_
    exact (hφ.1.continuous_deriv (by simp)).intervalIntegrable _ _
  rw [hftc]
  have ha0 : φ (a k) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => a_notMem_Ω k (hφ.2.2 hm)
  have hb0 : φ (b k) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => b_notMem_Ω k (hφ.2.2 hm)
  rw [ha0, hb0, sub_self, mul_zero]

private noncomputable def basisH1 (k : ℕ) : H1 Ω :=
  ⟨basisLp k, 0, basisLp_weakDeriv k⟩

private lemma basisH1_norm_le_one (k : ℕ) : h1Norm (basisH1 k) ≤ 1 := by
  unfold h1Norm basisH1
  rw [basisLp_norm_sq k, norm_zero]
  norm_num

private lemma basisLp_dist {k m : ℕ} (hkm : k ≠ m) :
    dist (basisLp k) (basisLp m) = Real.sqrt 2 := by
  rw [dist_eq_norm]
  have hsq : ‖basisLp k - basisLp m‖ ^ 2 = 2 := by
    unfold basisLp
    rw [L2_toLp_sub_norm_sq (memLp_basisFun k) (memLp_basisFun m)]
    have hpt : ∀ x, (basisFun k x - basisFun m x) ^ 2 =
        (basisFun k x) ^ 2 + (basisFun m x) ^ 2 := by
      intro x
      by_cases hxk : x ∈ I k
      · have hxm : x ∉ I m := Set.disjoint_left.mp (I_disjoint hkm) hxk
        simp [basisFun, hxk, hxm]
      · simp [basisFun, hxk]
    simp_rw [hpt]
    rw [integral_add ((memLp_basisFun k).integrable_sq) ((memLp_basisFun m).integrable_sq),
      integral_sq_basisFun k, integral_sq_basisFun m]
    norm_num
  have hnn : 0 ≤ ‖basisLp k - basisLp m‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

private lemma not_isCompact_H1 :
    ¬ IsCompact (closure (H1.val '' {u : H1 Ω | h1Norm u ≤ 1})) := by
  intro hcomp
  have hmem : ∀ k : ℕ, basisLp k ∈ closure (H1.val '' {u : H1 Ω | h1Norm u ≤ 1}) := fun k =>
    subset_closure ⟨basisH1 k, basisH1_norm_le_one k, rfl⟩
  obtain ⟨w, _, σ, hσmono, hσlim⟩ := hcomp.isSeqCompact hmem
  have hcauchy : CauchySeq (basisLp ∘ σ) := hσlim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : σ N ≠ σ (N + 1) := ne_of_lt (hσmono (Nat.lt_succ_self N))
  dsimp only [Function.comp_apply] at hdist
  rw [basisLp_dist hne] at hdist
  have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

end NonCompactH1

section PoincareAndGrid

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d) :
    (∫ t in c..d, g t) ^ 2 ≤ (d - c) * ∫ t in c..d, (g t) ^ 2 := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  · have hpos : 0 < d - c := sub_pos.mpr hlt
    let lam : ℝ := (∫ t in c..d, g t) / (d - c)
    have hnonneg : 0 ≤ ∫ t in c..d, (g t - lam) ^ 2 :=
      intervalIntegral.integral_nonneg hcd fun t _ => sq_nonneg _
    have hexp : ∀ t, (g t - lam) ^ 2 = (g t) ^ 2 - 2 * lam * g t + lam ^ 2 := fun t => by ring
    simp_rw [hexp] at hnonneg
    have hi1 : IntervalIntegrable (fun t => (g t) ^ 2) volume c d :=
      (hg.pow 2).intervalIntegrable c d
    have hi2 : IntervalIntegrable (fun t => 2 * lam * g t) volume c d :=
      (continuous_const.mul hg).intervalIntegrable c d
    have hi3 : IntervalIntegrable (fun _ : ℝ => lam ^ 2) volume c d :=
      continuous_const.intervalIntegrable c d
    rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hnonneg
    have hmul : 0 ≤ (d - c) *
        ((∫ t in c..d, (g t) ^ 2) - 2 * lam * (∫ t in c..d, g t) + (d - c) * lam ^ 2) :=
      mul_nonneg (le_of_lt hpos) hnonneg
    have hident :
        (d - c) * ((∫ t in c..d, (g t) ^ 2) - 2 * lam * (∫ t in c..d, g t) + (d - c) * lam ^ 2) =
        (d - c) * (∫ t in c..d, (g t) ^ 2) - (∫ t in c..d, g t) ^ 2 := by
      dsimp only [lam]
      field_simp [ne_of_gt hpos]
      ring
    linarith

private lemma sub_left_sq_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {c d x : ℝ} (hcx : c ≤ x) (hxd : x ≤ d) :
    (φ x - φ c) ^ 2 ≤ (d - c) * ∫ t in Set.Ioo c d, (deriv φ t) ^ 2 := by
  have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hftc : ∫ t in c..x, deriv φ t = φ x - φ c :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hφ.differentiable (by simp) t) (hcont.intervalIntegrable c x)
  rw [← hftc]
  have hcs := sq_intervalIntegral_le hcont hcx
  have hmono : ∫ t in c..x, (deriv φ t) ^ 2 ≤ ∫ t in c..d, (deriv φ t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hcx, intervalIntegral.integral_of_le (hcx.trans hxd)]
    exact setIntegral_mono_set
      ((hcont.pow 2).integrableOn_Ioc)
      (Filter.Eventually.of_forall fun t => sq_nonneg _)
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_right hxd))
  have hIoo : ∫ t in c..d, (deriv φ t) ^ 2 = ∫ t in Set.Ioo c d, (deriv φ t) ^ 2 := by
    rw [intervalIntegral.integral_of_le (hcx.trans hxd), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hnn : 0 ≤ ∫ t in c..d, (deriv φ t) ^ 2 :=
    intervalIntegral.integral_nonneg (hcx.trans hxd) fun t _ => sq_nonneg _
  have hxc : x - c ≤ d - c := by linarith
  calc
    (∫ t in c..x, deriv φ t) ^ 2 ≤ (x - c) * ∫ t in c..x, (deriv φ t) ^ 2 := hcs
    _ ≤ (x - c) * ∫ t in c..d, (deriv φ t) ^ 2 :=
        mul_le_mul_of_nonneg_left hmono (by linarith)
    _ ≤ (d - c) * ∫ t in c..d, (deriv φ t) ^ 2 :=
        mul_le_mul_of_nonneg_right hxc hnn
    _ = (d - c) * ∫ t in Set.Ioo c d, (deriv φ t) ^ 2 := by rw [hIoo]

private lemma integral_sub_left_sq_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {c d : ℝ} (hcd : c ≤ d) :
    ∫ x in Set.Ioo c d, (φ x - φ c) ^ 2 ≤ (d - c) ^ 2 * ∫ t in Set.Ioo c d, (deriv φ t) ^ 2 := by
  have hint_lhs : IntegrableOn (fun x => (φ x - φ c) ^ 2) (Set.Ioo c d) volume :=
    ((hφ.continuous.sub continuous_const).pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ => (d - c) * ∫ t in Set.Ioo c d, (deriv φ t) ^ 2)
      (Set.Ioo c d) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hle : ∫ x in Set.Ioo c d, (φ x - φ c) ^ 2 ≤
      ∫ _x in Set.Ioo c d, ((d - c) * ∫ t in Set.Ioo c d, (deriv φ t) ^ 2) := by
    refine setIntegral_mono_on hint_lhs hconst_int measurableSet_Ioo fun x hx => ?_
    exact sub_left_sq_le hφ (le_of_lt hx.1) (le_of_lt hx.2)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)] at hle
  linarith

private lemma testFun_deriv_L2_bound {u : H1 Ω} (hu : h1Norm u ≤ 1)
    {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (happrox : (∫ x in Ω, (u.val x - φ x) ^ 2) + (∫ x in Ω, (u.dval x - deriv φ x) ^ 2) < η ^ 2) :
    ∫ x in Ω, (deriv φ x) ^ 2 ≤ 4 := by
  have hdval_sq : ∫ x in Ω, (u.dval x) ^ 2 ≤ 1 := by
    rw [← L2_norm_sq]
    have hsum : ‖u.val‖ ^ 2 + ‖u.dval‖ ^ 2 ≤ 1 := by
      unfold h1Norm at hu
      have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg ‖u.val‖) (sq_nonneg ‖u.dval‖))
      nlinarith [Real.sqrt_nonneg (‖u.val‖ ^ 2 + ‖u.dval‖ ^ 2)]
    linarith [sq_nonneg ‖u.val‖]
  have hdiff_sq : ∫ x in Ω, (u.dval x - deriv φ x) ^ 2 ≤ 1 := by
    have hnn : 0 ≤ ∫ x in Ω, (u.val x - φ x) ^ 2 :=
      setIntegral_nonneg Ω_isOpen.measurableSet fun _ _ => sq_nonneg _
    have hηsq : η ^ 2 ≤ 1 := by nlinarith
    linarith
  have hpt : ∀ x, (deriv φ x) ^ 2 ≤ 2 * (u.dval x - deriv φ x) ^ 2 + 2 * (u.dval x) ^ 2 := by
    intro x
    nlinarith [sq_nonneg (u.dval x - deriv φ x - u.dval x), sq_nonneg (u.dval x + (u.dval x - deriv φ x))]
  have hmem_sub : MemLp (fun x => u.dval x - deriv φ x) 2 (volume.restrict Ω) :=
    (Lp.memLp u.dval).sub (memLp_deriv_testFun hφ)
  have hint_rhs : IntegrableOn (fun x => 2 * (u.dval x - deriv φ x) ^ 2 + 2 * (u.dval x) ^ 2)
      Ω volume :=
    ((hmem_sub.integrable_sq).const_mul 2).add (((Lp.memLp u.dval).integrable_sq).const_mul 2)
  have hle := setIntegral_mono_on (integrable_sq_deriv_testFun hφ) hint_rhs Ω_isOpen.measurableSet
    fun x _ => hpt x
  rw [integral_add (((hmem_sub.integrable_sq).const_mul 2))
    (((Lp.memLp u.dval).integrable_sq).const_mul 2),
    integral_const_mul, integral_const_mul] at hle
  linarith

private lemma testFun_abs_le_one {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ)
    (hd : ∫ x in Ω, (deriv φ x) ^ 2 ≤ 4) (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (a k) (b k)) :
    |φ x| ≤ 1 := by
  have ha0 : φ (a k) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm => a_notMem_Ω k (hφ.2.2 hm)
  have h1 := sub_left_sq_le hφ.1 hx.1 hx.2
  rw [ha0, sub_zero, b_sub_a] at h1
  have h2 : ∫ t in I k, (deriv φ t) ^ 2 ≤ ∫ t in Ω, (deriv φ t) ^ 2 :=
    setIntegral_mono_set (integrable_sq_deriv_testFun hφ)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall (I_subset_Ω k))
  have h3 : (φ x) ^ 2 ≤ 1 := by
    calc
      (φ x) ^ 2 ≤ L k * ∫ t in I k, (deriv φ t) ^ 2 := h1
      _ ≤ (1 / 4 : ℝ) * 4 := by
          refine mul_le_mul (L_le_quarter k) (h2.trans hd)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h4 : |φ x| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using h3
  nlinarith [abs_nonneg (φ x)]

private def headSet (K : ℕ) : Set ℝ := ⋃ k : Fin K, I k

private def tailSet (K : ℕ) : Set ℝ := ⋃ k : ℕ, I (K + k)

private lemma Ω_eq_head_union_tail (K : ℕ) : Ω = headSet K ∪ tailSet K := by
  ext x
  simp only [Ω, headSet, tailSet, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨k, hxk⟩
    by_cases hk : k < K
    · exact Or.inl ⟨⟨k, hk⟩, hxk⟩
    · refine Or.inr ⟨k - K, ?_⟩
      rwa [Nat.add_sub_of_le (not_lt.mp hk)]
  · rintro (⟨⟨k, _⟩, hxk⟩ | ⟨k, hxk⟩)
    · exact ⟨k, hxk⟩
    · exact ⟨K + k, hxk⟩

private lemma head_disjoint_tail (K : ℕ) : Disjoint (headSet K) (tailSet K) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  rcases Set.mem_iUnion.mp h1 with ⟨⟨k, hk⟩, hxk⟩
  rcases Set.mem_iUnion.mp h2 with ⟨m, hxm⟩
  have hne : k ≠ K + m := by omega
  exact Set.disjoint_left.mp (I_disjoint hne) hxk hxm

private lemma measurableSet_headSet (K : ℕ) : MeasurableSet (headSet K) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

private lemma measurableSet_tailSet (K : ℕ) : MeasurableSet (tailSet K) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

private lemma tail_integral_bound {φ : ℝ → ℝ} (hφ : IsTestFun Ω φ)
    (hd : ∫ x in Ω, (deriv φ x) ^ 2 ≤ 4) (K : ℕ) :
    ∫ x in tailSet K, (φ x) ^ 2 ≤ (L K) ^ 2 * 4 := by
  have hsub : tailSet K ⊆ Ω := by
    intro x hx
    rw [Ω_eq_head_union_tail K]
    exact Or.inr hx
  have hdisj : Pairwise (fun k m : ℕ => Disjoint (I (K + k)) (I (K + m))) :=
    fun k m hne => I_disjoint (by omega)
  have hint_φ : IntegrableOn (fun x => (φ x) ^ 2) (tailSet K) volume :=
    (integrable_sq_testFun hφ).mono_set hsub
  have hint_dφ : IntegrableOn (fun x => (deriv φ x) ^ 2) (tailSet K) volume :=
    (integrable_sq_deriv_testFun hφ).mono_set hsub
  have hIm : ∀ k : ℕ, MeasurableSet (I (K + k)) := fun _ => measurableSet_Ioo
  rw [tailSet, integral_iUnion hIm hdisj hint_φ]
  have hterm : ∀ k : ℕ, ∫ x in I (K + k), (φ x) ^ 2 ≤
      (L K) ^ 2 * ∫ x in I (K + k), (deriv φ x) ^ 2 := by
    intro k
    have ha0 : φ (a (K + k)) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => a_notMem_Ω (K + k) (hφ.2.2 hm)
    have h1 := integral_sub_left_sq_le hφ.1 (le_of_lt (a_lt_b (K + k)))
    simp only [ha0, sub_zero, b_sub_a] at h1
    have hL : (L (K + k)) ^ 2 ≤ (L K) ^ 2 := by
      have hle := L_le_of_le (Nat.le_add_right K k)
      nlinarith [L_pos (K + k), L_pos K]
    exact h1.trans (mul_le_mul_of_nonneg_right hL
      (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _))
  have hsumm_φ : Summable (fun k : ℕ => ∫ x in I (K + k), (φ x) ^ 2) :=
    (hasSum_integral_iUnion hIm hdisj hint_φ).summable
  have hsumm_dφ : Summable (fun k : ℕ => ∫ x in I (K + k), (deriv φ x) ^ 2) :=
    (hasSum_integral_iUnion hIm hdisj hint_dφ).summable
  have hle_tsum : (∑' k : ℕ, ∫ x in I (K + k), (φ x) ^ 2) ≤
      ∑' k : ℕ, (L K) ^ 2 * ∫ x in I (K + k), (deriv φ x) ^ 2 :=
    hsumm_φ.tsum_le_tsum hterm (hsumm_dφ.mul_left _)
  rw [tsum_mul_left, ← integral_iUnion hIm hdisj hint_dφ] at hle_tsum
  have hd_tail : ∫ x in tailSet K, (deriv φ x) ^ 2 ≤ ∫ x in Ω, (deriv φ x) ^ 2 :=
    setIntegral_mono_set (integrable_sq_deriv_testFun hφ)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  exact hle_tsum.trans (mul_le_mul_of_nonneg_left (hd_tail.trans hd) (sq_nonneg _))

private noncomputable def subLeft (k M m : ℕ) : ℝ :=
  a k + (m : ℝ) * (L k / (M : ℝ))

private def J (k M m : ℕ) : Set ℝ :=
  Set.Ioo (subLeft k M m) (subLeft k M (m + 1))

private lemma subLeft_zero (k M : ℕ) : subLeft k M 0 = a k := by
  simp [subLeft]

private lemma subLeft_M (k : ℕ) {M : ℕ} (hM : 0 < M) : subLeft k M M = b k := by
  unfold subLeft
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
  rw [mul_div_cancel₀ _ hM0, ← b_sub_a k]
  ring

private lemma subLeft_step (k M m : ℕ) :
    subLeft k M (m + 1) - subLeft k M m = L k / (M : ℝ) := by
  unfold subLeft
  push_cast
  ring

private lemma subLeft_mono (k M : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    subLeft k M m₁ ≤ subLeft k M m₂ := by
  unfold subLeft
  have hnn : 0 ≤ L k / (M : ℝ) := div_nonneg (le_of_lt (L_pos k)) (Nat.cast_nonneg M)
  have hm : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr h
  nlinarith

private lemma J_subset_I (k : ℕ) {M : ℕ} (hM : 0 < M) (m : Fin M) :
    J k M m.1 ⊆ I k := by
  intro x hx
  have h1 : a k ≤ subLeft k M m.1 := by
    rw [← subLeft_zero k M]
    exact subLeft_mono k M (Nat.zero_le _)
  have h2 : subLeft k M (m.1 + 1) ≤ b k := by
    rw [← subLeft_M k hM]
    exact subLeft_mono k M m.2
  exact ⟨lt_of_le_of_lt h1 hx.1, lt_of_lt_of_le hx.2 h2⟩

private lemma J_disjoint_same (k M : ℕ) :
    Pairwise (fun m₁ m₂ : Fin M => Disjoint (J k M m₁.1) (J k M m₂.1)) := by
  intro m₁ m₂ hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : subLeft k M (m₁.1 + 1) ≤ subLeft k M m₂.1 := subLeft_mono k M hlt
    linarith [hx1.2, hx2.1]
  · have hle : subLeft k M (m₂.1 + 1) ≤ subLeft k M m₁.1 := subLeft_mono k M hgt
    linarith [hx2.2, hx1.1]

private lemma J_disjoint_pair (K : ℕ) {M : ℕ} (hM : 0 < M) :
    Pairwise (fun p q : Fin K × Fin M => Disjoint (J p.1.1 M p.2.1) (J q.1.1 M q.2.1)) := by
  intro p q hne
  by_cases hk : p.1 = q.1
  · have hm : p.2 ≠ q.2 := fun hm => hne (Prod.ext hk hm)
    rw [hk]
    exact J_disjoint_same q.1.1 M hm
  · exact (I_disjoint (Fin.val_ne_of_ne hk)).mono (J_subset_I p.1.1 hM p.2) (J_subset_I q.1.1 hM q.2)

private lemma volume_I_diff_iUnion_J (k : ℕ) {M : ℕ} (hM : 0 < M) :
    volume (I k \ ⋃ m : Fin M, J k M m.1) = 0 := by
  have hsub : I k \ ⋃ m : Fin M, J k M m.1 ⊆
      Set.range (fun m : Fin (M + 1) => subLeft k M m.1) := by
    intro x hx
    rcases hx with ⟨hxI, hxnot⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hstep_pos : 0 < L k / (M : ℝ) := div_pos (L_pos k) hMpos
    let t : ℝ := (x - a k) / (L k / (M : ℝ))
    have ht0 : 0 < t := div_pos (sub_pos.mpr hxI.1) hstep_pos
    have htM : t < (M : ℝ) := by
      dsimp only [t]
      rw [div_lt_iff₀ hstep_pos]
      have hM0 : (M : ℝ) ≠ 0 := ne_of_gt hMpos
      have : (M : ℝ) * (L k / (M : ℝ)) = L k := mul_div_cancel₀ _ hM0
      linarith [hxI.2, b_sub_a k]
    let m : ℕ := Nat.floor t
    have hm_lt : m < M := (Nat.floor_lt (le_of_lt ht0)).mpr htM
    have hle : subLeft k M m ≤ x := by
      unfold subLeft
      have hfl : (m : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
      have hmul := mul_le_mul_of_nonneg_right hfl (le_of_lt hstep_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hstep_pos)] at hmul
      linarith
    have hlt : x < subLeft k M (m + 1) := by
      unfold subLeft
      have hfl : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      have hmul := mul_lt_mul_of_pos_right hfl hstep_pos
      rw [div_mul_cancel₀ _ (ne_of_gt hstep_pos)] at hmul
      push_cast
      linarith
    rcases eq_or_lt_of_le hle with heq | hstrict
    · exact ⟨⟨m, Nat.lt_succ_of_lt hm_lt⟩, heq⟩
    · exfalso
      apply hxnot
      exact Set.mem_iUnion.mpr ⟨⟨m, hm_lt⟩, hstrict, hlt⟩
  exact measure_mono_null hsub ((Set.finite_range _).countable.measure_zero volume)

private lemma setIntegral_I_eq_sum_J (k : ℕ) {M : ℕ} (hM : 0 < M)
    {g : ℝ → ℝ} (hg : IntegrableOn g (I k) volume) :
    ∫ x in I k, g x = ∑ m : Fin M, ∫ x in J k M m.1, g x := by
  have hUnionSub : (⋃ m : Fin M, J k M m.1) ⊆ I k :=
    Set.iUnion_subset fun m => J_subset_I k hM m
  have hae : (⋃ m : Fin M, J k M m.1 : Set ℝ) =ᵐ[volume] I k := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.mpr hUnionSub, measure_empty]
    · exact volume_I_diff_iUnion_J k hM
  rw [← setIntegral_congr_set hae]
  exact integral_iUnion_fintype
    (fun _ => measurableSet_Ioo)
    (J_disjoint_same k M)
    (fun m => hg.mono_set (J_subset_I k hM m))

private noncomputable def gridFun (K M : ℕ) (δ : ℝ) (N : ℕ)
    (coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ)) (x : ℝ) : ℝ :=
  ∑ p : Fin K × Fin M, Set.indicator (J p.1.1 M p.2.1) (fun _ => ((coeff p : ℤ) : ℝ) * δ) x

private lemma memLp_gridFun (K M : ℕ) (δ : ℝ) (N : ℕ)
    (coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    MemLp (gridFun K M δ N coeff) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_Ω
  refine memLp_finsetSum Finset.univ fun p _ => ?_
  refine memLp_of_bounded_measurable (measurable_const.indicator measurableSet_Ioo)
    |((coeff p : ℤ) : ℝ) * δ| fun x => ?_
  by_cases hx : x ∈ J p.1.1 M p.2.1
  · simp [hx]
  · simp only [Set.indicator_of_notMem hx, norm_zero]
    positivity

private noncomputable def gridLp (K M : ℕ) (δ : ℝ) (N : ℕ)
    (coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    Lp ℝ 2 (volume.restrict Ω) :=
  (memLp_gridFun K M δ N coeff).toLp (gridFun K M δ N coeff)

private lemma gridFun_eq_on_J (K : ℕ) {M : ℕ} (hM : 0 < M) (δ : ℝ) (N : ℕ)
    (coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ))
    (p : Fin K × Fin M) {x : ℝ} (hx : x ∈ J p.1.1 M p.2.1) :
    gridFun K M δ N coeff x = ((coeff p : ℤ) : ℝ) * δ := by
  unfold gridFun
  rw [Finset.sum_eq_single p]
  · simp [hx]
  · intro q _ hqp
    have hnot : x ∉ J q.1.1 M q.2.1 := Set.disjoint_left.mp (J_disjoint_pair K hM hqp.symm) hx
    simp [hnot]
  · intro h
    exact False.elim (h (Finset.mem_univ p))

private lemma gridFun_eq_zero_on_tail (K : ℕ) {M : ℕ} (hM : 0 < M) (δ : ℝ) (N : ℕ)
    (coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ))
    {x : ℝ} (hx : x ∈ tailSet K) :
    gridFun K M δ N coeff x = 0 := by
  unfold gridFun
  refine Finset.sum_eq_zero fun p _ => ?_
  have hnot : x ∉ J p.1.1 M p.2.1 := by
    intro hxp
    have hxhead : x ∈ headSet K := Set.mem_iUnion.mpr ⟨p.1, J_subset_I p.1.1 hM p.2 hxp⟩
    exact Set.disjoint_left.mp (head_disjoint_tail K) hxhead hx
  simp [hnot]

private lemma isCompact_closure_H10 :
    IsCompact (closure (H1.val '' {u : H1 Ω | InH10 Ω u ∧ h1Norm u ≤ 1})) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ : ℝ := min 1 (ε / 12)
  have hδpos : 0 < δ := lt_min zero_lt_one (by linarith)
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hδle : δ ≤ ε / 12 := min_le_right _ _
  let N : ℕ := Nat.ceil (1 / δ) + 1
  let M : ℕ := Nat.ceil (12 / ε) + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hMge : 12 / ε ≤ (M : ℝ) := by
    have h1 : 12 / ε ≤ (Nat.ceil (12 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (12 / ε) : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]
      push_cast
      linarith
    exact h1.trans h2
  have hLK_ev : ∀ᶠ k in atTop, L k < ε / 12 :=
    (L_tendsto_zero.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 12)))
  obtain ⟨K, hLK_lt⟩ := hLK_ev.exists
  refine ⟨Set.range (gridLp K M δ N), Set.finite_range _, ?_⟩
  rintro _ ⟨u, ⟨hu10, hunorm⟩, rfl⟩
  let η : ℝ := min 1 (ε / 2)
  have hηpos : 0 < η := lt_min zero_lt_one (by linarith)
  have hηle1 : η ≤ 1 := min_le_left _ _
  have hηle : η ≤ ε / 2 := min_le_right _ _
  obtain ⟨φ, hφ, happrox⟩ := hu10 η hηpos
  have hd4 : ∫ x in Ω, (deriv φ x) ^ 2 ≤ 4 :=
    testFun_deriv_L2_bound hunorm hφ (le_of_lt hηpos) hηle1 happrox
  have hcoeff_mem : ∀ p : Fin K × Fin M,
      ⌊φ (subLeft p.1.1 M p.2.1) / δ⌋ ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro p
    have hleft_mem : subLeft p.1.1 M p.2.1 ∈ Set.Icc (a p.1.1) (b p.1.1) := by
      constructor
      · rw [← subLeft_zero p.1.1 M]
        exact subLeft_mono p.1.1 M (Nat.zero_le _)
      · rw [← subLeft_M p.1.1 hMpos]
        exact subLeft_mono p.1.1 M (le_of_lt p.2.2)
    have habs : |φ (subLeft p.1.1 M p.2.1)| ≤ 1 := testFun_abs_le_one hφ hd4 p.1.1 hleft_mem
    have hdiv_le : φ (subLeft p.1.1 M p.2.1) / δ ≤ 1 / δ :=
      div_le_div_of_nonneg_right (abs_le.mp habs).2 (le_of_lt hδpos)
    have hdiv_ge : -(1 / δ) ≤ φ (subLeft p.1.1 M p.2.1) / δ := by
      have := div_le_div_of_nonneg_right (abs_le.mp habs).1 (le_of_lt hδpos)
      simpa [neg_div] using this
    have hceil : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    rw [Finset.mem_Icc]
    constructor
    · have h1 : (-(N : ℤ) : ℝ) ≤ (⌊φ (subLeft p.1.1 M p.2.1) / δ⌋ : ℝ) := by
        have hfl := Int.lt_floor_add_one (φ (subLeft p.1.1 M p.2.1) / δ)
        dsimp only [N]
        push_cast
        linarith
      exact_mod_cast h1
    · have h2 : (⌊φ (subLeft p.1.1 M p.2.1) / δ⌋ : ℝ) ≤ (N : ℝ) := by
        have hfl := Int.floor_le (φ (subLeft p.1.1 M p.2.1) / δ)
        dsimp only [N]
        push_cast
        linarith
      exact_mod_cast h2
  let coeff : Fin K × Fin M → Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    fun p => ⟨⌊φ (subLeft p.1.1 M p.2.1) / δ⌋, hcoeff_mem p⟩
  refine Set.mem_iUnion₂.mpr ⟨gridLp K M δ N coeff, ⟨coeff, rfl⟩, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hmemφ : MemLp φ 2 (volume.restrict Ω) := memLp_testFun hφ
  have h1 : ‖u.val - hmemφ.toLp φ‖ < ε / 2 := by
    have hsq : ‖u.val - hmemφ.toLp φ‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [L2_dist_sq_toLp hmemφ]
      have hnn : 0 ≤ ∫ x in Ω, (u.dval x - deriv φ x) ^ 2 :=
        setIntegral_nonneg Ω_isOpen.measurableSet fun _ _ => sq_nonneg _
      have hηsq : η ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
      linarith
    nlinarith [norm_nonneg (u.val - hmemφ.toLp φ)]
  have h2 : ‖hmemφ.toLp φ - gridLp K M δ N coeff‖ < ε / 2 := by
    have hsq : ‖hmemφ.toLp φ - gridLp K M δ N coeff‖ ^ 2 < (ε / 2) ^ 2 := by
      rw [gridLp, L2_toLp_sub_norm_sq hmemφ (memLp_gridFun K M δ N coeff)]
      have hint_diff : IntegrableOn (fun x => (φ x - gridFun K M δ N coeff x) ^ 2) Ω volume :=
        (hmemφ.sub (memLp_gridFun K M δ N coeff)).integrable_sq
      rw [Ω_eq_head_union_tail K, setIntegral_union (head_disjoint_tail K)
        (measurableSet_tailSet K)
        (hint_diff.mono_set (by rw [Ω_eq_head_union_tail K]; exact Set.subset_union_left))
        (hint_diff.mono_set (by rw [Ω_eq_head_union_tail K]; exact Set.subset_union_right))]
      have htail_eq : ∫ x in tailSet K, (φ x - gridFun K M δ N coeff x) ^ 2 =
          ∫ x in tailSet K, (φ x) ^ 2 := by
        refine setIntegral_congr_fun (measurableSet_tailSet K) fun x hx => ?_
        rw [gridFun_eq_zero_on_tail K hMpos δ N coeff hx, sub_zero]
      rw [htail_eq]
      have htail_le : ∫ x in tailSet K, (φ x) ^ 2 ≤ (L K) ^ 2 * 4 :=
        tail_integral_bound hφ hd4 K
      have hhead_le : ∫ x in headSet K, (φ x - gridFun K M δ N coeff x) ^ 2 ≤
          2 * (1 / (M : ℝ)) ^ 2 * 4 + 2 * δ ^ 2 * 2 := by
        have hhead_split :
            ∫ x in headSet K, (φ x - gridFun K M δ N coeff x) ^ 2 =
            ∑ k : Fin K, ∫ x in I k.1, (φ x - gridFun K M δ N coeff x) ^ 2 :=
          integral_iUnion_fintype
            (fun _ => measurableSet_Ioo)
            (fun _ _ hne => I_disjoint (Fin.val_ne_of_ne hne))
            (fun k => hint_diff.mono_set (I_subset_Ω k.1))
        rw [hhead_split]
        have hk_bound : ∀ k : Fin K,
            ∫ x in I k.1, (φ x - gridFun K M δ N coeff x) ^ 2 ≤
              2 * (1 / (M : ℝ)) ^ 2 * (∫ x in I k.1, (deriv φ x) ^ 2) +
              2 * δ ^ 2 * L k.1 := by
          intro k
          rw [setIntegral_I_eq_sum_J k.1 hMpos (hint_diff.mono_set (I_subset_Ω k.1))]
          have hm_bound : ∀ m : Fin M,
              ∫ x in J k.1 M m.1, (φ x - gridFun K M δ N coeff x) ^ 2 ≤
                2 * (1 / (M : ℝ)) ^ 2 * (∫ x in J k.1 M m.1, (deriv φ x) ^ 2) +
                2 * δ ^ 2 * (L k.1 / (M : ℝ)) := by
            intro m
            let q : ℝ := ((coeff (k, m) : ℤ) : ℝ) * δ
            have hq_close : |φ (subLeft k.1 M m.1) - q| ≤ δ := by
              have hfl1 : (⌊φ (subLeft k.1 M m.1) / δ⌋ : ℝ) ≤ φ (subLeft k.1 M m.1) / δ :=
                Int.floor_le _
              have hfl2 : φ (subLeft k.1 M m.1) / δ < (⌊φ (subLeft k.1 M m.1) / δ⌋ : ℝ) + 1 :=
                Int.lt_floor_add_one _
              have hm1 := mul_le_mul_of_nonneg_right hfl1 (le_of_lt hδpos)
              have hm2 := mul_lt_mul_of_pos_right hfl2 hδpos
              rw [div_mul_cancel₀ _ (ne_of_gt hδpos)] at hm1 hm2
              rw [abs_le]
              dsimp only [q, coeff]
              constructor <;> linarith
            have hq_sq : (φ (subLeft k.1 M m.1) - q) ^ 2 ≤ δ ^ 2 := by
              have := abs_le.mp hq_close
              nlinarith
            have hpt : ∀ x ∈ J k.1 M m.1,
                (φ x - gridFun K M δ N coeff x) ^ 2 ≤
                  2 * (φ x - φ (subLeft k.1 M m.1)) ^ 2 + 2 * δ ^ 2 := by
              intro x hx
              rw [gridFun_eq_on_J K hMpos δ N coeff (k, m) hx]
              have htri : (φ x - q) ^ 2 ≤
                  2 * (φ x - φ (subLeft k.1 M m.1)) ^ 2 + 2 * (φ (subLeft k.1 M m.1) - q) ^ 2 := by
                nlinarith [sq_nonneg ((φ x - φ (subLeft k.1 M m.1)) - (φ (subLeft k.1 M m.1) - q))]
              dsimp only [q] at htri
              linarith
            have hint1 : IntegrableOn (fun x => (φ x - φ (subLeft k.1 M m.1)) ^ 2)
                (J k.1 M m.1) volume :=
              ((hφ.1.continuous.sub continuous_const).pow 2).integrableOn_Icc.mono_set
                Set.Ioo_subset_Icc_self
            have hint2 : IntegrableOn (fun _ : ℝ => 2 * δ ^ 2) (J k.1 M m.1) volume :=
              integrableOn_const (by unfold J; rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
            have hmono := setIntegral_mono_on
              (hint_diff.mono_set ((J_subset_I k.1 hMpos m).trans (I_subset_Ω k.1)))
              ((hint1.const_mul 2).add hint2) measurableSet_Ioo hpt
            dsimp only [Pi.add_apply] at hmono
            rw [integral_add (hint1.const_mul 2) hint2, integral_const_mul,
              setIntegral_const, smul_eq_mul, Measure.real_def] at hmono
            have hvolJ : (volume (J k.1 M m.1)).toReal = L k.1 / (M : ℝ) := by
              unfold J
              rw [Real.volume_Ioo, subLeft_step,
                ENNReal.toReal_ofReal (div_nonneg (le_of_lt (L_pos k.1)) (Nat.cast_nonneg M))]
            rw [hvolJ] at hmono
            have hstep_le : subLeft k.1 M m.1 ≤ subLeft k.1 M (m.1 + 1) :=
              subLeft_mono k.1 M (Nat.le_succ _)
            have hpoinc := integral_sub_left_sq_le hφ.1 hstep_le
            rw [subLeft_step] at hpoinc
            have hstep_sq : (L k.1 / (M : ℝ)) ^ 2 ≤ (1 / (M : ℝ)) ^ 2 := by
              have hLk1 : L k.1 ≤ 1 := (L_le_quarter k.1).trans (by norm_num)
              have hdiv : L k.1 / (M : ℝ) ≤ 1 / (M : ℝ) :=
                div_le_div_of_nonneg_right hLk1 (Nat.cast_nonneg M)
              nlinarith [div_nonneg (le_of_lt (L_pos k.1)) (Nat.cast_nonneg M)]
            have hd_nn : 0 ≤ ∫ t in J k.1 M m.1, (deriv φ t) ^ 2 :=
              setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _
            have hpoinc' : ∫ x in J k.1 M m.1, (φ x - φ (subLeft k.1 M m.1)) ^ 2 ≤
                (1 / (M : ℝ)) ^ 2 * ∫ t in J k.1 M m.1, (deriv φ t) ^ 2 :=
              hpoinc.trans (mul_le_mul_of_nonneg_right hstep_sq hd_nn)
            linarith
          have hsum_m := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hm_bound m
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_m
          rw [← setIntegral_I_eq_sum_J k.1 hMpos
            ((integrable_sq_deriv_testFun hφ).mono_set (I_subset_Ω k.1))] at hsum_m
          have hsumL : (∑ _m : Fin M, L k.1 / (M : ℝ)) = L k.1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (ne_of_gt hMpos))
          rw [hsumL] at hsum_m
          exact hsum_m
        have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk_bound k
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_k
        have hd_head : (∑ k : Fin K, ∫ x in I k.1, (deriv φ x) ^ 2) ≤ 4 := by
          have hs : (∑ k : Fin K, ∫ x in I k.1, (deriv φ x) ^ 2) =
              ∫ x in headSet K, (deriv φ x) ^ 2 :=
            (integral_iUnion_fintype
              (fun _ => measurableSet_Ioo)
              (fun _ _ hne => I_disjoint (Fin.val_ne_of_ne hne))
              (fun k => (integrable_sq_deriv_testFun hφ).mono_set (I_subset_Ω k.1))).symm
          rw [hs]
          refine (setIntegral_mono_set (integrable_sq_deriv_testFun hφ)
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (by
              rw [Ω_eq_head_union_tail K]; exact Set.subset_union_left))).trans hd4
        have hvol_head : (∑ k : Fin K, L k.1) ≤ 2 := by
          have hvol_eq : volume (headSet K) = ∑ k : Fin K, ENNReal.ofReal (L k.1) := by
            have hv := measure_iUnion (μ := volume) (f := fun k : Fin K => I k.1)
              (fun _ _ hne => I_disjoint (Fin.val_ne_of_ne hne))
              (fun _ => measurableSet_Ioo)
            rw [headSet, hv, tsum_fintype]
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold I
            rw [Real.volume_Ioo, b_sub_a]
          have hle_Ω : volume (headSet K) ≤ volume Ω :=
            measure_mono (by rw [Ω_eq_head_union_tail K]; exact Set.subset_union_left)
          have hfin : volume Ω ≠ ⊤ := by
            have := isFiniteMeasure_Ω
            rw [← Measure.restrict_apply_univ]
            exact measure_ne_top _ _
          have htoReal := ENNReal.toReal_mono hfin hle_Ω
          rw [hvol_eq, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at htoReal
          have hsum_eq : (∑ k : Fin K, (ENNReal.ofReal (L k.1)).toReal) = ∑ k : Fin K, L k.1 := by
            refine Finset.sum_congr rfl fun k _ => ENNReal.toReal_ofReal (le_of_lt (L_pos k.1))
          rw [hsum_eq] at htoReal
          exact htoReal.trans volume_Ω_toReal_le
        have h1' : 2 * (1 / (M : ℝ)) ^ 2 * (∑ k : Fin K, ∫ x in I k.1, (deriv φ x) ^ 2) ≤
            2 * (1 / (M : ℝ)) ^ 2 * 4 :=
          mul_le_mul_of_nonneg_left hd_head (by positivity)
        have h2' : 2 * δ ^ 2 * (∑ k : Fin K, L k.1) ≤ 2 * δ ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left hvol_head (by positivity)
        linarith
      have hM_bound : 2 * (1 / (M : ℝ)) ^ 2 * 4 ≤ ε ^ 2 / 18 := by
        have h1M : 1 / (M : ℝ) ≤ ε / 12 := by
          have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
          rw [div_le_div_iff₀ hMposR (by norm_num : (0 : ℝ) < 12)]
          have := (div_le_iff₀ hε).mp hMge
          linarith
        nlinarith [div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) (Nat.cast_nonneg M)]
      have hδ_bound : 2 * δ ^ 2 * 2 ≤ ε ^ 2 / 36 := by
        nlinarith [hδpos, hδle]
      have hK_bound : (L K) ^ 2 * 4 ≤ ε ^ 2 / 36 := by
        nlinarith [L_pos K, hLK_lt]
      nlinarith
    nlinarith [norm_nonneg (hmemφ.toLp φ - gridLp K M δ N coeff)]
  calc
    ‖u.val - gridLp K M δ N coeff‖ =
        ‖(u.val - hmemφ.toLp φ) + (hmemφ.toLp φ - gridLp K M δ N coeff)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖u.val - hmemφ.toLp φ‖ + ‖hmemφ.toLp φ - gridLp K M δ N coeff‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end PoincareAndGrid

end OMA.P_mo_395569

theorem OMA.solution : type_of% @OMA.S_mo_395569.main :=
  ⟨OMA.P_mo_395569.Ω, OMA.P_mo_395569.Ω_isOpen, OMA.P_mo_395569.Ω_isBounded,
   OMA.P_mo_395569.Ω_nonempty, OMA.P_mo_395569.isCompact_closure_H10,
   OMA.P_mo_395569.not_isCompact_H1⟩
