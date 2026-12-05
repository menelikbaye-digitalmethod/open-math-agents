import OMAStatements.S_mo_164805
/- References:
Double Gray, How to get the Expectation of the normalization of some log-normal-distributions?, 2014.
https://mathoverflow.net/questions/164805
-/

namespace Mo164805

open MeasureTheory ProbabilityTheory OMA.S_mo_164805 Matrix
open scoped BigOperators ProbabilityTheory

private lemma integrable_bounded {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {f : E → ℝ} (hf : Measurable f) (C : ℝ)
    (hb : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

private lemma share_bounds {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ share i x ∧ share i x ≤ 1 := by
  have h : Real.exp (x i) ≤ ∑ j, Real.exp (x j) :=
    Finset.single_le_sum (f := fun j : Fin k => Real.exp (x j))
      (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hpos := (Real.exp_pos (x i)).trans_le h
  exact ⟨div_nonneg (Real.exp_pos _).le hpos.le, (div_le_one hpos).2 h⟩

private lemma share_measurable {k : ℕ} (i : Fin k) : Measurable (share i) := by
  unfold share
  fun_prop

private lemma share_integrable {k : ℕ} (i : Fin k) (μ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsFiniteMeasure μ] : Integrable (share i) μ :=
  integrable_bounded (share_measurable i) 1 fun x => by
    rw [abs_of_nonneg (share_bounds i x).1]
    exact (share_bounds i x).2

private lemma approximation_error {k : ℕ} (hk : 0 < k) (i : Fin k) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    0 ≤ share i x - approximation i N x ∧
    share i x - approximation i N x ≤ (1 - 1 / (k : ℝ)) ^ N := by
  let M := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j => x j)
  let e := fun j : Fin k => Real.exp (x j - M)
  let s := ∑ j, e j
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsk : s ≤ k := by
    calc
      s ≤ ∑ _j : Fin k, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (Finset.le_sup' (f := fun j => x j) hj))
      _ = k := by simp
  have hs1 : 1 ≤ s := by
    obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨i, Finset.mem_univ i⟩ (fun j => x j)
    have hle : e j ≤ s := Finset.single_le_sum (fun l _ => (Real.exp_pos (x l - M)).le) hj
    rwa [show e j = 1 by change Real.exp (x j - M) = 1; rw [show M = x j from heq, sub_self, Real.exp_zero]] at hle
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hshare : share i x = e i / s := by
    have he (j : Fin k) : e j = Real.exp (x j) * Real.exp (-M) := by
      rw [show e j = Real.exp (x j + -M) by rfl, Real.exp_add]
    simp only [share, he, s, ← Finset.sum_mul, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  let q : ℝ := 1 - s / k
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hk').mpr hsk)
  have hq1 : q ≤ 1 - 1 / (k : ℝ) :=
    sub_le_sub_left (div_le_div_of_nonneg_right hs1 hk'.le) _
  have hgeom : (∑ h ∈ Finset.range N, q ^ h) * (s / k) = 1 - q ^ N := by
    have htel := geom_sum_mul q N
    have hq : s / (k : ℝ) = -(q - 1) := by dsimp [q]; ring
    rw [hq, mul_neg, htel]
    ring
  have herr : share i x - approximation i N x = share i x * q ^ N := by
    rw [hshare]
    change e i / s - e i / (k : ℝ) * (∑ h ∈ Finset.range N, q ^ h) = _
    have h := congrArg (fun y : ℝ => e i / s * y) hgeom
    field_simp [hs0.ne', hk'.ne'] at h ⊢
    linear_combination -h
  rw [herr]
  exact ⟨mul_nonneg (share_bounds i x).1 (pow_nonneg hq0 _), calc
    share i x * q ^ N ≤ 1 * q ^ N :=
      mul_le_mul_of_nonneg_right (share_bounds i x).2 (pow_nonneg hq0 _)
    _ ≤ (1 - 1 / (k : ℝ)) ^ N := by rw [one_mul]; exact pow_le_pow_left₀ hq0 hq1 _⟩

private lemma approximation_measurable {k : ℕ} (i : Fin k) (N : ℕ) :
    Measurable (approximation i N) := by
  have hM : Measurable (fun x : EuclideanSpace ℝ (Fin k) =>
      Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j => x j)) := by
    apply Continuous.measurable
    rw [show (fun x : EuclideanSpace ℝ (Fin k) =>
        Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j => x j)) =
        Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j x => x j) by
      funext x
      exact (Finset.sup'_apply (C := fun _ : EuclideanSpace ℝ (Fin k) => ℝ)
        ⟨i, Finset.mem_univ i⟩ (fun j y => y j) x).symm]
    exact Continuous.finset_sup' _ (fun j _ => (EuclideanSpace.proj j).continuous)
  unfold approximation
  fun_prop

private lemma approximation_integral {k : ℕ} (hk : 0 < k) (i : Fin k)
    (S : Matrix (Fin k) (Fin k) ℝ) (N : ℕ) :
    |meanShare S i - ∫ x, approximation i N x ∂(multivariateGaussian 0 S)| ≤
      (1 - 1 / (k : ℝ)) ^ N := by
  let μ := multivariateGaussian 0 S
  let C : ℝ := (1 - 1 / (k : ℝ)) ^ N
  have hf : Integrable (share i) μ := share_integrable i μ
  have hd : Integrable (fun x => share i x - approximation i N x) μ :=
    integrable_bounded ((share_measurable i).sub (approximation_measurable i N)) C fun x => by
      rw [abs_of_nonneg (approximation_error hk i N x).1]
      exact (approximation_error hk i N x).2
  have hg : Integrable (approximation i N) μ := by
    convert hf.sub hd using 1
    ext x
    simp
  change |(∫ x, share i x ∂μ) - ∫ x, approximation i N x ∂μ| ≤ C
  rw [← integral_sub hf hg, abs_of_nonneg (integral_nonneg fun x => (approximation_error hk i N x).1)]
  calc
    _ ≤ ∫ _x, C ∂μ := integral_mono hd (integrable_const C) fun x =>
      (approximation_error hk i N x).2
    _ = C := by simp

private noncomputable def logistic (c t : ℝ) : ℝ :=
  (1 + c * Real.exp t)⁻¹

private lemma logistic_bounds {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    0 ≤ logistic c t ∧ logistic c t ≤ 1 := by
  have h : 1 ≤ 1 + c * Real.exp t := le_add_of_nonneg_right (mul_nonneg hc (Real.exp_pos t).le)
  have hp : 0 < 1 + c * Real.exp t := zero_lt_one.trans_le h
  exact ⟨inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ h⟩

private lemma logistic_measurable (c : ℝ) : Measurable (logistic c) := by
  unfold logistic
  fun_prop

private lemma logistic_integrable {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsFiniteMeasure μ] {X : E → ℝ} (hX : Measurable X) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun x => logistic c (X x)) μ :=
  integrable_bounded ((logistic_measurable c).comp hX) 1 fun x => by
    rw [abs_of_nonneg (logistic_bounds hc (X x)).1]
    exact (logistic_bounds hc (X x)).2

private lemma share_eq_inv {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    share i x = (1 + ∑ j ∈ Finset.univ.erase i, Real.exp (x j - x i))⁻¹ := by
  have he (j : Fin k) : Real.exp (x j - x i) = Real.exp (x j) / Real.exp (x i) :=
    Real.exp_sub _ _
  have hsum : 1 + ∑ j ∈ Finset.univ.erase i, Real.exp (x j - x i) =
      (∑ j, Real.exp (x j)) / Real.exp (x i) := by
    simp only [he, ← Finset.sum_div]
    rw [← Finset.sum_erase_add Finset.univ (fun j => Real.exp (x j)) (Finset.mem_univ i),
      add_div, div_self (Real.exp_pos _).ne', add_comm]
  rw [hsum, inv_div]
  rfl

private lemma share_le_average {k : ℕ} (hk : 2 ≤ k) (i : Fin k)
    (x : EuclideanSpace ℝ (Fin k)) :
    share i x ≤ (∑ j ∈ Finset.univ.erase i, logistic (k - 1 : ℕ) (x j - x i)) /
      (k - 1 : ℕ) := by
  let t := Finset.univ.erase i
  let c : ℝ := (k - 1 : ℕ)
  let e := fun j : Fin k => Real.exp (x j - x i)
  let d := fun j => 1 + c * e j
  let D : ℝ := 1 + ∑ j ∈ t, e j
  have hc : 0 < c := by dsimp [c]; exact_mod_cast (show 0 < k - 1 by omega)
  have hd (j : Fin k) : 0 < d j := by dsimp [d, e]; positivity
  have hD : 0 < D := by dsimp [D, e]; positivity
  have ht : (t.card : ℝ) = c := by
    simp [t, c, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hsum : ∑ j ∈ t, d j = c * D := by
    simp only [d, D, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, ht]
    ring
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (r := fun _ => (1 : ℝ))
    (f := d) (g := fun j => (d j)⁻¹) (fun j _ => (hd j).le)
    (fun j _ => inv_nonneg.mpr (hd j).le)
    (fun j _ => by simp [(hd j).ne'])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ht, hsum] at h
  rw [share_eq_inv]
  change D⁻¹ ≤ (∑ j ∈ t, (d j)⁻¹) / c
  rw [inv_eq_one_div, div_le_div_iff₀ hD hc, one_mul]
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = c ^ 2 := by ring
    _ ≤ _ := h.trans_eq (by ring)

private lemma logistic_symm (c t : ℝ) (hc : 0 ≤ c) :
    logistic c t + logistic c (-t) =
      1 - (c ^ 2 - 1) / (1 + c ^ 2 + 2 * c * Real.cosh t) := by
  have hp := Real.exp_pos t
  have ha : 0 < 1 + c * Real.exp t := by positivity
  have hb : 0 < 1 + c * (Real.exp t)⁻¹ := by positivity
  have hd : 0 < 1 + c ^ 2 + 2 * c * Real.cosh t := by
    have := Real.cosh_pos t
    positivity
  unfold logistic
  simp only [Real.cosh_eq, Real.exp_neg]
  have hd' : 1 + c ^ 2 + 2 * c * ((Real.exp t + (Real.exp t)⁻¹) / 2) ≠ 0 := by
    simpa only [Real.cosh_eq, Real.exp_neg] using hd.ne'
  field_simp [hp.ne', ha.ne', hb.ne', hd']
  ring

private lemma logistic_symm_le {c u v : ℝ} (hc : 1 ≤ c) (h : |u| ≤ |v|) :
    logistic c u + logistic c (-u) ≤ logistic c v + logistic c (-v) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  rw [logistic_symm c u hc0, logistic_symm c v hc0]
  apply sub_le_sub_left
  have hu := Real.cosh_pos u
  apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
  have hcosh := Real.cosh_le_cosh.mpr h
  gcongr

private lemma logistic_integral_mono {c a b : ℝ} (hc : 1 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ z, logistic c (a * z) ∂(gaussianReal 0 1)) ≤
      ∫ z, logistic c (b * z) ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  have hs : Measure.map (fun z : ℝ => -z) γ = γ := by
    simp only [γ, gaussianReal_map_neg, neg_zero]
  have hi (d : ℝ) : Integrable (fun z => logistic c (d * z)) γ :=
    logistic_integrable (by fun_prop) (zero_le_one.trans hc)
  have hin (d : ℝ) : Integrable (fun z => logistic c (-(d * z))) γ :=
    logistic_integrable (by fun_prop) (zero_le_one.trans hc)
  have heq (d : ℝ) : (∫ z, logistic c (-(d * z)) ∂γ) = ∫ z, logistic c (d * z) ∂γ := by
    have hm : Measurable (fun z : ℝ => -z) := by fun_prop
    have he := integral_map (μ := γ) hm.aemeasurable
      (f := fun z => logistic c (d * z))
      (((logistic_measurable c).comp (by fun_prop)).aestronglyMeasurable)
    rw [hs] at he
    simpa only [mul_neg] using he.symm
  have h := integral_mono ((hi a).add (hin a)) ((hi b).add (hin b)) fun z =>
    logistic_symm_le hc (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)];
                            exact mul_le_mul_of_nonneg_right hab (abs_nonneg _))
  change (∫ z, logistic c (a * z) + logistic c (-(a * z)) ∂γ) ≤
    (∫ z, logistic c (b * z) + logistic c (-(b * z)) ∂γ) at h
  rw [integral_add (hi a) (hin a), integral_add (hi b) (hin b), heq a, heq b] at h
  linarith

private lemma coordinate_memLp {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) :
    MemLp (fun x : EuclideanSpace ℝ (Fin k) => x j) 2 (multivariateGaussian 0 S) :=
  IsGaussian.memLp_dual _ (EuclideanSpace.proj j) _ (by norm_num)

private lemma gaussian_dual_mean {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) :
    ∫ x, L x ∂(multivariateGaussian 0 S) = 0 := by
  rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero]

private lemma gaussian_dual_map {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) :
    Measure.map L (multivariateGaussian 0 S) =
      gaussianReal 0 (Var[⇑L; multivariateGaussian 0 S]).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, gaussian_dual_mean]

private lemma gaussian_dual_scale {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (L : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) :
    Measure.map L (multivariateGaussian 0 S) =
      Measure.map (fun z => Real.sqrt (Var[⇑L; multivariateGaussian 0 S]) * z)
        (gaussianReal 0 1) := by
  rw [gaussian_dual_map, gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  exact (Real.coe_toNNReal _ (variance_nonneg _ _)).trans (Real.sq_sqrt (variance_nonneg _ _)).symm

private lemma difference_variance_bound {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {σ : ℝ} (hdiag : ∀ j, S j j = σ ^ 2) (i j : Fin k) :
    Var[fun x => x j - x i; multivariateGaussian 0 S] ≤ (2 * σ) ^ 2 := by
  let μ := multivariateGaussian 0 S
  let X (j : Fin k) := fun x : EuclideanSpace ℝ (Fin k) => x j
  have hX (j : Fin k) : MemLp (X j) 2 μ := coordinate_memLp S j
  have hC (j l : Fin k) : cov[X j, X l; μ] = S j l :=
    covariance_eval_multivariateGaussian hS j l
  have hplus := variance_nonneg (X j + X i) μ
  rw [← covariance_self ((hX j).add (hX i)).aemeasurable,
    covariance_add_left (hX j) (hX i) ((hX j).add (hX i)),
    covariance_add_right (hX j) (hX j) (hX i),
    covariance_add_right (hX i) (hX j) (hX i)] at hplus
  change Var[X j - X i; μ] ≤ _
  rw [← covariance_self ((hX j).sub (hX i)).aemeasurable,
    covariance_sub_left (hX j) (hX i) ((hX j).sub (hX i)),
    covariance_sub_right (hX j) (hX j) (hX i),
    covariance_sub_right (hX i) (hX j) (hX i)]
  simp only [hC, hdiag] at hplus ⊢
  linarith

private lemma vecMulVec_posSemidef {k : ℕ} (a : Fin k → ℝ) :
    (vecMulVec a a).PosSemidef := by
  let A := Matrix.replicateCol Unit a
  have h : vecMulVec a a = A * Aᴴ := by
    rw [vecMulVec_eq Unit]
    congr 1
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose A

private noncomputable def rankMap {k : ℕ} (a : Fin k → ℝ) :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.toLp 2 a)

private lemma rankMap_apply {k : ℕ} (a : Fin k → ℝ) (z : ℝ) (j : Fin k) :
    rankMap a z j = a j * z := by
  change z * a j = a j * z
  exact mul_comm _ _

private lemma rankOne_law {k : ℕ} (a : Fin k → ℝ) :
    multivariateGaussian 0 (vecMulVec a a) = Measure.map (rankMap a) (gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  let F := rankMap a
  let X (j : Fin k) := fun z : ℝ => a j * z
  have hX (j : Fin k) : MemLp (X j) 2 γ := (IsGaussian.memLp_two_id (μ := γ)).const_mul (a j)
  have hmean : ∫ x : ℝ, x ∂γ = 0 := integral_id_gaussianReal
  have hcov (j l : Fin k) : cov[X j, X l; γ] = a j * a l := by
    change cov[(fun z : ℝ => a j * id z), (fun z : ℝ => a l * id z); γ] = _
    rw [covariance_const_mul_left (X := id), covariance_const_mul_right (Y := id),
      covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
    simp
  have hF : (fun z => WithLp.toLp 2 (fun j => X j z)) = ⇑F := by
    funext z
    apply PiLp.ext
    intro j
    exact (rankMap_apply a z j).symm
  let : IsGaussian (Measure.map F γ) :=
    ((IsGaussian.hasGaussianLaw_id (μ := γ)).map_fun F).isGaussian_map
  apply IsGaussian.ext
  · change (∫ x, x ∂(multivariateGaussian 0 (vecMulVec a a))) = ∫ x, x ∂(Measure.map F γ)
    rw [integral_id_multivariateGaussian, F.integral_id_map IsGaussian.integrable_id, hmean, map_zero]
  · apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [covarianceBilin_multivariateGaussian (vecMulVec_posSemidef a) v w, ← hF,
      covarianceBilin_apply_pi hX v w]
    simp only [mulVec, dotProduct, vecMulVec_apply, hcov, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    ring

private lemma upper_is_bound {k : ℕ} (hk : 2 ≤ k) (i : Fin k) {σ : ℝ} (hσ : 0 ≤ σ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (hdiag : ∀ j, S j j = σ ^ 2) :
    meanShare S i ≤ upper k σ := by
  let μ := multivariateGaussian 0 S
  let γ := gaussianReal 0 1
  let t := Finset.univ.erase i
  let c : ℝ := (k - 1 : ℕ)
  let F (j : Fin k) : StrongDual ℝ (EuclideanSpace ℝ (Fin k)) :=
    EuclideanSpace.proj j - EuclideanSpace.proj i
  have hc : 1 ≤ c := by dsimp [c]; exact_mod_cast (show 1 ≤ k - 1 by omega)
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have ht : (t.card : ℝ) = c := by simp [t, c, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hInt (j : Fin k) : Integrable (fun x => logistic c (F j x)) μ :=
    logistic_integrable (F j).measurable hc0.le
  have hup (j : Fin k) : (∫ x, logistic c (F j x) ∂μ) ≤ upper k σ := by
    let a := Real.sqrt (Var[⇑(F j); μ])
    have ha : a ≤ 2 * σ := (Real.sqrt_le_left (by positivity)).2 (difference_variance_bound hS hdiag i j)
    rw [← integral_map (F j).measurable.aemeasurable (logistic_measurable c).aestronglyMeasurable,
      gaussian_dual_scale S (F j), integral_map (by exact Measurable.aemeasurable (by fun_prop))
        (logistic_measurable c).aestronglyMeasurable]
    change (∫ z, logistic c (a * z) ∂γ) ≤ ∫ z, logistic c (2 * σ * z) ∂γ
    exact logistic_integral_mono hc (Real.sqrt_nonneg _) ha
  calc
    meanShare S i ≤ ∫ x, (∑ j ∈ t, logistic c (F j x)) / c ∂μ :=
      integral_mono (share_integrable i μ)
        ((integrable_finsetSum t (fun j _ => hInt j)).div_const c)
        (share_le_average hk i)
    _ = (∑ j ∈ t, ∫ x, logistic c (F j x) ∂μ) / c := by
      rw [integral_div, integral_finsetSum t (fun j _ => hInt j)]
    _ ≤ (∑ _j ∈ t, upper k σ) / c :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hup j) hc0.le
    _ = upper k σ := by
      simp only [Finset.sum_const, nsmul_eq_mul, ht]
      field_simp [hc0.ne']

private lemma upper_attains {k : ℕ} (i : Fin k) (σ : ℝ) :
    ∃ S : Matrix (Fin k) (Fin k) ℝ,
      S.PosSemidef ∧ (∀ j, S j j = σ ^ 2) ∧ upper k σ = meanShare S i := by
  let a (j : Fin k) := if j = i then -σ else σ
  refine ⟨vecMulVec a a, vecMulVec_posSemidef a, ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [a, vecMulVec_apply, h, pow_two]
  · rw [meanShare, rankOne_law,
      integral_map (rankMap a).measurable.aemeasurable (share_measurable i).aestronglyMeasurable]
    unfold upper
    apply integral_congr_ae
    filter_upwards with z
    rw [share_eq_inv]
    have hdiff (j : Fin k) (hj : j ∈ Finset.univ.erase i) :
        rankMap a z j - rankMap a z i = 2 * σ * z := by
      rw [rankMap_apply a z j, rankMap_apply a z i]
      simp [a, Finset.ne_of_mem_erase hj]
      ring
    rw [Finset.sum_congr rfl (fun j hj => congrArg Real.exp (hdiff j hj))]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul]

private lemma upper_greatest (k : ℕ) (hk : 2 ≤ k) (i : Fin k) (σ : ℝ) (hσ : 0 ≤ σ) :
    IsGreatest {v : ℝ | ∃ S : Matrix (Fin k) (Fin k) ℝ,
      S.PosSemidef ∧ (∀ j, S j j = σ ^ 2) ∧ v = meanShare S i} (upper k σ) := by
  refine ⟨upper_attains i σ, ?_⟩
  rintro v ⟨S, hS, hdiag, rfl⟩
  exact upper_is_bound hk i hσ hS hdiag

private noncomputable def contrast (u v : ℝ) : ℝ :=
  (Real.exp u - Real.exp (-u)) / (Real.exp u + Real.exp (-u) + Real.exp v)

private lemma contrast_measurable : Measurable (fun p : ℝ × ℝ => contrast p.1 p.2) := by
  unfold contrast
  fun_prop

private lemma contrast_bound (u v : ℝ) : |contrast u v| ≤ 1 := by
  have hp : 0 < Real.exp u + Real.exp (-u) + Real.exp v := by positivity
  rw [contrast, abs_div, abs_of_pos hp, div_le_one hp, abs_le]
  constructor <;> linarith [Real.exp_pos u, Real.exp_pos (-u), Real.exp_pos v]

private lemma contrast_neg (u v : ℝ) : contrast (-u) v = -contrast u v := by
  unfold contrast
  rw [neg_neg, ← neg_div, neg_sub, add_comm (Real.exp (-u))]

private noncomputable def paired (a u w : ℝ) : ℝ :=
  contrast u (w + a * u) + contrast (-u) (w - a * u)

private lemma paired_neg_u (a u w : ℝ) : paired a (-u) w = paired a u w := by
  simp only [paired, mul_neg, neg_neg, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

private lemma paired_neg_a (a u w : ℝ) : paired (-a) u w = -paired a u w := by
  simp only [paired, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add, neg_add_rev]
  rw [contrast_neg u, contrast_neg u, neg_neg]
  exact (sub_eq_add_neg _ _).symm

private lemma paired_formula (a u w : ℝ) :
    paired a u w =
      ((Real.exp u - Real.exp (-u)) *
        (Real.exp (w - a * u) - Real.exp (w + a * u))) /
      ((Real.exp u + Real.exp (-u) + Real.exp (w + a * u)) *
        (Real.exp u + Real.exp (-u) + Real.exp (w - a * u))) := by
  unfold paired
  rw [contrast_neg]
  unfold contrast
  have hp : 0 < Real.exp u + Real.exp (-u) + Real.exp (w + a * u) := by positivity
  have hq : 0 < Real.exp u + Real.exp (-u) + Real.exp (w - a * u) := by positivity
  field_simp [hp.ne', hq.ne']
  ring

private lemma paired_nonpos {a : ℝ} (ha : 0 ≤ a) (u w : ℝ) : paired a u w ≤ 0 := by
  suffices h : ∀ v : ℝ, 0 ≤ v → paired a v w ≤ 0 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · rw [← paired_neg_u]
      exact h (-u) (neg_nonneg.mpr hu)
  intro v hv
  rw [paired_formula]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  · have h := mul_nonneg ha hv
    exact sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))

private lemma paired_neg_of_pos {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0) (w : ℝ) :
    paired a u w < 0 := by
  suffices h : ∀ v : ℝ, 0 < v → paired a v w < 0 by
    rcases lt_or_gt_of_ne hu with ht | ht
    · rw [← paired_neg_u]
      exact h (-u) (neg_pos.mpr ht)
    · exact h u ht
  intro v hv
  rw [paired_formula]
  apply div_neg_of_neg_of_pos _ (by positivity)
  apply mul_neg_of_pos_of_neg
  · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  · have h := mul_pos ha hv
    exact sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))

private lemma share_sub_contrast (x : EuclideanSpace ℝ (Fin 3)) :
    share 0 x - share 1 x =
      contrast ((x 0 - x 1) / 2) (x 2 - (x 0 + x 1) / 2) := by
  let m := (x 0 + x 1) / 2
  have h0 : (x 0 - x 1) / 2 = x 0 - m := by dsimp [m]; ring
  have h1 : -((x 0 - x 1) / 2) = x 1 - m := by dsimp [m]; ring
  unfold share contrast
  rw [Fin.sum_univ_three, h1, h0]
  change _ = (Real.exp (x 0 - m) - Real.exp (x 1 - m)) /
    (Real.exp (x 0 - m) + Real.exp (x 1 - m) + Real.exp (x 2 - m))
  simp only [Real.exp_sub]
  have hm := Real.exp_pos m
  have hp : 0 < Real.exp (x 0) + Real.exp (x 1) + Real.exp (x 2) := by positivity
  field_simp [hm.ne', hp.ne']

private lemma gaussian_dual_ae_zero {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (U : StrongDual ℝ (EuclideanSpace ℝ (Fin k)))
    (h : Var[⇑U; multivariateGaussian 0 S] = 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 S), U x = 0 := by
  rw [ae_iff]
  change multivariateGaussian 0 S (U ⁻¹' ({0} : Set ℝ)ᶜ) = 0
  rw [← Measure.map_apply U.measurable (measurableSet_singleton 0).compl,
    gaussian_dual_map, h]
  simp [gaussianReal_zero_var]

private lemma contrast_order {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ)
    (U V : StrongDual ℝ (EuclideanSpace ℝ (Fin k))) :
    (∫ x, contrast (U x) (V x) ∂(multivariateGaussian 0 S)) ≤ 0 ↔
      0 ≤ cov[⇑U, ⇑V; multivariateGaussian 0 S] := by
  let μ := multivariateGaussian 0 S
  let d := Var[⇑U; μ]
  let b := cov[⇑U, ⇑V; μ]
  change (∫ x, contrast (U x) (V x) ∂μ) ≤ 0 ↔ 0 ≤ b
  by_cases hd : d = 0
  · have hU := gaussian_dual_ae_zero S U hd
    have heq : (∫ x, contrast (U x) (V x) ∂μ) = 0 := by
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hU] with x hx
      simp [hx, contrast]
    have hb : b = 0 := by
      unfold b covariance
      rw [gaussian_dual_mean S U, ← integral_zero]
      apply integral_congr_ae
      filter_upwards [hU] with x hx
      simp [hx]
    simp [heq, hb]
  have hdpos : 0 < d := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hd)
  let a := b / d
  let W := V - a • U
  have hUlp : MemLp (⇑U) 2 μ := IsGaussian.memLp_dual _ U _ (by norm_num)
  have hVlp : MemLp (⇑V) 2 μ := IsGaussian.memLp_dual _ V _ (by norm_num)
  have hcov : cov[⇑U, ⇑W; μ] = 0 := by
    change cov[⇑U, (⇑V) - a • (⇑U); μ] = 0
    rw [covariance_sub_right hUlp hVlp (hUlp.const_smul a), covariance_smul_right,
      covariance_self U.measurable.aemeasurable]
    change b - a * d = 0
    dsimp [a]
    field_simp
    ring
  let P := fun x => (U x, W x)
  have hP : Measurable P := U.measurable.prodMk W.measurable
  have hPG : HasGaussianLaw P μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (U.prod W)
  have hPmap : Measure.map P μ = (Measure.map U μ).prod (Measure.map W μ) :=
    (hPG.indepFun_of_covariance_eq_zero hcov).map_prod_eq_prod_map_map
      U.measurable.aemeasurable W.measurable.aemeasurable
  let flip := fun p : ℝ × ℝ => (-p.1, p.2)
  have hfm : Measurable flip := by dsimp [flip]; fun_prop
  have hflip : Measure.map flip (Measure.map P μ) = Measure.map P μ := by
    rw [hPmap]
    change Measure.map (Prod.map (fun z : ℝ => -z) id) _ = _
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_id, gaussian_dual_map, gaussianReal_map_neg, neg_zero]
  let g := fun p : ℝ × ℝ => contrast p.1 (p.2 + a * p.1)
  have hg : Measurable g := contrast_measurable.comp
    (show Measurable (fun p : ℝ × ℝ => (p.1, p.2 + a * p.1)) by fun_prop)
  have hpull := integral_map (μ := Measure.map P μ) hfm.aemeasurable hg.aestronglyMeasurable
  rw [hflip, integral_map hP.aemeasurable hg.aestronglyMeasurable] at hpull
  change (∫ x, g (P x) ∂μ) = ∫ p, (g ∘ flip) p ∂(Measure.map P μ) at hpull
  rw [integral_map hP.aemeasurable (hg.comp hfm).aestronglyMeasurable] at hpull
  have hV (x : EuclideanSpace ℝ (Fin k)) : W x + a * U x = V x := by
    change V x - a * U x + a * U x = V x
    ring
  have heq : (∫ x, contrast (U x) (V x) ∂μ) =
      ∫ x, contrast (-U x) (W x - a * U x) ∂μ := by
    change (∫ x, contrast (U x) (W x + a * U x) ∂μ) =
      ∫ x, contrast (-U x) (W x + a * -U x) ∂μ at hpull
    simpa only [hV, mul_neg, ← sub_eq_add_neg] using hpull
  have hL : Integrable (fun x => contrast (U x) (W x + a * U x)) μ :=
    integrable_bounded (hg.comp hP) 1 (fun x => contrast_bound _ _)
  have hR : Integrable (fun x => contrast (-U x) (W x - a * U x)) μ := by
    apply integrable_bounded
    · simpa only [Function.comp_def, g, flip, P, mul_neg, ← sub_eq_add_neg] using
        (hg.comp hfm).comp hP
    · exact fun x => contrast_bound _ _
  have hsum : (∫ x, paired a (U x) (W x) ∂μ) = 2 * ∫ x, contrast (U x) (V x) ∂μ := by
    change (∫ x, contrast (U x) (W x + a * U x) +
      contrast (-U x) (W x - a * U x) ∂μ) = _
    rw [integral_add hL hR]
    simp only [hV, ← heq]
    ring
  constructor
  · intro h
    by_contra! hb
    have ha : 0 < -a := neg_pos.mpr (div_neg_of_neg_of_pos hb hdpos)
    have hnonneg (x : EuclideanSpace ℝ (Fin k)) : 0 ≤ paired a (U x) (W x) := by
      have hn := paired_nonpos ha.le (U x) (W x)
      rwa [paired_neg_a, neg_nonpos] at hn
    have hpos (x : EuclideanSpace ℝ (Fin k)) (hx : U x ≠ 0) :
        0 < paired a (U x) (W x) := by
      have hn := paired_neg_of_pos ha hx (W x)
      rwa [paired_neg_a, neg_neg_iff_pos] at hn
    have hmeasure : 0 < μ {x | U x ≠ 0} := by
      rw [pos_iff_ne_zero]
      intro hz
      have hU : (⇑U) =ᵐ[μ] 0 := by rwa [Filter.EventuallyEq, ae_iff]
      exact hd ((variance_congr hU).trans (variance_zero μ))
    have hsupport : {x | U x ≠ 0} ⊆ Function.support (fun x => paired a (U x) (W x)) :=
      fun x hx => (hpos x hx).ne'
    have hstrict := (integral_pos_iff_support_of_nonneg hnonneg (hL.add hR)).2
      (hmeasure.trans_le (measure_mono hsupport))
    change 0 < ∫ x, paired a (U x) (W x) ∂μ at hstrict
    rw [hsum] at hstrict
    linarith
  · intro hb
    have hnonpos : (∫ x, paired a (U x) (W x) ∂μ) ≤ 0 :=
      integral_nonpos fun x => paired_nonpos (div_nonneg hb hdpos.le) (U x) (W x)
    rw [hsum] at hnonpos
    linarith

private lemma three_order (S : Matrix (Fin 3) (Fin 3) ℝ) (σ : ℝ)
    (hS : S.PosSemidef) (hdiag : ∀ j, S j j = σ ^ 2) :
    meanShare S 0 ≤ meanShare S 1 ↔ S 1 2 ≤ S 0 2 := by
  let μ := multivariateGaussian 0 S
  let X (j : Fin 3) := fun x : EuclideanSpace ℝ (Fin 3) => x j
  let U : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := (1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) - EuclideanSpace.proj 1)
  let V : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (2 : Fin 3) - (1 / 2 : ℝ) •
    (EuclideanSpace.proj (0 : Fin 3) + EuclideanSpace.proj 1)
  have hx (j : Fin 3) : MemLp (X j) 2 μ := coordinate_memLp S j
  have hC (j l : Fin 3) : cov[X j, X l; μ] = S j l :=
    covariance_eval_multivariateGaussian hS j l
  have hC' (j : Fin 3) : cov[X j, ⇑V; μ] = S j 2 - (1 / 2 : ℝ) * (S j 0 + S j 1) := by
    change cov[X j, X 2 - (1 / 2 : ℝ) • (X 0 + X 1); μ] = _
    rw [covariance_sub_right (hx j) (hx 2) (((hx 0).add (hx 1)).const_smul _),
      covariance_smul_right, covariance_add_right (hx j) (hx 0) (hx 1)]
    simp only [hC]
  have hCov : cov[⇑U, ⇑V; μ] = (S 0 2 - S 1 2) / 2 := by
    change cov[(1 / 2 : ℝ) • (X 0 - X 1), ⇑V; μ] = _
    rw [covariance_smul_left, covariance_sub_left (hx 0) (hx 1)
      (IsGaussian.memLp_dual _ V _ (by norm_num)), hC', hC', hdiag, hdiag]
    have hsym : S 1 0 = S 0 1 := by simpa using hS.isHermitian.apply 0 1
    rw [hsym]
    ring
  have hcontrast (x : EuclideanSpace ℝ (Fin 3)) :
      share 0 x - share 1 x = contrast (U x) (V x) := by
    rw [share_sub_contrast]
    change contrast ((x 0 - x 1) / 2) (x 2 - (x 0 + x 1) / 2) =
      contrast ((1 / 2) * (x 0 - x 1)) (x 2 - (1 / 2) * (x 0 + x 1))
    congr 1 <;> ring
  unfold meanShare
  rw [← sub_nonpos, ← integral_sub (share_integrable 0 μ) (share_integrable 1 μ)]
  simp only [hcontrast]
  change (∫ x, contrast (U x) (V x) ∂μ) ≤ 0 ↔ _
  rw [contrast_order S U V, hCov]
  constructor <;> intro h <;> linarith

end Mo164805

theorem OMA.solution : type_of% @OMA.S_mo_164805.main := by
  exact ⟨Mo164805.upper_greatest,
    fun _ hk i S _ N => Mo164805.approximation_integral hk i S N,
    Mo164805.three_order⟩
