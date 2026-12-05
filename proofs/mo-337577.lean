import OMAStatements.S_mo_337577

open MeasureTheory ProbabilityTheory OMA.S_mo_337577

namespace OMA.P_mo_337577

/-! ### Section 0: Elementary Cauchy–Schwarz & Noise/Product Measure Foundations -/

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ}
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ)
    (hAB : Integrable (fun x => A x * B x) μ) :
    |∫ x, A x * B x ∂μ| ≤
      Real.sqrt (∫ x, (A x) ^ 2 ∂μ) * Real.sqrt (∫ x, (B x) ^ 2 ∂μ) := by
  set a := ∫ x, (A x) ^ 2 ∂μ
  set b := ∫ x, A x * B x ∂μ
  set c := ∫ x, (B x) ^ 2 ∂μ
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg (A x)
  have hc : 0 ≤ c := integral_nonneg fun x => sq_nonneg (B x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * A x + B x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have h1 : Integrable (fun x => t ^ 2 * (A x) ^ 2) μ := hA2.const_mul (t ^ 2)
    have h2 : Integrable (fun x => (2 * t) * (A x * B x)) μ := hAB.const_mul (2 * t)
    have h12 : Integrable (fun x => t ^ 2 * (A x) ^ 2 + (2 * t) * (A x * B x)) μ := h1.add h2
    have hexp : (fun x => (t * A x + B x) ^ 2) =
        fun x => (t ^ 2 * (A x) ^ 2 + (2 * t) * (A x * B x)) + (B x) ^ 2 := by
      ext x
      ring
    rw [hexp, integral_add h12 hB2, integral_add h1 h2, integral_const_mul,
        integral_const_mul] at hnn
    linarith
  have hdisc : b ^ 2 ≤ a * c := by
    rcases eq_or_lt_of_le ha with ha0 | hapos
    · have hb0 : b = 0 := by
        by_contra hbne
        have h := hquad (-(c + 1) / (2 * b))
        rw [← ha0] at h
        have hsimp : (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by
          field_simp [hbne]
          ring
        linarith
      rw [hb0, ← ha0]
      norm_num
    · have h := hquad (-b / a)
      have hsimp : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = c - b ^ 2 / a := by
        field_simp [hapos.ne']
        ring
      rw [hsimp] at h
      have h1 : b ^ 2 / a ≤ c := by linarith
      have h2 := (div_le_iff₀ hapos).mp h1
      linarith
  calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha c

private lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ}
    (hAm : AEStronglyMeasurable A μ) (hBm : AEStronglyMeasurable B μ)
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ) :
    Integrable (fun x => A x * B x) μ := by
  refine ((hA2.add hB2).div_const 2).mono' (hAm.mul hBm) (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (|A x| - |B x|) ^ 2 := sq_nonneg _
  have h2 : |A x * B x| = |A x| * |B x| := abs_mul _ _
  have h3 : |A x| ^ 2 = (A x) ^ 2 := sq_abs _
  have h4 : |B x| ^ 2 = (B x) ^ 2 := sq_abs _
  nlinarith

private lemma integrable_of_sq_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {A : α → ℝ}
    (hAm : AEStronglyMeasurable A μ) (hA2 : Integrable (fun x => (A x) ^ 2) μ) :
    Integrable A μ := by
  refine ((integrable_const (1 : ℝ)).add hA2).mono' hAm (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (|A x| - 1) ^ 2 := sq_nonneg _
  have h2 : |A x| ^ 2 = (A x) ^ 2 := sq_abs _
  nlinarith

private lemma integrable_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ}
    (hAm : AEStronglyMeasurable A μ) (hBm : AEStronglyMeasurable B μ)
    (hA2 : Integrable (fun x => (A x) ^ 2) μ)
    (hB2 : Integrable (fun x => (B x) ^ 2) μ) :
    Integrable (fun x => (A x - B x) ^ 2) μ := by
  have heq : (fun x => (A x - B x) ^ 2) =
      fun x => (A x) ^ 2 - 2 * (A x * B x) + (B x) ^ 2 := by
    ext x
    ring
  rw [heq]
  exact (hA2.sub ((integrable_mul_of_sq hAm hBm hA2 hB2).const_mul 2)).add hB2

private lemma noiseMeasure_isProb {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    IsProbabilityMeasure (noiseMeasure f) := by
  refine ⟨?_⟩
  unfold noiseMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable
    (Filter.Eventually.of_forall fun z => (hf.pos z).le)]
  rw [hf.integral_eq_one, ENNReal.ofReal_one]

private lemma noiseModel_sigma_pos {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    0 < σsq := by
  have hnn : 0 ≤ σsq := by
    rw [← hf.var_eq]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg z) (hf.pos z).le
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hzero : ∫ z : ℝ, z ^ 2 * f z = 0 := hf.var_eq.trans h0.symm
    have hae : (fun z : ℝ => z ^ 2 * f z) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => mul_nonneg (sq_nonneg z) (hf.pos z).le)
        hf.integrable_sq_mul).mp hzero
    have hsub : ({(0 : ℝ)}ᶜ : Set ℝ) ⊆ {z : ℝ | z ^ 2 * f z ≠ 0} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz ⊢
      exact mul_ne_zero (pow_ne_zero 2 hz) (hf.pos z).ne'
    have hnull : volume ({(0 : ℝ)}ᶜ : Set ℝ) = 0 :=
      measure_mono_null hsub (by simpa [Filter.EventuallyEq, ae_iff] using hae)
    have huniv : volume (Set.univ : Set ℝ) = 0 := by
      have : (Set.univ : Set ℝ) = {0} ∪ ({0}ᶜ) := (Set.union_compl_self {0}).symm
      rw [this]
      exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull])) zero_le
    have htop : volume (Set.univ : Set ℝ) = ⊤ := Real.volume_univ
    rw [htop] at huniv
    exact ENNReal.top_ne_zero huniv
  · exact hpos

private lemma priorModel_tau_nonneg {π : Measure ℝ} {μR τsq : ℝ} (hπ : PriorModel π μR τsq) :
    0 ≤ τsq := by
  rw [← hπ.var_eq]
  exact integral_nonneg fun r => sq_nonneg _

private lemma iidMeasure_isProb (n : ℕ) {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    IsProbabilityMeasure (iidMeasure n f) := by
  have := noiseMeasure_isProb hf
  unfold iidMeasure
  infer_instance

private lemma integral_noiseMeasure {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) (g : ℝ → ℝ) :
    ∫ z, g z ∂(noiseMeasure f) = ∫ z, f z * g z := by
  unfold noiseMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (hf.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [ENNReal.toReal_ofReal (hf.pos z).le]

private lemma integrable_noiseMeasure_iff {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq)
    (g : ℝ → ℝ) :
    Integrable g (noiseMeasure f) ↔ Integrable (fun z => f z * g z) volume := by
  unfold noiseMeasure
  have h1 := integrable_withDensity_iff (μ := volume) (f := fun z => ENNReal.ofReal (f z))
    (g := g) hf.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)
  have h_ae : (fun z => g z * (ENNReal.ofReal (f z)).toReal) = fun z => f z * g z := by
    ext z
    rw [ENNReal.toReal_ofReal (hf.pos z).le, mul_comm]
  rw [h_ae] at h1
  exact h1

private lemma iidMeasure_eq_withDensity (n : ℕ) {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    iidMeasure n f =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun z => ENNReal.ofReal (∏ i : Fin n, f (z i))) := by
  have := noiseMeasure_isProb hf
  unfold iidMeasure
  refine Measure.pi_eq (μ := fun _ : Fin n => noiseMeasure f) fun s hs => ?_
  have hmeas_prod : Measurable (fun z : Fin n → ℝ => ∏ i : Fin n, f (z i)) :=
    Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_pi_apply i)
  have hint_prod : Integrable (fun z : Fin n → ℝ => ∏ i : Fin n, f (z i)) volume :=
    Integrable.fintype_prod fun _ => hf.integrable
  have hprod_nn : ∀ z : Fin n → ℝ, 0 ≤ ∏ i : Fin n, f (z i) :=
    fun z => Finset.prod_nonneg fun i _ => (hf.pos (z i)).le
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod.integrableOn
    (Filter.Eventually.of_forall hprod_nn)]
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun z : Fin n → ℝ => ∏ i : Fin n, f (z i)) =
      fun z => ∏ i : Fin n, (s i).indicator f (z i) := by
    ext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i trivial)]
    · rw [Set.indicator_of_notMem hz]
      simp only [Set.mem_pi, Set.mem_univ, forall_const] at hz
      push Not at hz
      obtain ⟨i₀, hi₀⟩ := hz
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ f)
  rw [hind, integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ =>
    integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => (hf.pos _).le) t]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i),
      ofReal_integral_eq_lintegral_ofReal (hf.integrable.integrableOn)
        (Filter.Eventually.of_forall fun z => (hf.pos z).le),
      ← withDensity_apply _ (hs i)]
  rfl

private lemma integral_iidMeasure {n : ℕ} {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq)
    (g : (Fin n → ℝ) → ℝ) :
    ∫ z : Fin n → ℝ, g z ∂(iidMeasure n f) =
      ∫ z : Fin n → ℝ, (∏ i : Fin n, f (z i)) * g z := by
  rw [iidMeasure_eq_withDensity n hf]
  have hmeas_prod : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (z i))) :=
    (Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_prod
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hnn : 0 ≤ ∏ i : Fin n, f (z i) := Finset.prod_nonneg fun i _ => (hf.pos (z i)).le
  simp [ENNReal.toReal_ofReal hnn]

private lemma integrable_iidMeasure_iff {n : ℕ} {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq)
    (g : (Fin n → ℝ) → ℝ) :
    Integrable g (iidMeasure n f) ↔
      Integrable (fun z : Fin n → ℝ => (∏ i : Fin n, f (z i)) * g z) volume := by
  rw [iidMeasure_eq_withDensity n hf]
  have hmeas_prod : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (z i))) :=
    (Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  have h1 := integrable_withDensity_iff (μ := (volume : Measure (Fin n → ℝ)))
    (f := fun z => ENNReal.ofReal (∏ i : Fin n, f (z i)))
    (g := g) hmeas_prod (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)
  have h_ae : (fun z : Fin n → ℝ =>
      g z * (ENNReal.ofReal (∏ i : Fin n, f (z i))).toReal) =
      fun z => (∏ i : Fin n, f (z i)) * g z := by
    ext z
    have hnn : 0 ≤ ∏ i : Fin n, f (z i) := Finset.prod_nonneg fun i _ => (hf.pos (z i)).le
    rw [ENNReal.toReal_ofReal hnn, mul_comm]
  rw [h_ae] at h1
  exact h1

private lemma lintegral_iidMeasure {n : ℕ} {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq)
    {g : (Fin n → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ z : Fin n → ℝ, g z ∂(iidMeasure n f) =
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f (z i)) * g z := by
  rw [iidMeasure_eq_withDensity n hf]
  have hmeas_prod : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (z i))) :=
    (Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul _ hmeas_prod hg

private lemma integral_eval_iidMeasure {n : ℕ} {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq)
    (i : Fin n) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z : Fin n → ℝ, g (z i) ∂(iidMeasure n f) = ∫ t : ℝ, g t ∂(noiseMeasure f) := by
  have := noiseMeasure_isProb hf
  have hmp := measurePreserving_eval (fun _ : Fin n => noiseMeasure f) i
  have h := integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable
    (μ := iidMeasure n f)
  change ∫ y : ℝ, g y ∂(Measure.map (Function.eval i) (Measure.pi fun _ : Fin n => noiseMeasure f)) =
    ∫ z : Fin n → ℝ, g (z i) ∂(iidMeasure n f) at h
  rw [hmp.map_eq] at h
  exact h.symm

private lemma integral_iid_avg_sq {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {σsq : ℝ}
    (hf : NoiseModel f σsq) {h : ℝ → ℝ}
    (hm : Measurable h)
    (hh2 : Integrable (fun t => (h t) ^ 2) (noiseMeasure f))
    (hh0 : ∫ t, h t ∂(noiseMeasure f) = 0) :
    Integrable (fun z : Fin n → ℝ => ((n : ℝ)⁻¹ * ∑ i : Fin n, h (z i)) ^ 2) (iidMeasure n f) ∧
    ∫ z : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, h (z i)) ^ 2 ∂(iidMeasure n f) =
      (∫ t, (h t) ^ 2 ∂(noiseMeasure f)) / (n : ℝ) := by
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  have hcomp_sq : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => (h (z i)) ^ 2) (iidMeasure n f) := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => noiseMeasure f) i).integrable_comp_of_integrable
      hh2
  have hcomp_m : ∀ i : Fin n, Measurable (fun z : Fin n → ℝ => h (z i)) :=
    fun i => hm.comp (measurable_pi_apply i)
  have hcomp_prod : ∀ i j : Fin n,
      Integrable (fun z : Fin n → ℝ => h (z i) * h (z j)) (iidMeasure n f) :=
    fun i j => integrable_mul_of_sq (hcomp_m i).aestronglyMeasurable
      (hcomp_m j).aestronglyMeasurable (hcomp_sq i) (hcomp_sq j)
  have hexp : (fun z : Fin n → ℝ => ((n : ℝ)⁻¹ * ∑ i : Fin n, h (z i)) ^ 2) =
      fun z => ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, h (z i) * h (z j) := by
    ext z
    rw [mul_pow, sq (∑ i : Fin n, h (z i)), Finset.sum_mul_sum]
  have hint : Integrable (fun z : Fin n → ℝ => ((n : ℝ)⁻¹ * ∑ i : Fin n, h (z i)) ^ 2)
      (iidMeasure n f) := by
    rw [hexp]
    exact (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hcomp_prod i j).const_mul _
  refine ⟨hint, ?_⟩
  rw [hexp, integral_const_mul,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hcomp_prod i j]
  have hpair : ∀ i j : Fin n,
      ∫ z : Fin n → ℝ, h (z i) * h (z j) ∂(iidMeasure n f) =
        if i = j then ∫ t, (h t) ^ 2 ∂(noiseMeasure f) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hsq : (fun z : Fin n → ℝ => h (z i) * h (z i)) = fun z => (h (z i)) ^ 2 := by
        ext z; ring
      rw [hsq]
      exact integral_eval_iidMeasure hf i (hm.pow_const 2)
    · have hprod_eq : (fun z : Fin n → ℝ => h (z i) * h (z j)) =
          fun z => ∏ k : Fin n, (if k = i ∨ k = j then h (z k) else 1) := by
        ext z
        have h1 : ∏ k : Fin n, (if k = i ∨ k = j then h (z k) else 1) =
            ∏ k ∈ ({i, j} : Finset (Fin n)), h (z k) := by
          rw [← Finset.prod_filter]
          have hfilt : Finset.univ.filter (fun k : Fin n => k = i ∨ k = j) = {i, j} := by
            ext k; simp
          rw [hfilt]
        rw [h1, Finset.prod_pair hij]
      rw [hprod_eq]
      unfold iidMeasure
      rw [integral_fintype_prod_eq_prod (f := fun k t => if k = i ∨ k = j then h t else 1)]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hh0]
  have hinner : ∀ i : Fin n,
      ∫ z : Fin n → ℝ, (∑ j : Fin n, h (z i) * h (z j)) ∂(iidMeasure n f) =
        ∫ t, (h t) ^ 2 ∂(noiseMeasure f) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hcomp_prod i j]
    simp [hpair]
  rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

/-! ### Section 1: Measurability, Automatic `L²` Integrability, Symmetry, Orthogonality, and Bayes MSE -/

private lemma measurable_postMean (n : ℕ) (π : Measure ℝ) [IsProbabilityMeasure π]
    {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    Measurable (postMean (n := n) π f) := by
  have hm_w : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i : Fin n, f (p.1 i - p.2)) :=
    Finset.measurable_prod _ fun i _ =>
      hf.measurable.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)
  have hm_num : Measurable (fun x : Fin n → ℝ => ∫ r : ℝ, r * (∏ i : Fin n, f (x i - r)) ∂π) :=
    (measurable_snd.mul hm_w).stronglyMeasurable.integral_prod_right'.measurable
  have hm_den : Measurable (margLik (n := n) π f) :=
    hm_w.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_num.div hm_den

private lemma postMean_symm {n : ℕ} (π : Measure ℝ) (f : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    postMean π f (x ∘ σ) = postMean π f x := by
  unfold postMean margLik
  have hprod : ∀ r : ℝ, ∏ i : Fin n, f ((x ∘ σ) i - r) = ∏ i : Fin n, f (x i - r) :=
    fun r => Equiv.prod_comp σ (fun i => f (x i - r))
  simp_rw [hprod]

private lemma lintegral_prod_shift_eq {n : ℕ} (π : Measure ℝ) [IsProbabilityMeasure π]
    {g : ℝ × (Fin n → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ p : ℝ × (Fin n → ℝ), g (p.1, fun i => p.1 + p.2 i) ∂(π.prod volume) =
      ∫⁻ p : ℝ × (Fin n → ℝ), g p ∂(π.prod volume) := by
  have hcomp : Measurable (fun p : ℝ × (Fin n → ℝ) => g (p.1, fun i => p.1 + p.2 i)) :=
    hg.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)))
  rw [lintegral_prod _ hcomp.aemeasurable, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hshift : (fun z : Fin n → ℝ => g (r, fun i => r + z i)) =
      fun z => g (r, (fun _ => r) + z) := rfl
  rw [hshift]
  exact lintegral_add_left_eq_self (fun x => g (r, x)) (fun _ => r)

private lemma ae_integrable_and_pos_margLik {n : ℕ} {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq) :
    ∀ᵐ x : Fin n → ℝ ∂volume,
      Integrable (fun r : ℝ => (1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) π ∧
      0 < margLik π f x ∧
      (postMean π f x) ^ 2 * margLik π f x ≤
        ∫ r : ℝ, r ^ 2 * (∏ i : Fin n, f (x i - r)) ∂π := by
  have := hπ.isProb
  have hm_w : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i : Fin n, f (p.1 i - p.2)) :=
    Finset.measurable_prod _ fun i _ =>
      hf.measurable.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)
  have hm_dom : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal ((1 + p.2 ^ 2) * ∏ i : Fin n, f (p.1 i - p.2))) :=
    ((measurable_const.add (measurable_snd.pow_const 2)).mul hm_w).ennreal_ofReal
  have hfin_tot :
      ∫⁻ x : Fin n → ℝ,
        (∫⁻ r : ℝ, ENNReal.ofReal ((1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) ∂π) ∂volume < ⊤ := by
    rw [lintegral_lintegral_swap hm_dom.aemeasurable]
    have hinner : ∀ r : ℝ,
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) ∂volume =
          ENNReal.ofReal (1 + r ^ 2) := by
      intro r
      have hnn : 0 ≤ 1 + r ^ 2 := by positivity
      have hmul : (fun x : Fin n → ℝ =>
          ENNReal.ofReal ((1 + r ^ 2) * ∏ i : Fin n, f (x i - r))) =
          fun x => ENNReal.ofReal (1 + r ^ 2) * ENNReal.ofReal (∏ i : Fin n, f (x i - r)) := by
        ext x
        exact ENNReal.ofReal_mul hnn
      have hm_fx : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (x i - r))) :=
        (Finset.measurable_prod _ fun i _ =>
          hf.measurable.comp ((measurable_pi_apply i).sub measurable_const)).ennreal_ofReal
      rw [hmul, lintegral_const_mul _ hm_fx]
      have htrans : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f (x i - r)) ∂volume =
          ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f (z i)) ∂volume := by
        have : (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (x i - r))) =
            fun x => ENNReal.ofReal (∏ i : Fin n, f ((x + (fun _ : Fin n => -r)) i)) := by
          ext x
          simp [sub_eq_add_neg]
        rw [this]
        exact lintegral_add_right_eq_self
          (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (z i))) (fun _ : Fin n => -r)
      rw [htrans]
      have hint_prod : Integrable (fun z : Fin n → ℝ => ∏ i : Fin n, f (z i)) volume :=
        Integrable.fintype_prod fun _ => hf.integrable
      rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
        (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => (hf.pos (z i)).le)]
      rw [integral_fintype_prod_volume_eq_pow, hf.integral_eq_one, one_pow, ENNReal.ofReal_one,
          mul_one]
    simp_rw [hinner]
    have hint1 : Integrable (fun r : ℝ => 1 + r ^ 2) π :=
      (integrable_const (1 : ℝ)).add hπ.integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun r => by positivity)]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x : Fin n → ℝ ∂volume,
      ∫⁻ r : ℝ, ENNReal.ofReal ((1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) ∂π < ⊤ :=
    ae_lt_top (hm_dom.lintegral_prod_right') hfin_tot.ne
  filter_upwards [hae_lt] with x hx_lt
  have hwx_m : Measurable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) :=
    Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_const.sub measurable_id)
  have hwx_pos : ∀ r : ℝ, 0 < ∏ i : Fin n, f (x i - r) :=
    fun r => Finset.prod_pos fun i _ => hf.pos (x i - r)
  have hint_dom : Integrable (fun r : ℝ => (1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) π := by
    refine ⟨((measurable_const.add (measurable_id.pow_const 2)).mul hwx_m).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun r : ℝ => ‖(1 + r ^ 2) * ∏ i : Fin n, f (x i - r)‖ₑ) =
        fun r => ENNReal.ofReal ((1 + r ^ 2) * ∏ i : Fin n, f (x i - r)) := by
      ext r
      rw [Real.enorm_eq_ofReal (mul_nonneg (by positivity) (hwx_pos r).le)]
    rw [heq]
    exact hx_lt
  have hint_w : Integrable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) π :=
    hint_dom.mono' hwx_m.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (hwx_pos r).le]
      nlinarith [sq_nonneg r, hwx_pos r])
  have hint_rw : Integrable (fun r : ℝ => r * ∏ i : Fin n, f (x i - r)) π :=
    hint_dom.mono' (measurable_id.mul hwx_m).aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwx_pos r)]
      have h1 : |r| ≤ 1 + r ^ 2 := by
        have : 0 ≤ (|r| - 1) ^ 2 := sq_nonneg _
        have : |r| ^ 2 = r ^ 2 := sq_abs r
        nlinarith
      nlinarith [hwx_pos r])
  have hint_r2w : Integrable (fun r : ℝ => r ^ 2 * ∏ i : Fin n, f (x i - r)) π :=
    hint_dom.mono' ((measurable_id.pow_const 2).mul hwx_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (hwx_pos r).le)]
        nlinarith [hwx_pos r])
  have hZ_pos : 0 < margLik π f x := by
    unfold margLik
    rw [integral_pos_iff_support_of_nonneg (fun r => (hwx_pos r).le) hint_w]
    have hsupp : Function.support (fun r : ℝ => ∏ i : Fin n, f (x i - r)) = Set.univ := by
      ext r
      simp [(hwx_pos r).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hcs : (postMean π f x) ^ 2 * margLik π f x ≤
      ∫ r : ℝ, r ^ 2 * (∏ i : Fin n, f (x i - r)) ∂π := by
    set m := postMean π f x
    have hnn : 0 ≤ ∫ r : ℝ, (r - m) ^ 2 * (∏ i : Fin n, f (x i - r)) ∂π :=
      integral_nonneg fun r => mul_nonneg (sq_nonneg _) (hwx_pos r).le
    have hsub1 : Integrable (fun r : ℝ =>
        r ^ 2 * (∏ i : Fin n, f (x i - r)) - (2 * m) * (r * (∏ i : Fin n, f (x i - r)))) π :=
      hint_r2w.sub (hint_rw.const_mul (2 * m))
    have hexp : (fun r : ℝ => (r - m) ^ 2 * (∏ i : Fin n, f (x i - r))) =
        fun r => (r ^ 2 * (∏ i : Fin n, f (x i - r)) -
          (2 * m) * (r * (∏ i : Fin n, f (x i - r)))) +
          m ^ 2 * (∏ i : Fin n, f (x i - r)) := by
      ext r; ring
    rw [hexp, integral_add hsub1 (hint_w.const_mul (m ^ 2)),
        integral_sub hint_r2w (hint_rw.const_mul (2 * m)),
        integral_const_mul, integral_const_mul] at hnn
    have hm_mul : m * margLik π f x = ∫ r : ℝ, r * (∏ i : Fin n, f (x i - r)) ∂π :=
      div_mul_cancel₀ _ hZ_pos.ne'
    change 0 ≤ (∫ r : ℝ, r ^ 2 * (∏ i : Fin n, f (x i - r)) ∂π) -
        2 * m * (∫ r : ℝ, r * (∏ i : Fin n, f (x i - r)) ∂π) + m ^ 2 * margLik π f x at hnn
    rw [← hm_mul] at hnn
    nlinarith
  exact ⟨hint_dom, hZ_pos, hcs⟩

private lemma integrable_postMean_sq_prod {n : ℕ} {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => (postMean π f (fun i => p.1 + p.2 i)) ^ 2)
      (π.prod (iidMeasure n f)) := by
  have := hπ.isProb
  have := iidMeasure_isProb n hf
  have hm_pm : Measurable (postMean (n := n) π f) := measurable_postMean n π hf
  have hm_comp : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      (postMean π f (fun i => p.1 + p.2 i)) ^ 2) :=
    (hm_pm.comp (measurable_pi_lambda _ fun i =>
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).pow_const 2
  refine ⟨hm_comp.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq_enorm : (fun p : ℝ × (Fin n → ℝ) =>
      ‖(postMean π f (fun i => p.1 + p.2 i)) ^ 2‖ₑ) =
      fun p => ENNReal.ofReal ((postMean π f (fun i => p.1 + p.2 i)) ^ 2) := by
    ext p
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [heq_enorm, lintegral_prod _ hm_comp.ennreal_ofReal.aemeasurable]
  have hinner : ∀ r : ℝ,
      ∫⁻ z : Fin n → ℝ, ENNReal.ofReal ((postMean π f (fun i => r + z i)) ^ 2) ∂(iidMeasure n f) =
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((postMean π f x) ^ 2 * ∏ i : Fin n, f (x i - r)) ∂volume := by
    intro r
    have hm_r : Measurable (fun z : Fin n → ℝ =>
        ENNReal.ofReal ((postMean π f (fun i => r + z i)) ^ 2)) :=
      ((hm_pm.comp (measurable_pi_lambda _ fun i =>
        measurable_const.add (measurable_pi_apply i))).pow_const 2).ennreal_ofReal
    rw [lintegral_iidMeasure hf hm_r]
    have hmul : (fun z : Fin n → ℝ =>
        ENNReal.ofReal (∏ i : Fin n, f (z i)) *
          ENNReal.ofReal ((postMean π f (fun i => r + z i)) ^ 2)) =
        fun z => ENNReal.ofReal ((postMean π f ((fun _ : Fin n => r) + z)) ^ 2 *
          ∏ i : Fin n, f (((fun _ : Fin n => r) + z) i - r)) := by
      ext z
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (hf.pos (z i)).le)]
      congr 1
      have hsub : ∀ i : Fin n, ((fun _ : Fin n => r) + z) i - r = z i := fun i => by simp
      simp_rw [hsub]
      rw [mul_comm]
      rfl
    rw [hmul]
    exact lintegral_add_left_eq_self
      (fun x => ENNReal.ofReal ((postMean π f x) ^ 2 * ∏ i : Fin n, f (x i - r)))
      (fun _ : Fin n => r)
  simp_rw [hinner]
  have hm_w : Measurable (fun p : ℝ × (Fin n → ℝ) => ∏ i : Fin n, f (p.2 i - p.1)) :=
    Finset.measurable_prod _ fun i _ =>
      hf.measurable.comp (((measurable_pi_apply i).comp measurable_snd).sub measurable_fst)
  have hm_integrand : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal ((postMean π f p.2) ^ 2 * ∏ i : Fin n, f (p.2 i - p.1))) :=
    (((hm_pm.comp measurable_snd).pow_const 2).mul hm_w).ennreal_ofReal
  rw [lintegral_lintegral_swap hm_integrand.aemeasurable]
  have hae := ae_integrable_and_pos_margLik (n := n) hπ hf
  have hle : ∫⁻ x : Fin n → ℝ,
      (∫⁻ r : ℝ, ENNReal.ofReal ((postMean π f x) ^ 2 * ∏ i : Fin n, f (x i - r)) ∂π) ∂volume ≤
      ∫⁻ x : Fin n → ℝ,
        (∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * ∏ i : Fin n, f (x i - r)) ∂π) ∂volume := by
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with x ⟨hdom, _, hcs⟩
    have hwx_m : Measurable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) :=
      Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_const.sub measurable_id)
    have hwx_pos : ∀ r : ℝ, 0 < ∏ i : Fin n, f (x i - r) :=
      fun r => Finset.prod_pos fun i _ => hf.pos (x i - r)
    have hint_w : Integrable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) π :=
      hdom.mono' hwx_m.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (hwx_pos r).le]
        nlinarith [sq_nonneg r, hwx_pos r])
    have hint_r2w : Integrable (fun r : ℝ => r ^ 2 * ∏ i : Fin n, f (x i - r)) π :=
      hdom.mono' ((measurable_id.pow_const 2).mul hwx_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg r) (hwx_pos r).le)]
          nlinarith [hwx_pos r])
    have h1 : ∫⁻ r : ℝ, ENNReal.ofReal ((postMean π f x) ^ 2 * ∏ i : Fin n, f (x i - r)) ∂π =
        ENNReal.ofReal ((postMean π f x) ^ 2 * margLik π f x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_w.const_mul _)
        (Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (hwx_pos r).le),
        integral_const_mul]
      rfl
    have h2 : ∫⁻ r : ℝ, ENNReal.ofReal (r ^ 2 * ∏ i : Fin n, f (x i - r)) ∂π =
        ENNReal.ofReal (∫ r : ℝ, r ^ 2 * (∏ i : Fin n, f (x i - r)) ∂π) :=
      (ofReal_integral_eq_lintegral_ofReal hint_r2w
        (Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg _) (hwx_pos r).le)).symm
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hcs
  refine lt_of_le_of_lt hle ?_
  have hm_w2 : Measurable (fun p : (Fin n → ℝ) × ℝ => ∏ i : Fin n, f (p.1 i - p.2)) :=
    Finset.measurable_prod _ fun i _ =>
      hf.measurable.comp (((measurable_pi_apply i).comp measurable_fst).sub measurable_snd)
  have hm_r2w : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      ENNReal.ofReal (p.2 ^ 2 * ∏ i : Fin n, f (p.1 i - p.2))) :=
    ((measurable_snd.pow_const 2).mul hm_w2).ennreal_ofReal
  rw [lintegral_lintegral_swap hm_r2w.aemeasurable]
  have hinner2 : ∀ r : ℝ,
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (r ^ 2 * ∏ i : Fin n, f (x i - r)) ∂volume =
        ENNReal.ofReal (r ^ 2) := by
    intro r
    have hmul : (fun x : Fin n → ℝ => ENNReal.ofReal (r ^ 2 * ∏ i : Fin n, f (x i - r))) =
        fun x => ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (∏ i : Fin n, f (x i - r)) := by
      ext x
      exact ENNReal.ofReal_mul (sq_nonneg r)
    have hm_fx : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (x i - r))) :=
      (Finset.measurable_prod _ fun i _ =>
        hf.measurable.comp ((measurable_pi_apply i).sub measurable_const)).ennreal_ofReal
    rw [hmul, lintegral_const_mul _ hm_fx]
    have htrans : ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f (x i - r)) ∂volume =
        ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (∏ i : Fin n, f (z i)) ∂volume := by
      have : (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (x i - r))) =
          fun x => ENNReal.ofReal (∏ i : Fin n, f ((x + (fun _ : Fin n => -r)) i)) := by
        ext x; simp [sub_eq_add_neg]
      rw [this]
      exact lintegral_add_right_eq_self
        (fun z : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, f (z i))) (fun _ : Fin n => -r)
    rw [htrans]
    have hint_prod : Integrable (fun z : Fin n → ℝ => ∏ i : Fin n, f (z i)) volume :=
      Integrable.fintype_prod fun _ => hf.integrable
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => (hf.pos (z i)).le),
      integral_fintype_prod_volume_eq_pow, hf.integral_eq_one, one_pow, ENNReal.ofReal_one,
      mul_one]
  simp_rw [hinner2]
  rw [← ofReal_integral_eq_lintegral_ofReal hπ.integrable_sq
    (Filter.Eventually.of_forall fun r => sq_nonneg r)]
  exact ENNReal.ofReal_lt_top

private lemma integrable_postMean_sub_r_sq_prod {n : ℕ} {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => (postMean π f (fun i => p.1 + p.2 i) - p.1) ^ 2)
      (π.prod (iidMeasure n f)) := by
  have := hπ.isProb
  have := iidMeasure_isProb n hf
  have hm_pm : Measurable (fun p : ℝ × (Fin n → ℝ) => postMean π f (fun i => p.1 + p.2 i)) :=
    (measurable_postMean n π hf).comp (measurable_pi_lambda _ fun i =>
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))
  have hr2 : Integrable (fun p : ℝ × (Fin n → ℝ) => p.1 ^ 2) (π.prod (iidMeasure n f)) :=
    hπ.integrable_sq.comp_fst (iidMeasure n f)
  exact integrable_sub_sq hm_pm.aestronglyMeasurable measurable_fst.aestronglyMeasurable
    (integrable_postMean_sq_prod hπ hf) hr2

private lemma bayes_orthogonality {n : ℕ} {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq)
    {g : (Fin n → ℝ) → ℝ} (hg_m : Measurable g)
    (hg2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
      (π.prod (iidMeasure n f))) :
    ∫ r : ℝ, (∫ z : Fin n → ℝ,
      (postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)
      ∂(iidMeasure n f)) ∂π = 0 := by
  have := hπ.isProb
  have := iidMeasure_isProb n hf
  have hm_pm : Measurable (postMean (n := n) π f) := measurable_postMean n π hf
  have hm_A : Measurable (fun p : ℝ × (Fin n → ℝ) => postMean π f (fun i => p.1 + p.2 i) - p.1) :=
    (hm_pm.comp (measurable_pi_lambda _ fun i =>
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).sub measurable_fst
  have hm_G : Measurable (fun p : ℝ × (Fin n → ℝ) => g (fun i => p.1 + p.2 i)) :=
    hg_m.comp (measurable_pi_lambda _ fun i =>
      measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))
  have hAG_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (postMean π f (fun i => p.1 + p.2 i) - p.1) * g (fun i => p.1 + p.2 i))
      (π.prod (iidMeasure n f)) :=
    integrable_mul_of_sq hm_A.aestronglyMeasurable hm_G.aestronglyMeasurable
      (integrable_postMean_sub_r_sq_prod hπ hf) hg2
  -- Rewrite the product integrand in (r, x) coordinates with respect to π.prod volume
  let F : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    (postMean π f p.2 - p.1) * g p.2 * (∏ i : Fin n, f (p.2 i - p.1))
  have hF_m : Measurable F :=
    (((hm_pm.comp measurable_snd).sub measurable_fst).mul (hg_m.comp measurable_snd)).mul
      (Finset.measurable_prod _ fun i _ =>
        hf.measurable.comp (((measurable_pi_apply i).comp measurable_snd).sub measurable_fst))
  have hF_int : Integrable F (π.prod volume) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hshift : ∫⁻ p : ℝ × (Fin n → ℝ), ‖F p‖ₑ ∂(π.prod volume) =
        ∫⁻ p : ℝ × (Fin n → ℝ), ‖F (p.1, fun i => p.1 + p.2 i)‖ₑ ∂(π.prod volume) :=
      (lintegral_prod_shift_eq π hF_m.enorm).symm
    have hm_Fshift : Measurable (fun p : ℝ × (Fin n → ℝ) => ‖F (p.1, fun i => p.1 + p.2 i)‖ₑ) :=
      hF_m.enorm.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)))
    rw [hshift, lintegral_prod _ hm_Fshift.aemeasurable]
    have hinner : ∀ r : ℝ,
        ∫⁻ z : Fin n → ℝ, ‖F (r, fun i => r + z i)‖ₑ ∂volume =
          ∫⁻ z : Fin n → ℝ,
            ‖(postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)‖ₑ
            ∂(iidMeasure n f) := by
      intro r
      have hm_rz : Measurable (fun z : Fin n → ℝ =>
          ‖(postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)‖ₑ) :=
        (((hm_pm.comp (measurable_pi_lambda _ fun i =>
          measurable_const.add (measurable_pi_apply i))).sub measurable_const).mul
          (hg_m.comp (measurable_pi_lambda _ fun i =>
            measurable_const.add (measurable_pi_apply i)))).enorm
      rw [lintegral_iidMeasure hf hm_rz]
      refine lintegral_congr fun z => ?_
      have hsub : ∀ i : Fin n, r + z i - r = z i := fun i => by ring
      have hnn : 0 ≤ ∏ i : Fin n, f (z i) := Finset.prod_nonneg fun i _ => (hf.pos (z i)).le
      simp only [F, hsub]
      rw [enorm_mul, Real.enorm_eq_ofReal hnn, mul_comm]
    simp_rw [hinner]
    have hm_AG : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        ‖(postMean π f (fun i => p.1 + p.2 i) - p.1) * g (fun i => p.1 + p.2 i)‖ₑ) :=
      (hm_A.mul hm_G).enorm
    rw [← lintegral_prod _ hm_AG.aemeasurable]
    exact hAG_int.2
  have htrans : ∀ r : ℝ,
      ∫ z : Fin n → ℝ,
        (postMean π f (fun i => r + z i) - r) * g (fun i => r + z i) ∂(iidMeasure n f) =
      ∫ x : Fin n → ℝ, F (r, x) ∂volume := by
    intro r
    rw [integral_iidMeasure hf]
    have heq : (fun z : Fin n → ℝ =>
        (∏ i : Fin n, f (z i)) *
          ((postMean π f (fun i => r + z i) - r) * g (fun i => r + z i))) =
        fun z => F (r, (fun _ : Fin n => r) + z) := by
      ext z
      have hsub : ∀ i : Fin n, ((fun _ : Fin n => r) + z) i - r = z i := fun i => by simp
      have hadd : (fun i : Fin n => r + z i) = (fun _ : Fin n => r) + z := rfl
      simp only [F, hsub, hadd]
      rw [mul_comm]
    rw [heq]
    exact integral_add_left_eq_self (fun x => F (r, x)) (fun _ : Fin n => r)
  simp_rw [htrans]
  rw [integral_integral_swap hF_int]
  have hae := ae_integrable_and_pos_margLik (n := n) hπ hf
  have hzero_ae : ∀ᵐ x : Fin n → ℝ ∂volume, ∫ r : ℝ, F (r, x) ∂π = 0 := by
    filter_upwards [hae] with x ⟨hdom, hZpos, _⟩
    have hwx_m : Measurable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) :=
      Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_const.sub measurable_id)
    have hwx_pos : ∀ r : ℝ, 0 < ∏ i : Fin n, f (x i - r) :=
      fun r => Finset.prod_pos fun i _ => hf.pos (x i - r)
    have hint_w : Integrable (fun r : ℝ => ∏ i : Fin n, f (x i - r)) π :=
      hdom.mono' hwx_m.aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (hwx_pos r).le]
        nlinarith [sq_nonneg r, hwx_pos r])
    have hint_rw : Integrable (fun r : ℝ => r * ∏ i : Fin n, f (x i - r)) π :=
      hdom.mono' (measurable_id.mul hwx_m).aestronglyMeasurable (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hwx_pos r)]
        have : 0 ≤ (|r| - 1) ^ 2 := sq_nonneg _
        have : |r| ^ 2 = r ^ 2 := sq_abs r
        nlinarith [hwx_pos r])
    have hexp : (fun r : ℝ => F (r, x)) =
        fun r => g x * ((postMean π f x) * (∏ i : Fin n, f (x i - r)) -
          r * (∏ i : Fin n, f (x i - r))) := by
      ext r; simp only [F]; ring
    rw [hexp, integral_const_mul, integral_sub (hint_w.const_mul _) hint_rw,
        integral_const_mul]
    have hcancel : postMean π f x * ∫ r : ℝ, (∏ i : Fin n, f (x i - r)) ∂π =
        ∫ r : ℝ, r * (∏ i : Fin n, f (x i - r)) ∂π :=
      div_mul_cancel₀ _ hZpos.ne'
    rw [hcancel, sub_self, mul_zero]
  rw [integral_congr_ae hzero_ae, integral_zero]

private lemma bayesMSE_le_of_estimator {n : ℕ} {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq)
    {g : (Fin n → ℝ) → ℝ} (hg_m : Measurable g)
    (hg2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
      (π.prod (iidMeasure n f))) :
    bayesMSE n π f ≤
      ∫ r : ℝ, (∫ z : Fin n → ℝ,
        (g (fun i => r + z i) - r) ^ 2 ∂(iidMeasure n f)) ∂π := by
  have := hπ.isProb
  have := iidMeasure_isProb n hf
  have hm_pm : Measurable (postMean (n := n) π f) := measurable_postMean n π hf
  have hm_diff : Measurable (fun x : Fin n → ℝ => g x - postMean π f x) := hg_m.sub hm_pm
  have hdiff2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)) ^ 2)
      (π.prod (iidMeasure n f)) :=
    integrable_sub_sq
      (hg_m.comp (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      (hm_pm.comp (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      hg2 (integrable_postMean_sq_prod hπ hf)
  have hpm_r2 := integrable_postMean_sub_r_sq_prod (n := n) hπ hf
  have hcross : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (postMean π f (fun i => p.1 + p.2 i) - p.1) *
        (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)))
      (π.prod (iidMeasure n f)) :=
    integrable_mul_of_sq
      ((hm_pm.comp (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).sub
        measurable_fst).aestronglyMeasurable
      (hm_diff.comp (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      hpm_r2 hdiff2
  have hg_r2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i) - p.1) ^ 2)
      (π.prod (iidMeasure n f)) :=
    integrable_sub_sq
      (hg_m.comp (measurable_pi_lambda _ fun i =>
        measurable_fst.add ((measurable_pi_apply i).comp measurable_snd))).aestronglyMeasurable
      measurable_fst.aestronglyMeasurable
      hg2 (hπ.integrable_sq.comp_fst (iidMeasure n f))
  have horth : ∫ p : ℝ × (Fin n → ℝ),
      (postMean π f (fun i => p.1 + p.2 i) - p.1) *
        (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i))
      ∂(π.prod (iidMeasure n f)) = 0 := by
    rw [integral_prod _ hcross]
    exact bayes_orthogonality hπ hf hm_diff hdiff2
  have hdecomp : ∫ p : ℝ × (Fin n → ℝ), (g (fun i => p.1 + p.2 i) - p.1) ^ 2
      ∂(π.prod (iidMeasure n f)) =
      (∫ p : ℝ × (Fin n → ℝ), (postMean π f (fun i => p.1 + p.2 i) - p.1) ^ 2
        ∂(π.prod (iidMeasure n f))) +
      2 * (∫ p : ℝ × (Fin n → ℝ),
        (postMean π f (fun i => p.1 + p.2 i) - p.1) *
          (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i))
        ∂(π.prod (iidMeasure n f))) +
      (∫ p : ℝ × (Fin n → ℝ),
        (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)) ^ 2
        ∂(π.prod (iidMeasure n f))) := by
    have hsum12 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (postMean π f (fun i => p.1 + p.2 i) - p.1) ^ 2 +
          2 * ((postMean π f (fun i => p.1 + p.2 i) - p.1) *
            (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i))))
        (π.prod (iidMeasure n f)) := hpm_r2.add (hcross.const_mul 2)
    have hexp : (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i) - p.1) ^ 2) =
        fun p => ((postMean π f (fun i => p.1 + p.2 i) - p.1) ^ 2 +
          2 * ((postMean π f (fun i => p.1 + p.2 i) - p.1) *
            (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)))) +
          (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)) ^ 2 := by
      ext p; ring
    rw [hexp, integral_add hsum12 hdiff2, integral_add hpm_r2 (hcross.const_mul 2),
        integral_const_mul]
  have hnonneg : 0 ≤ ∫ p : ℝ × (Fin n → ℝ),
      (g (fun i => p.1 + p.2 i) - postMean π f (fun i => p.1 + p.2 i)) ^ 2
      ∂(π.prod (iidMeasure n f)) := integral_nonneg fun _ => sq_nonneg _
  rw [← integral_prod _ hg_r2, hdecomp, horth, mul_zero, add_zero]
  unfold bayesMSE
  rw [← integral_prod _ hpm_r2]
  linarith

private lemma noiseModel_id_props {f : ℝ → ℝ} {σsq : ℝ} (hf : NoiseModel f σsq) :
    Integrable (fun z : ℝ => z ^ 2) (noiseMeasure f) ∧
    ∫ z : ℝ, z ∂(noiseMeasure f) = 0 ∧
    ∫ z : ℝ, z ^ 2 ∂(noiseMeasure f) = σsq := by
  have hsq : Integrable (fun z : ℝ => z ^ 2) (noiseMeasure f) := by
    rw [integrable_noiseMeasure_iff hf]
    have heq : (fun z : ℝ => f z * z ^ 2) = fun z => z ^ 2 * f z := by ext z; ring
    rw [heq]
    exact hf.integrable_sq_mul
  have hmean : ∫ z : ℝ, z ∂(noiseMeasure f) = 0 := by
    rw [integral_noiseMeasure hf]
    have heq : (fun z : ℝ => f z * z) = fun z => z * f z := by ext z; ring
    rw [heq]
    exact hf.mean_zero
  have hvar : ∫ z : ℝ, z ^ 2 ∂(noiseMeasure f) = σsq := by
    rw [integral_noiseMeasure hf]
    have heq : (fun z : ℝ => f z * z ^ 2) = fun z => z ^ 2 * f z := by ext z; ring
    rw [heq]
    exact hf.var_eq
  exact ⟨hsq, hmean, hvar⟩

private lemma bayesMSE_le_linear_bounds {n : ℕ} (hn : 0 < n) {π : Measure ℝ} {μR τsq : ℝ}
    {f : ℝ → ℝ} {σsq : ℝ} (hπ : PriorModel π μR τsq) (hf : NoiseModel f σsq) :
    bayesMSE n π f ≤ σsq / (n : ℝ) ∧
    bayesMSE n π f ≤ (σsq * τsq) / ((n : ℝ) * τsq + σsq) := by
  have := hπ.isProb
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  obtain ⟨hz2, hz0, hzvar⟩ := noiseModel_id_props hf
  obtain ⟨hzbar2, hzbar_int⟩ :=
    integral_iid_avg_sq hn hf (h := fun z : ℝ => z) measurable_id hz2 hz0
  rw [hzvar] at hzbar_int
  have hzbar_m : Measurable (fun z : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, z i) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
  have hzbar1 : Integrable (fun z : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, z i) (iidMeasure n f) :=
    integrable_of_sq_prob hzbar_m.aestronglyMeasurable hzbar2
  have hzbar_mean : ∫ z : Fin n → ℝ, ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) ∂(iidMeasure n f) = 0 := by
    have hint_i : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ => z i) (iidMeasure n f) := fun i =>
      (measurePreserving_eval (fun _ : Fin n => noiseMeasure f) i).integrable_comp_of_integrable
        (integrable_of_sq_prob (A := fun t : ℝ => t) measurable_id.aestronglyMeasurable hz2)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hint_i i]
    have hterm : ∀ i : Fin n, ∫ z : Fin n → ℝ, z i ∂(iidMeasure n f) = 0 := fun i => by
      rw [integral_eval_iidMeasure hf i (g := fun t => t) measurable_id, hz0]
    simp [hterm]
  have hlin_bound : ∀ a b : ℝ,
      bayesMSE n π f ≤ a ^ 2 * (σsq / (n : ℝ)) +
        ∫ r : ℝ, ((a - 1) * r + b) ^ 2 ∂π := by
    intro a b
    let g : (Fin n → ℝ) → ℝ := fun x => a * ((n : ℝ)⁻¹ * ∑ i : Fin n, x i) + b
    have hg_m : Measurable g := (measurable_const.mul hzbar_m).add measurable_const
    have hg_shift : ∀ (r : ℝ) (z : Fin n → ℝ),
        g (fun i => r + z i) = a * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) + (a * r + b) := by
      intro r z
      have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (r + z i) = r + (n : ℝ)⁻¹ * ∑ i : Fin n, z i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        field_simp [hn0]
      simp only [g, hsum]
      ring
    have hg2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
        (π.prod (iidMeasure n f)) := by
      have heq : (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2) =
          fun p => (a * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i) - (-(a * p.1 + b))) ^ 2 := by
        ext p; rw [hg_shift]; ring
      rw [heq]
      have hA_m : Measurable (fun p : ℝ × (Fin n → ℝ) =>
          a * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i)) :=
        measurable_const.mul (hzbar_m.comp measurable_snd)
      have hB_m : Measurable (fun p : ℝ × (Fin n → ℝ) => -(a * p.1 + b)) :=
        ((measurable_const.mul measurable_fst).add measurable_const).neg
      have hA2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          (a * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i)) ^ 2) (π.prod (iidMeasure n f)) := by
        have : (fun p : ℝ × (Fin n → ℝ) => (a * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i)) ^ 2) =
            fun p => a ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, p.2 i) ^ 2 := by ext p; ring
        rw [this]
        exact (hzbar2.comp_snd π).const_mul (a ^ 2)
      have hB2 : Integrable (fun p : ℝ × (Fin n → ℝ) => (-(a * p.1 + b)) ^ 2)
          (π.prod (iidMeasure n f)) := by
        have : (fun r : ℝ => (-(a * r + b)) ^ 2) = fun r => a ^ 2 * r ^ 2 + (2 * a * b) * r + b ^ 2 := by
          ext r; ring
        have h1 : Integrable (fun r : ℝ => (-(a * r + b)) ^ 2) π := by
          rw [this]
          exact ((hπ.integrable_sq.const_mul (a ^ 2)).add
            (hπ.integrable_id.const_mul (2 * a * b))).add (integrable_const _)
        exact h1.comp_fst (iidMeasure n f)
      exact integrable_sub_sq hA_m.aestronglyMeasurable hB_m.aestronglyMeasurable hA2 hB2
    have hle := bayesMSE_le_of_estimator hπ hf hg_m hg2
    have hinner : ∀ r : ℝ,
        ∫ z : Fin n → ℝ, (g (fun i => r + z i) - r) ^ 2 ∂(iidMeasure n f) =
          a ^ 2 * (σsq / (n : ℝ)) + ((a - 1) * r + b) ^ 2 := by
      intro r
      have hi1 : Integrable (fun z : Fin n → ℝ =>
          a ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) ^ 2) (iidMeasure n f) :=
        hzbar2.const_mul (a ^ 2)
      have hi2 : Integrable (fun z : Fin n → ℝ =>
          (2 * a * ((a - 1) * r + b)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i)) (iidMeasure n f) :=
        hzbar1.const_mul _
      have hi12 : Integrable (fun z : Fin n → ℝ =>
          a ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) ^ 2 +
            (2 * a * ((a - 1) * r + b)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i)) (iidMeasure n f) :=
        hi1.add hi2
      have hexp : (fun z : Fin n → ℝ => (g (fun i => r + z i) - r) ^ 2) =
          fun z => (a ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i) ^ 2 +
            (2 * a * ((a - 1) * r + b)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, z i)) +
            ((a - 1) * r + b) ^ 2 := by
        ext z; rw [hg_shift]; ring
      rw [hexp, integral_add hi12 (integrable_const _), integral_add hi1 hi2,
          integral_const_mul, integral_const_mul, hzbar_int, hzbar_mean, mul_zero, add_zero,
          integral_const, probReal_univ, one_smul]
    simp_rw [hinner] at hle
    have hquad_int : Integrable (fun r : ℝ => ((a - 1) * r + b) ^ 2) π := by
      have : (fun r : ℝ => ((a - 1) * r + b) ^ 2) =
          fun r => (a - 1) ^ 2 * r ^ 2 + (2 * (a - 1) * b) * r + b ^ 2 := by ext r; ring
      rw [this]
      exact ((hπ.integrable_sq.const_mul _).add (hπ.integrable_id.const_mul _)).add
        (integrable_const _)
    rw [integral_add (integrable_const _) hquad_int, integral_const, probReal_univ, one_smul] at hle
    exact hle
  constructor
  · have h1 := hlin_bound 1 0
    simpa using h1
  · have hσpos : 0 < σsq := noiseModel_sigma_pos hf
    have hτnn : 0 ≤ τsq := priorModel_tau_nonneg hπ
    have hden_pos : 0 < (n : ℝ) * τsq + σsq := by positivity
    set w := ((n : ℝ) * τsq) / ((n : ℝ) * τsq + σsq)
    have h2 := hlin_bound w ((1 - w) * μR)
    have hrew : (fun r : ℝ => ((w - 1) * r + (1 - w) * μR) ^ 2) =
        fun r => (1 - w) ^ 2 * (r - μR) ^ 2 := by
      ext r; ring
    rw [hrew, integral_const_mul, hπ.var_eq] at h2
    have halg : w ^ 2 * (σsq / (n : ℝ)) + (1 - w) ^ 2 * τsq =
        (σsq * τsq) / ((n : ℝ) * τsq + σsq) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp only [w]
      field_simp [hn0, hden_pos.ne']
      ring
    linarith

private lemma part1 :
    ∀ (n : ℕ), 0 < n →
      ∀ (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq →
        (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
          postMean π f (x ∘ σ) = postMean π f x) ∧
        (∀ g : (Fin n → ℝ) → ℝ, Measurable g →
          Integrable (fun p : ℝ × (Fin n → ℝ) => (g (fun i => p.1 + p.2 i)) ^ 2)
            (π.prod (iidMeasure n f)) →
          ∫ r : ℝ, (∫ z : Fin n → ℝ,
            (postMean π f (fun i => r + z i) - r) * g (fun i => r + z i)
            ∂(iidMeasure n f)) ∂π = 0) ∧
        (bayesMSE n π f ≤ σsq / (n : ℝ)) ∧
        (bayesMSE n π f ≤ (σsq * τsq) / ((n : ℝ) * τsq + σsq)) := by
  intro n hn π μR τsq f σsq hπ hf
  obtain ⟨hb1, hb2⟩ := bayesMSE_le_linear_bounds hn hπ hf
  exact ⟨postMean_symm π f, fun g hgm hg2 => bayes_orthogonality hπ hf hgm hg2, hb1, hb2⟩

/-! ### Section 2: Exact Change-of-Measure + Exchangeability Representation -/

private lemma likRatio_props {f : ℝ → ℝ} {σsq Δ : ℝ} (hf : NoiseModel f σsq)
    (hχ : ShiftChiSq f Δ) :
    Measurable (likRatio f Δ) ∧
    Integrable (fun z : ℝ => (likRatio f Δ z) ^ 2) (noiseMeasure f) ∧
    ∫ z : ℝ, likRatio f Δ z ∂(noiseMeasure f) = 0 ∧
    ∫ z : ℝ, (likRatio f Δ z) ^ 2 ∂(noiseMeasure f) = chiSqShift f Δ := by
  have hm : Measurable (likRatio f Δ) :=
    ((hf.measurable.comp (measurable_id.sub measurable_const)).div hf.measurable).sub
      measurable_const
  have hsq : Integrable (fun z : ℝ => (likRatio f Δ z) ^ 2) (noiseMeasure f) := by
    rw [integrable_noiseMeasure_iff hf]
    have heq : (fun z : ℝ => f z * (likRatio f Δ z) ^ 2) =
        fun z => (likRatio f Δ z) ^ 2 * f z := by ext z; ring
    rw [heq]
    exact hχ.integrable_sq
  have hmean : ∫ z : ℝ, likRatio f Δ z ∂(noiseMeasure f) = 0 := by
    rw [integral_noiseMeasure hf]
    have heq : (fun z : ℝ => f z * likRatio f Δ z) = fun z => f (z - Δ) - f z := by
      ext z
      unfold likRatio
      have hf0 : f z ≠ 0 := (hf.pos z).ne'
      field_simp [hf0]
    rw [heq, integral_sub (hf.integrable.comp_sub_right Δ) hf.integrable,
        integral_sub_right_eq_self f Δ, sub_self]
  have hvar : ∫ z : ℝ, (likRatio f Δ z) ^ 2 ∂(noiseMeasure f) = chiSqShift f Δ := by
    rw [integral_noiseMeasure hf]
    have heq : (fun z : ℝ => f z * (likRatio f Δ z) ^ 2) =
        fun z => (likRatio f Δ z) ^ 2 * f z := by ext z; ring
    rw [heq]
    rfl
  exact ⟨hm, hsq, hmean, hvar⟩

private lemma shiftAt_add_const {n : ℕ} (i : Fin n) (Δ r : ℝ) (z : Fin n → ℝ) :
    shiftAt i Δ (fun j => r + z j) = fun j => r + (z + (Pi.single i Δ : Fin n → ℝ)) j := by
  ext j
  unfold shiftAt
  by_cases hji : j = i
  · subst hji
    simp [add_assoc]
  · simp [hji]

private lemma change_of_measure_coord {n : ℕ} {f : ℝ → ℝ} {σsq Δ : ℝ}
    (hf : NoiseModel f σsq) (hχ : ShiftChiSq f Δ)
    {G : (Fin n → ℝ) → ℝ} (hGm : Measurable G)
    (hG2 : Integrable (fun z : Fin n → ℝ => (G z) ^ 2) (iidMeasure n f))
    (i : Fin n) (c : ℝ) :
    ∫ z : Fin n → ℝ, (G (z + (Pi.single i Δ : Fin n → ℝ)) - G z) ∂(iidMeasure n f) =
      ∫ z : Fin n → ℝ, (G z - c) * likRatio f Δ (z i) ∂(iidMeasure n f) := by
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  let δ : Fin n → ℝ := Pi.single i Δ
  have hδ_i : δ i = Δ := by simp [δ]
  have hδ_ne : ∀ j : Fin n, j ≠ i → δ j = 0 := fun j hji => by simp [δ, hji]
  obtain ⟨hLm, hL2, hL0, _⟩ := likRatio_props hf hχ
  have hG1 : Integrable G (iidMeasure n f) :=
    integrable_of_sq_prob hGm.aestronglyMeasurable hG2
  have hLi_m : Measurable (fun z : Fin n → ℝ => likRatio f Δ (z i)) :=
    hLm.comp (measurable_pi_apply i)
  have hLi2 : Integrable (fun z : Fin n → ℝ => (likRatio f Δ (z i)) ^ 2) (iidMeasure n f) :=
    (measurePreserving_eval (fun _ : Fin n => noiseMeasure f) i).integrable_comp_of_integrable hL2
  have hLi1 : Integrable (fun z : Fin n → ℝ => likRatio f Δ (z i)) (iidMeasure n f) :=
    integrable_of_sq_prob hLi_m.aestronglyMeasurable hLi2
  have hGL_int : Integrable (fun z : Fin n → ℝ => G z * likRatio f Δ (z i)) (iidMeasure n f) :=
    integrable_mul_of_sq hGm.aestronglyMeasurable hLi_m.aestronglyMeasurable hG2 hLi2
  have hprod_id : ∀ z : Fin n → ℝ,
      (∏ j : Fin n, f ((z + δ) j)) * (likRatio f Δ ((z + δ) i) + 1) = ∏ j : Fin n, f (z j) := by
    intro z
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, f ((z + δ) j) =
        ∏ j ∈ Finset.univ.erase i, f (z j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hδ_ne j hji]
    rw [hrest]
    have hfi : f ((z + δ) i) * (likRatio f Δ ((z + δ) i) + 1) = f (z i) := by
      have hzi : (z + δ) i = z i + Δ := by simp [hδ_i]
      rw [hzi]
      unfold likRatio
      have hpos : f (z i + Δ) ≠ 0 := (hf.pos _).ne'
      rw [add_sub_cancel_right, sub_add_cancel, mul_div_cancel₀ _ hpos]
    calc (f ((z + δ) i) * ∏ j ∈ Finset.univ.erase i, f (z j)) *
            (likRatio f Δ ((z + δ) i) + 1)
        = (f ((z + δ) i) * (likRatio f Δ ((z + δ) i) + 1)) *
            ∏ j ∈ Finset.univ.erase i, f (z j) := by ring
      _ = f (z i) * ∏ j ∈ Finset.univ.erase i, f (z j) := by rw [hfi]
  have hG_shift_int : Integrable (fun z : Fin n → ℝ => G (z + δ)) (iidMeasure n f) := by
    rw [integrable_iidMeasure_iff hf]
    have htrans_int : Integrable
        (fun u : Fin n → ℝ => (∏ j : Fin n, f (u j)) * (G u * (likRatio f Δ (u i) + 1))) volume := by
      have : (fun u : Fin n → ℝ => G u * (likRatio f Δ (u i) + 1)) =
          fun u => G u * likRatio f Δ (u i) + G u := by ext u; ring
      rw [← integrable_iidMeasure_iff hf, this]
      exact hGL_int.add hG1
    have hcomp := htrans_int.comp_add_right δ
    refine hcomp.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [Function.comp_apply]
    calc (∏ j : Fin n, f ((z + δ) j)) * (G (z + δ) * (likRatio f Δ ((z + δ) i) + 1))
        = ((∏ j : Fin n, f ((z + δ) j)) * (likRatio f Δ ((z + δ) i) + 1)) * G (z + δ) := by ring
      _ = (∏ j : Fin n, f (z j)) * G (z + δ) := by rw [hprod_id z]
  have hshift_eq : ∫ z : Fin n → ℝ, G (z + δ) ∂(iidMeasure n f) =
      ∫ u : Fin n → ℝ, (G u * likRatio f Δ (u i) + G u) ∂(iidMeasure n f) := by
    rw [integral_iidMeasure hf, integral_iidMeasure hf]
    have hrew : (fun z : Fin n → ℝ => (∏ j : Fin n, f (z j)) * G (z + δ)) =
        fun z => (∏ j : Fin n, f ((z + δ) j)) *
          (G (z + δ) * likRatio f Δ ((z + δ) i) + G (z + δ)) := by
      ext z
      calc (∏ j : Fin n, f (z j)) * G (z + δ)
          = ((∏ j : Fin n, f ((z + δ) j)) * (likRatio f Δ ((z + δ) i) + 1)) * G (z + δ) := by
              rw [hprod_id z]
        _ = (∏ j : Fin n, f ((z + δ) j)) *
              (G (z + δ) * likRatio f Δ ((z + δ) i) + G (z + δ)) := by ring
    rw [hrew]
    exact integral_add_right_eq_self
      (fun u => (∏ j : Fin n, f (u j)) * (G u * likRatio f Δ (u i) + G u)) δ
  have hLi_zero : ∫ z : Fin n → ℝ, likRatio f Δ (z i) ∂(iidMeasure n f) = 0 := by
    rw [integral_eval_iidMeasure hf i hLm, hL0]
  change ∫ z : Fin n → ℝ, (G (z + δ) - G z) ∂(iidMeasure n f) =
    ∫ z : Fin n → ℝ, (G z - c) * likRatio f Δ (z i) ∂(iidMeasure n f)
  rw [integral_sub hG_shift_int hG1, hshift_eq, integral_add hGL_int hG1, add_sub_cancel_right]
  have hsub_eq : (fun z : Fin n → ℝ => (G z - c) * likRatio f Δ (z i)) =
      fun z => G z * likRatio f Δ (z i) - c * likRatio f Δ (z i) := by ext z; ring
  rw [hsub_eq, integral_sub hGL_int (hLi1.const_mul c), integral_const_mul, hLi_zero,
      mul_zero, sub_zero]

private lemma condSensitivity_coord_indep {n : ℕ} (π : Measure ℝ)
    {f : ℝ → ℝ} {σsq Δ r : ℝ} (hf : NoiseModel f σsq) (i j : Fin n) :
    ∫ z : Fin n → ℝ,
      (postMean π f (shiftAt i Δ (fun k => r + z k)) - postMean π f (fun k => r + z k))
      ∂(iidMeasure n f) =
    ∫ z : Fin n → ℝ,
      (postMean π f (shiftAt j Δ (fun k => r + z k)) - postMean π f (fun k => r + z k))
      ∂(iidMeasure n f) := by
  have := noiseMeasure_isProb hf
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ)
      (iidMeasure n f) (iidMeasure n f) :=
    measurePreserving_piCongrLeft (fun _ : Fin n => noiseMeasure f) σ
  rw [← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hpi : ∀ k : Fin n, (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ z) k = z (σ.symm k) := by
    intro k
    simpa [MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) σ z (σ.symm k)
  have h1 : postMean π f (fun k => r + (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) k) =
      postMean π f (fun k => r + z k) := by
    have heq : (fun k => r + (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) k) =
        (fun k => r + z k) ∘ σ.symm := by
      ext k; exact congrArg (r + ·) (hpi k)
    rw [heq, postMean_symm]
  have h2 : postMean π f (shiftAt i Δ
      (fun k => r + (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) k)) =
      postMean π f (shiftAt j Δ (fun k => r + z k)) := by
    have heq : shiftAt i Δ (fun k => r + (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z) k) =
        (shiftAt j Δ (fun k => r + z k)) ∘ σ.symm := by
      ext k
      simp only [Function.comp_apply, shiftAt, hpi]
      by_cases hki : k = i
      · subst hki
        have hsymm : σ.symm k = j := by simp [σ]
        rw [Function.update_self, hsymm, Function.update_self]
      · have hne : σ.symm k ≠ j := by
          intro h
          apply hki
          have h1 := congrArg σ h
          simp [σ] at h1
          exact h1
        rw [Function.update_of_ne hki, Function.update_of_ne hne]
    rw [heq, postMean_symm]
  rw [h1, h2]

private lemma part2 :
    ∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r c : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (∀ i : Fin n,
          ∫ z : Fin n → ℝ,
            (postMean π f (shiftAt i Δ (fun j => r + z j)) -
              postMean π f (fun j => r + z j)) ∂(iidMeasure n f) =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f)) ∧
        (condSensitivity hn π f Δ r =
          ∫ z : Fin n → ℝ,
            (postMean π f (fun j => r + z j) - c) *
              ((n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i)) ∂(iidMeasure n f)) := by
  intro n hn π _ f σsq Δ r c hf hχ hpm2
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  have hGm : Measurable (fun z : Fin n → ℝ => postMean π f (fun j => r + z j)) :=
    (measurable_postMean n π hf).comp
      (measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j))
  have hcoord : ∀ i : Fin n,
      ∫ z : Fin n → ℝ,
        (postMean π f (shiftAt i Δ (fun j => r + z j)) -
          postMean π f (fun j => r + z j)) ∂(iidMeasure n f) =
      ∫ z : Fin n → ℝ,
        (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f) := by
    intro i
    simp_rw [shiftAt_add_const i Δ r]
    exact change_of_measure_coord hf hχ hGm hpm2 i c
  refine ⟨hcoord, ?_⟩
  obtain ⟨hLm, hL2, _, _⟩ := likRatio_props hf hχ
  have hGsub_sq : Integrable (fun z : Fin n → ℝ => (postMean π f (fun j => r + z j) - c) ^ 2)
      (iidMeasure n f) :=
    integrable_sub_sq hGm.aestronglyMeasurable aestronglyMeasurable_const hpm2 (integrable_const _)
  have hterm_int : ∀ i : Fin n,
      Integrable (fun z : Fin n → ℝ =>
        (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i)) (iidMeasure n f) := fun i =>
    integrable_mul_of_sq (hGm.sub measurable_const).aestronglyMeasurable
      (hLm.comp (measurable_pi_apply i)).aestronglyMeasurable hGsub_sq
      ((measurePreserving_eval (fun _ : Fin n => noiseMeasure f) i).integrable_comp_of_integrable hL2)
  have hsum_eq : ∑ i : Fin n,
      ∫ z : Fin n → ℝ,
        (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f) =
      (n : ℝ) * condSensitivity hn π f Δ r := by
    have hconst : ∀ i : Fin n,
        ∫ z : Fin n → ℝ,
          (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) ∂(iidMeasure n f) =
        condSensitivity hn π f Δ r := by
      intro i
      rw [← hcoord i]
      exact condSensitivity_coord_indep π hf i ⟨0, hn⟩
    rw [Finset.sum_congr rfl fun i _ => hconst i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
  have hrew : (fun z : Fin n → ℝ =>
      (postMean π f (fun j => r + z j) - c) * ((n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i))) =
      fun z => (n : ℝ)⁻¹ * ∑ i : Fin n,
        (postMean π f (fun j => r + z j) - c) * likRatio f Δ (z i) := by
    ext z
    rw [mul_left_comm, Finset.mul_sum]
  rw [hrew, integral_const_mul, integral_finsetSum _ fun i _ => hterm_int i, hsum_eq]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

/-! ### Section 3 & Section 4: Sharp Universal Unconditional & Conditional Bounds -/

private lemma part3 :
    ∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) (μR τsq : ℝ) (f : ℝ → ℝ) (σsq Δ : ℝ),
        PriorModel π μR τsq → NoiseModel f σsq → ShiftChiSq f Δ →
        (|sensitivity hn π f Δ| ≤ Real.sqrt (σsq * chiSqShift f Δ) / (n : ℝ)) ∧
        (|sensitivity hn π f Δ| ≤
          Real.sqrt ((σsq * τsq) / ((n : ℝ) * τsq + σsq)) *
            Real.sqrt (chiSqShift f Δ / (n : ℝ))) := by
  intro n hn π μR τsq f σsq Δ hπ hf hχ
  have := hπ.isProb
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  obtain ⟨hLm, hL2, hL0, hLvar⟩ := likRatio_props hf hχ
  obtain ⟨hLavg2, hLavg_int⟩ := integral_iid_avg_sq hn hf hLm hL2 hL0
  rw [hLvar] at hLavg_int
  let A : ℝ × (Fin n → ℝ) → ℝ := fun p => postMean π f (fun j => p.1 + p.2 j) - p.1
  let B : ℝ × (Fin n → ℝ) → ℝ := fun p => (n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (p.2 i)
  have hAm : Measurable A :=
    ((measurable_postMean n π hf).comp (measurable_pi_lambda _ fun j =>
      measurable_fst.add ((measurable_pi_apply j).comp measurable_snd))).sub measurable_fst
  have hBm : Measurable B :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      hLm.comp ((measurable_pi_apply i).comp measurable_snd))
  have hA2 : Integrable (fun p => (A p) ^ 2) (π.prod (iidMeasure n f)) :=
    integrable_postMean_sub_r_sq_prod hπ hf
  have hB2 : Integrable (fun p => (B p) ^ 2) (π.prod (iidMeasure n f)) :=
    hLavg2.comp_snd π
  have hAB : Integrable (fun p => A p * B p) (π.prod (iidMeasure n f)) :=
    integrable_mul_of_sq hAm.aestronglyMeasurable hBm.aestronglyMeasurable hA2 hB2
  have hae_pm2 : ∀ᵐ r : ℝ ∂π,
      Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2) (iidMeasure n f) :=
    (integrable_postMean_sq_prod hπ hf).prod_right_ae
  have hsens_eq : sensitivity hn π f Δ =
      ∫ p : ℝ × (Fin n → ℝ), A p * B p ∂(π.prod (iidMeasure n f)) := by
    rw [integral_prod _ hAB]
    unfold sensitivity
    refine integral_congr_ae ?_
    filter_upwards [hae_pm2] with r hr
    exact (part2 n hn π f σsq Δ r r hf hχ hr).2
  have hA2_eq : ∫ p : ℝ × (Fin n → ℝ), (A p) ^ 2 ∂(π.prod (iidMeasure n f)) = bayesMSE n π f := by
    rw [integral_prod _ hA2]
    rfl
  have hB2_eq : ∫ p : ℝ × (Fin n → ℝ), (B p) ^ 2 ∂(π.prod (iidMeasure n f)) =
      chiSqShift f Δ / (n : ℝ) := by
    rw [integral_prod _ hB2]
    dsimp only [B]
    simp_rw [hLavg_int]
    rw [integral_const, probReal_univ, one_smul]
  have hcs : |sensitivity hn π f Δ| ≤
      Real.sqrt (bayesMSE n π f) * Real.sqrt (chiSqShift f Δ / (n : ℝ)) := by
    rw [hsens_eq, ← hA2_eq, ← hB2_eq]
    exact abs_integral_mul_le_sqrt_mul_sqrt hA2 hB2 hAB
  obtain ⟨hb1, hb2⟩ := bayesMSE_le_linear_bounds hn hπ hf
  have hσnn : 0 ≤ σsq := (noiseModel_sigma_pos hf).le
  have hχnn : 0 ≤ chiSqShift f Δ := by
    rw [← hLvar]
    exact integral_nonneg fun _ => sq_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · calc |sensitivity hn π f Δ|
        ≤ Real.sqrt (bayesMSE n π f) * Real.sqrt (chiSqShift f Δ / (n : ℝ)) := hcs
      _ ≤ Real.sqrt (σsq / (n : ℝ)) * Real.sqrt (chiSqShift f Δ / (n : ℝ)) := by
            gcongr
      _ = Real.sqrt ((σsq / (n : ℝ)) * (chiSqShift f Δ / (n : ℝ))) :=
            (Real.sqrt_mul (div_nonneg hσnn hn_pos.le) _).symm
      _ = Real.sqrt ((σsq * chiSqShift f Δ) / (n : ℝ) ^ 2) := by
            congr 1; ring
      _ = Real.sqrt (σsq * chiSqShift f Δ) / Real.sqrt ((n : ℝ) ^ 2) :=
            Real.sqrt_div (mul_nonneg hσnn hχnn) _
      _ = Real.sqrt (σsq * chiSqShift f Δ) / (n : ℝ) := by
            rw [Real.sqrt_sq hn_pos.le]
  · calc |sensitivity hn π f Δ|
        ≤ Real.sqrt (bayesMSE n π f) * Real.sqrt (chiSqShift f Δ / (n : ℝ)) := hcs
      _ ≤ Real.sqrt ((σsq * τsq) / ((n : ℝ) * τsq + σsq)) *
            Real.sqrt (chiSqShift f Δ / (n : ℝ)) := by
            gcongr

private lemma part4 :
    ∀ (n : ℕ) (hn : 0 < n) (π : Measure ℝ) [IsProbabilityMeasure π]
      (f : ℝ → ℝ) (σsq Δ r : ℝ),
        NoiseModel f σsq → ShiftChiSq f Δ →
        Integrable (fun z : Fin n → ℝ => (postMean π f (fun i => r + z i)) ^ 2)
          (iidMeasure n f) →
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condVar n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ))) ∧
        (|condSensitivity hn π f Δ r| ≤
          Real.sqrt (condMSE n π f r) * Real.sqrt (chiSqShift f Δ / (n : ℝ))) := by
  intro n hn π _ f σsq Δ r hf hχ hpm2
  have := noiseMeasure_isProb hf
  have := iidMeasure_isProb n hf
  obtain ⟨hLm, hL2, hL0, hLvar⟩ := likRatio_props hf hχ
  obtain ⟨hLavg2, hLavg_int⟩ := integral_iid_avg_sq hn hf hLm hL2 hL0
  rw [hLvar] at hLavg_int
  have hGm : Measurable (fun z : Fin n → ℝ => postMean π f (fun j => r + z j)) :=
    (measurable_postMean n π hf).comp
      (measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j))
  have hBm : Measurable (fun z : Fin n → ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i)) :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hLm.comp (measurable_pi_apply i))
  have hbound : ∀ c : ℝ,
      |condSensitivity hn π f Δ r| ≤
        Real.sqrt (∫ z : Fin n → ℝ, (postMean π f (fun j => r + z j) - c) ^ 2 ∂(iidMeasure n f)) *
          Real.sqrt (chiSqShift f Δ / (n : ℝ)) := by
    intro c
    have hA2 : Integrable (fun z : Fin n → ℝ => (postMean π f (fun j => r + z j) - c) ^ 2)
        (iidMeasure n f) :=
      integrable_sub_sq hGm.aestronglyMeasurable aestronglyMeasurable_const hpm2 (integrable_const _)
    have hAB : Integrable (fun z : Fin n → ℝ =>
        (postMean π f (fun j => r + z j) - c) *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, likRatio f Δ (z i))) (iidMeasure n f) :=
      integrable_mul_of_sq (hGm.sub measurable_const).aestronglyMeasurable
        hBm.aestronglyMeasurable hA2 hLavg2
    rw [(part2 n hn π f σsq Δ r c hf hχ hpm2).2, ← hLavg_int]
    exact abs_integral_mul_le_sqrt_mul_sqrt hA2 hLavg2 hAB
  exact ⟨hbound (condMean n π f r), hbound r⟩

/-! ### Section 5: Exact Gaussian–Gaussian Closed Form & Sharpness -/

private lemma gaussDensity_eq_pdf (σ : ℝ) :
    gaussDensity σ = gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
  ext z
  unfold gaussDensity gaussianPDFReal
  simp only [sub_zero]
  rfl

private lemma gaussPrior_isPriorModel (μ₀ τ : ℝ) (_hτ : 0 < τ) :
    PriorModel (gaussPrior μ₀ τ) μ₀ (τ ^ 2) := by
  let v : NNReal := ⟨τ ^ 2, sq_nonneg τ⟩
  have hv_coe : (v : ℝ) = τ ^ 2 := rfl
  have hmean : ∫ r : ℝ, r ∂(gaussianReal μ₀ v) = μ₀ := integral_id_gaussianReal
  have hvar_eq : ∫ r : ℝ, (r - μ₀) ^ 2 ∂(gaussianReal μ₀ v) = τ ^ 2 := by
    have hv := variance_id_gaussianReal (μ := μ₀) (v := v)
    rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hv
    simp only [id_eq] at hv
    rw [hmean, hv_coe] at hv
    exact hv
  exact
    { isProb := by unfold gaussPrior; exact instIsProbabilityMeasureGaussianReal _ _
      integrable_id := (memLp_id_gaussianReal 1).integrable le_rfl
      mean_eq := hmean
      integrable_sq := (memLp_id_gaussianReal 2).integrable_sq
      var_eq := hvar_eq }

private lemma gaussDensity_isNoiseModel (σ : ℝ) (hσ : 0 < σ) :
    NoiseModel (gaussDensity σ) (σ ^ 2) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv0 : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hpdf : gaussDensity σ = gaussianPDFReal 0 v := gaussDensity_eq_pdf σ
  have hint_id : Integrable (fun z : ℝ => z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint_sq : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hpos : ∀ z : ℝ, 0 < gaussDensity σ z := by
    rw [hpdf]
    exact fun z => gaussianPDFReal_pos 0 v z hv0
  have hm : Measurable (gaussDensity σ) := by
    rw [hpdf]
    exact measurable_gaussianPDFReal 0 v
  have hint_f : Integrable (gaussDensity σ) volume := by
    rw [hpdf]
    exact integrable_gaussianPDFReal 0 v
  have hint_one : ∫ z : ℝ, gaussDensity σ z = 1 := by
    rw [hpdf]
    exact integral_gaussianPDFReal_eq_one 0 hv0
  have hmul_int : Integrable (fun z : ℝ => z * gaussDensity σ z) volume := by
    have h1 := (integrable_withDensity_iff (μ := volume) (f := gaussianPDF 0 v)
      (g := fun z : ℝ => z) (measurable_gaussianPDF 0 v)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 hv0])
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [toReal_gaussianPDF, hpdf]
  have hmean : ∫ z : ℝ, z * gaussDensity σ z = 0 := by
    have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := v) hv0 (f := fun z : ℝ => z)
    rw [integral_id_gaussianReal] at h1
    have heq : (fun z : ℝ => z * gaussDensity σ z) = fun z => gaussianPDFReal 0 v z • z := by
      ext z; rw [hpdf, smul_eq_mul, mul_comm]
    rw [heq, ← h1]
  have hsq_int : Integrable (fun z : ℝ => z ^ 2 * gaussDensity σ z) volume := by
    have h1 := (integrable_withDensity_iff (μ := volume) (f := gaussianPDF 0 v)
      (g := fun z : ℝ => z ^ 2) (measurable_gaussianPDF 0 v)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 hv0])
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [toReal_gaussianPDF, hpdf]
  have hvar : ∫ z : ℝ, z ^ 2 * gaussDensity σ z = σ ^ 2 := by
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    have h1 := integral_gaussianReal_eq_integral_smul (μ := 0) (v := v) hv0
      (f := fun z : ℝ => z ^ 2)
    have hv := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral (memLp_id_gaussianReal 2).aemeasurable] at hv
    simp only [id_eq] at hv
    rw [integral_id_gaussianReal, hv_coe] at hv
    simp only [sub_zero] at hv
    have heq : (fun z : ℝ => z ^ 2 * gaussDensity σ z) =
        fun z => gaussianPDFReal 0 v z • z ^ 2 := by
      ext z; rw [hpdf, smul_eq_mul, mul_comm]
    rw [heq, ← h1, hv]
  exact
    { pos := hpos
      measurable := hm
      integrable := hint_f
      integral_eq_one := hint_one
      integrable_mul := hmul_int
      mean_zero := hmean
      integrable_sq_mul := hsq_int
      var_eq := hvar }

private lemma gaussDensity_chiSq (σ Δ : ℝ) (hσ : 0 < σ) :
    ShiftChiSq (gaussDensity σ) Δ ∧
    chiSqShift (gaussDensity σ) Δ = Real.exp (Δ ^ 2 / σ ^ 2) - 1 := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv0 : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hσ2 : σ ^ 2 ≠ 0 := by positivity
  have hpdf : gaussDensity σ = gaussianPDFReal 0 v := gaussDensity_eq_pdf σ
  have hratio : ∀ z : ℝ,
      gaussDensity σ (z - Δ) / gaussDensity σ z =
        Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z) := by
    intro z
    unfold gaussDensity
    have hsqrt0 : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hsqrt0, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    field_simp [hσ2]
    ring
  have hsq_exp : ∀ z : ℝ,
      (likRatio (gaussDensity σ) Δ z) ^ 2 =
        Real.exp (-Δ ^ 2 / σ ^ 2) * Real.exp ((2 * Δ / σ ^ 2) * z) -
          2 * (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z)) + 1 := by
    intro z
    unfold likRatio
    rw [hratio z]
    have hsq1 : (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z)) ^ 2 =
        Real.exp (-Δ ^ 2 / σ ^ 2) * Real.exp ((2 * Δ / σ ^ 2) * z) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1 <;> congr 1 <;> ring
    linarith [show (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z) - 1) ^ 2 =
      (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z)) ^ 2 -
        2 * (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z)) + 1 by ring]
  have hI1 : Integrable (fun z : ℝ =>
      Real.exp (-Δ ^ 2 / σ ^ 2) * Real.exp ((2 * Δ / σ ^ 2) * z)) (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (2 * Δ / σ ^ 2)).const_mul _
  have hI2 : Integrable (fun z : ℝ =>
      2 * (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z))) (gaussianReal 0 v) :=
    ((integrable_exp_mul_gaussianReal (μ := 0) (v := v) (Δ / σ ^ 2)).const_mul _).const_mul 2
  have hI12 : Integrable (fun z : ℝ =>
      Real.exp (-Δ ^ 2 / σ ^ 2) * Real.exp ((2 * Δ / σ ^ 2) * z) -
        2 * (Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) * Real.exp ((Δ / σ ^ 2) * z))) (gaussianReal 0 v) :=
    hI1.sub hI2
  have hint_g : Integrable (fun z : ℝ => (likRatio (gaussDensity σ) Δ z) ^ 2)
      (gaussianReal 0 v) := by
    simp_rw [hsq_exp]
    exact hI12.add (integrable_const 1)
  have hShift : ShiftChiSq (gaussDensity σ) Δ := by
    refine ⟨?_⟩
    have h1 := (integrable_withDensity_iff (μ := volume) (f := gaussianPDF 0 v)
      (g := fun z : ℝ => (likRatio (gaussDensity σ) Δ z) ^ 2) (measurable_gaussianPDF 0 v)
      (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp
      (by rwa [← gaussianReal_of_var_ne_zero 0 hv0])
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [toReal_gaussianPDF, hpdf]
  refine ⟨hShift, ?_⟩
  unfold chiSqShift
  have heq_int : ∫ z : ℝ, (likRatio (gaussDensity σ) Δ z) ^ 2 * gaussDensity σ z =
      ∫ z : ℝ, (likRatio (gaussDensity σ) Δ z) ^ 2 ∂(gaussianReal 0 v) := by
    rw [integral_gaussianReal_eq_integral_smul hv0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [hpdf, smul_eq_mul, mul_comm]
  rw [heq_int]
  simp_rw [hsq_exp]
  rw [integral_add hI12 (integrable_const 1), integral_sub hI1 hI2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hmgf : ∀ t : ℝ, ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal 0 v) =
      Real.exp (σ ^ 2 * t ^ 2 / 2) := by
    intro t
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
    rw [hv_coe] at hm
    simpa [mgf] using hm
  rw [hmgf (2 * Δ / σ ^ 2), hmgf (Δ / σ ^ 2), ← Real.exp_add, ← Real.exp_add]
  have he1 : -Δ ^ 2 / σ ^ 2 + σ ^ 2 * (2 * Δ / σ ^ 2) ^ 2 / 2 = Δ ^ 2 / σ ^ 2 := by
    field_simp [hσ2]; ring
  have he2 : -Δ ^ 2 / (2 * σ ^ 2) + σ ^ 2 * (Δ / σ ^ 2) ^ 2 / 2 = 0 := by
    field_simp [hσ2]; ring
  rw [he1, he2, Real.exp_zero]
  ring

private lemma gauss_gauss_postMean {n : ℕ} (μ₀ τ σ : ℝ) (hτ : 0 < τ) (hσ : 0 < σ)
    (x : Fin n → ℝ) :
    postMean (gaussPrior μ₀ τ) (gaussDensity σ) x =
      (σ ^ 2 * μ₀ + τ ^ 2 * ∑ i : Fin n, x i) / ((n : ℝ) * τ ^ 2 + σ ^ 2) := by
  let vτ : NNReal := ⟨τ ^ 2, sq_nonneg τ⟩
  have hvτ0 : vτ ≠ 0 := by
    intro h; have : τ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
  have hden_pos : 0 < (n : ℝ) * τ ^ 2 + σ ^ 2 := by positivity
  set mPost := (σ ^ 2 * μ₀ + τ ^ 2 * ∑ i : Fin n, x i) / ((n : ℝ) * τ ^ 2 + σ ^ 2)
  let vPost : NNReal := ⟨(σ ^ 2 * τ ^ 2) / ((n : ℝ) * τ ^ 2 + σ ^ 2), by positivity⟩
  have hvP_pos : 0 < (vPost : ℝ) := by
    show 0 < (σ ^ 2 * τ ^ 2) / ((n : ℝ) * τ ^ 2 + σ ^ 2)
    positivity
  have hvPost0 : vPost ≠ 0 := by
    intro h
    have h0 : (vPost : ℝ) = 0 := congrArg NNReal.toReal h
    linarith
  set C : ℝ := -(μ₀ ^ 2 / (2 * τ ^ 2)) - (∑ i : Fin n, (x i) ^ 2) / (2 * σ ^ 2) +
    mPost ^ 2 / (2 * (vPost : ℝ))
  set K : ℝ := (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
    ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
    Real.sqrt (2 * Real.pi * (vPost : ℝ)) * Real.exp C
  have hK_pos : 0 < K := by
    dsimp only [K]
    positivity
  have hquad : ∀ r : ℝ,
      -(r - μ₀) ^ 2 / (2 * τ ^ 2) + ∑ i : Fin n, (-(x i - r) ^ 2 / (2 * σ ^ 2)) =
        -(r - mPost) ^ 2 / (2 * (vPost : ℝ)) + C := by
    intro r
    have hsum_sq : ∑ i : Fin n, (-(x i - r) ^ 2 / (2 * σ ^ 2)) =
        (-(∑ i : Fin n, (x i) ^ 2) + 2 * r * (∑ i : Fin n, x i) - (n : ℝ) * r ^ 2) /
          (2 * σ ^ 2) := by
      have h1 : ∀ i : Fin n, -(x i - r) ^ 2 / (2 * σ ^ 2) =
          (-(x i) ^ 2 + 2 * r * x i - r ^ 2) / (2 * σ ^ 2) := fun i => by ring
      simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_sq]
    have hτ2 : τ ^ 2 ≠ 0 := by positivity
    have hσ2 : σ ^ 2 ≠ 0 := by positivity
    have hvP : (vPost : ℝ) = (σ ^ 2 * τ ^ 2) / ((n : ℝ) * τ ^ 2 + σ ^ 2) := rfl
    dsimp only [C, mPost]
    rw [hvP]
    field_simp [hτ2, hσ2, hden_pos.ne']
    ring
  have hfact : ∀ r : ℝ,
      gaussianPDFReal μ₀ vτ r * (∏ i : Fin n, gaussDensity σ (x i - r)) =
        K * gaussianPDFReal mPost vPost r := by
    intro r
    have hprod_g : ∏ i : Fin n, gaussDensity σ (x i - r) =
        ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
          Real.exp (∑ i : Fin n, (-(x i - r) ^ 2 / (2 * σ ^ 2))) := by
      unfold gaussDensity
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Real.exp_sum]
    rw [hprod_g]
    unfold gaussianPDFReal
    have hvτ_coe : (vτ : ℝ) = τ ^ 2 := rfl
    have hsqrt_cancel : Real.sqrt (2 * Real.pi * (vPost : ℝ)) *
        (Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹ = 1 :=
      mul_inv_cancel₀ (by positivity)
    calc (Real.sqrt (2 * Real.pi * (vτ : ℝ)))⁻¹ * Real.exp (-(r - μ₀) ^ 2 / (2 * (vτ : ℝ))) *
            (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
              Real.exp (∑ i : Fin n, (-(x i - r) ^ 2 / (2 * σ ^ 2))))
        = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
            Real.exp (-(r - μ₀) ^ 2 / (2 * τ ^ 2) +
              ∑ i : Fin n, (-(x i - r) ^ 2 / (2 * σ ^ 2))) := by
            rw [hvτ_coe, Real.exp_add]; ring
      _ = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
            Real.exp (-(r - mPost) ^ 2 / (2 * (vPost : ℝ)) + C) := by
            rw [hquad r]
      _ = (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹) ^ n *
            (Real.sqrt (2 * Real.pi * (vPost : ℝ)) * (Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹) *
            (Real.exp C * Real.exp (-(r - mPost) ^ 2 / (2 * (vPost : ℝ)))) := by
            rw [hsqrt_cancel, mul_one, Real.exp_add, mul_comm (Real.exp C)]
      _ = K * ((Real.sqrt (2 * Real.pi * (vPost : ℝ)))⁻¹ *
            Real.exp (-(r - mPost) ^ 2 / (2 * (vPost : ℝ)))) := by
            dsimp only [K]; ring
  have hden : margLik (gaussPrior μ₀ τ) (gaussDensity σ) x = K := by
    unfold margLik gaussPrior
    rw [integral_gaussianReal_eq_integral_smul hvτ0]
    simp_rw [smul_eq_mul, hfact]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one mPost hvPost0, mul_one]
  have hnum : ∫ r : ℝ, r * (∏ i : Fin n, gaussDensity σ (x i - r)) ∂(gaussPrior μ₀ τ) =
      K * mPost := by
    unfold gaussPrior
    rw [integral_gaussianReal_eq_integral_smul hvτ0]
    have heq : (fun r : ℝ => gaussianPDFReal μ₀ vτ r •
        (r * ∏ i : Fin n, gaussDensity σ (x i - r))) =
        fun r => K * (gaussianPDFReal mPost vPost r • r) := by
      ext r
      simp only [smul_eq_mul]
      calc gaussianPDFReal μ₀ vτ r * (r * ∏ i : Fin n, gaussDensity σ (x i - r))
          = (gaussianPDFReal μ₀ vτ r * ∏ i : Fin n, gaussDensity σ (x i - r)) * r := by ring
        _ = K * (gaussianPDFReal mPost vPost r * r) := by rw [hfact r]; ring
    rw [heq, integral_const_mul, ← integral_gaussianReal_eq_integral_smul hvPost0,
        integral_id_gaussianReal]
  unfold postMean
  rw [hnum, hden, mul_div_cancel_left₀ _ hK_pos.ne']

private lemma part5 :
    ∀ (n : ℕ) (hn : 0 < n) (μ₀ τ σ Δ : ℝ), 0 < τ → 0 < σ →
        PriorModel (gaussPrior μ₀ τ) μ₀ (τ ^ 2) ∧
        NoiseModel (gaussDensity σ) (σ ^ 2) ∧
        ShiftChiSq (gaussDensity σ) Δ ∧
        (chiSqShift (gaussDensity σ) Δ = Real.exp (Δ ^ 2 / σ ^ 2) - 1) ∧
        (∀ x : Fin n → ℝ,
          postMean (gaussPrior μ₀ τ) (gaussDensity σ) x =
            (σ ^ 2 * μ₀ + τ ^ 2 * ∑ i : Fin n, x i) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ r : ℝ,
          condSensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ r =
            (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (sensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ =
          (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2)) ∧
        (∀ (π : Measure ℝ) (μR τsq : ℝ), PriorModel π μR τsq →
          |sensitivity hn π (gaussDensity σ) Δ| ≤
            σ * Real.sqrt (Real.exp (Δ ^ 2 / σ ^ 2) - 1) / (n : ℝ)) := by
  intro n hn μ₀ τ σ Δ hτ hσ
  have hP := gaussPrior_isPriorModel μ₀ τ hτ
  have hN := gaussDensity_isNoiseModel σ hσ
  obtain ⟨hShift, hchi⟩ := gaussDensity_chiSq σ Δ hσ
  have hpm := fun x : Fin n → ℝ => gauss_gauss_postMean (n := n) μ₀ τ σ hτ hσ x
  have := hP.isProb
  have := iidMeasure_isProb n hN
  have hcond : ∀ r : ℝ,
      condSensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ r =
        (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2) := by
    intro r
    unfold condSensitivity
    have hdiff : ∀ z : Fin n → ℝ,
        postMean (gaussPrior μ₀ τ) (gaussDensity σ) (shiftAt ⟨0, hn⟩ Δ (fun i => r + z i)) -
          postMean (gaussPrior μ₀ τ) (gaussDensity σ) (fun i => r + z i) =
        (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2) := by
      intro z
      rw [hpm, hpm]
      have hsum : ∑ i : Fin n, shiftAt ⟨0, hn⟩ Δ (fun j => r + z j) i =
          (∑ i : Fin n, (r + z i)) + Δ := by
        unfold shiftAt
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
        have hrest : ∑ i ∈ Finset.univ.erase ⟨0, hn⟩,
            Function.update (fun j => r + z j) ⟨0, hn⟩ (r + z ⟨0, hn⟩ + Δ) i =
            ∑ i ∈ Finset.univ.erase ⟨0, hn⟩, (r + z i) :=
          Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
        rw [hrest, Function.update_self]
        ring
      rw [hsum]
      ring
    simp_rw [hdiff]
    rw [integral_const, probReal_univ, one_smul]
  have hsens : sensitivity hn (gaussPrior μ₀ τ) (gaussDensity σ) Δ =
      (τ ^ 2 * Δ) / ((n : ℝ) * τ ^ 2 + σ ^ 2) := by
    unfold sensitivity
    simp_rw [hcond]
    rw [integral_const, probReal_univ, one_smul]
  have huniv : ∀ (π : Measure ℝ) (μR τsq : ℝ), PriorModel π μR τsq →
      |sensitivity hn π (gaussDensity σ) Δ| ≤
        σ * Real.sqrt (Real.exp (Δ ^ 2 / σ ^ 2) - 1) / (n : ℝ) := by
    intro π μR τsq hπ
    have h1 := (part3 n hn π μR τsq (gaussDensity σ) (σ ^ 2) Δ hπ hN hShift).1
    rw [hchi, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le] at h1
    exact h1
  exact ⟨hP, hN, hShift, hchi, hpm, hcond, hsens, huniv⟩

end OMA.P_mo_337577

theorem OMA.solution : type_of% @OMA.S_mo_337577.main :=
  ⟨OMA.P_mo_337577.part1, OMA.P_mo_337577.part2, OMA.P_mo_337577.part3,
   OMA.P_mo_337577.part4, OMA.P_mo_337577.part5⟩
