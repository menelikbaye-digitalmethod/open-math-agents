import OMAStatements.S_mo_243074
import Mathlib

namespace OMA.W198

open Filter Topology Unitization

noncomputable def ff (k : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (2 ^ (k + 1) * t - 1))

lemma ff_cont (k : ℕ) : Continuous (ff k) := by
  unfold ff; fun_prop

lemma ff_nonneg (k : ℕ) (t : ℝ) : 0 ≤ ff k t := le_max_left _ _

lemma ff_le_one (k : ℕ) (t : ℝ) : ff k t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma ff_zero (k : ℕ) : ff k 0 = 0 := by
  unfold ff; simp

lemma ff_mono (k : ℕ) (t : ℝ) : ff k t ≤ ff (k + 1) t := by
  unfold ff
  rcases le_or_gt t 0 with ht | ht
  · have h1 : 2 ^ (k + 1) * t - 1 ≤ 0 := by
      have : 2 ^ (k + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
      linarith
    have h2 : min 1 (2 ^ (k + 1) * t - 1) ≤ 0 := (min_le_right _ _).trans h1
    rw [max_eq_left h2]; exact le_max_left _ _
  · apply max_le_max le_rfl
    apply min_le_min le_rfl
    have : (2:ℝ) ^ (k + 1) * t ≤ 2 ^ (k + 1 + 1) * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith

lemma ff_mul (k : ℕ) (t : ℝ) : ff (k + 1) t * ff k t = ff k t := by
  by_cases h : 2 ^ (k + 1) * t - 1 ≤ 0
  · have : ff k t = 0 := by
      unfold ff
      exact max_eq_left ((min_le_right _ _).trans h)
    rw [this, mul_zero]
  · rw [not_le] at h
    have ht : 0 < t := by
      by_contra h'; rw [not_lt] at h'
      have : 2 ^ (k + 1) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h'
      linarith
    have : ff (k + 1) t = 1 := by
      unfold ff
      have : (1:ℝ) ≤ 2 ^ (k + 1 + 1) * t - 1 := by
        have : (2:ℝ) ^ (k + 1 + 1) * t = 2 * (2 ^ (k + 1) * t) := by ring
        linarith
      rw [min_eq_left this]; simp
    rw [this, one_mul]

lemma gg_bound (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ t * (1 - ff k t) ^ 2 ∧ t * (1 - ff k t) ^ 2 ≤ (1 / 2) ^ k := by
  refine ⟨by positivity, ?_⟩
  by_cases h : 1 ≤ 2 ^ (k + 1) * t - 1
  · have : ff k t = 1 := by
      unfold ff; rw [min_eq_left h]; simp
    rw [this]; simp
  · rw [not_le] at h
    have h1 : t ≤ (1 / 2) ^ k := by
      have : (2:ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [this] at h
      rw [one_div_pow, le_div_iff₀ (by positivity)]
      nlinarith [ht, (by positivity : (0:ℝ) < 2 ^ k)]
    have h2 : (1 - ff k t) ^ 2 ≤ 1 := by
      have := ff_nonneg k t; have := ff_le_one k t; nlinarith
    calc t * (1 - ff k t) ^ 2 ≤ t * 1 := mul_le_mul_of_nonneg_left h2 ht
      _ ≤ _ := by simpa using h1

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma conj_mono (a Y Z : A) (ha : IsSelfAdjoint a) (hYZ : Y ≤ Z) :
    Y - a * Y - Y * a + a * Y * a ≤ Z - a * Z - Z * a + a * Z * a := by
  rw [← sub_nonneg]
  refine Unitization.inr_nonneg_iff.mp ?_
  have h0 : (0 : Unitization ℂ A) ≤ ((Z - Y : A) : Unitization ℂ A) :=
    inr_nonneg_iff.mpr (sub_nonneg.mpr hYZ)
  have := star_left_conjugate_nonneg h0 (1 - (a : Unitization ℂ A))
  convert this using 1
  rw [star_sub, star_one, ← inr_star, ha.star_eq]
  simp only [inr_sub, inr_add, inr_mul]
  noncomm_ring

variable (e : ℕ → A)

noncomputable def XX (n : ℕ) : A := star (e n) * e n
noncomputable def cc (n : ℕ) : ℝ := (1 / 2) ^ n / (1 + ‖XX e n‖)
noncomputable def YY (n : ℕ) : A := cc e n • XX e n

lemma cc_pos (n : ℕ) : 0 < cc e n := by unfold cc; positivity

lemma YY_nonneg (n : ℕ) : 0 ≤ YY e n :=
  smul_nonneg (cc_pos e n).le (star_mul_self_nonneg _)

lemma YY_norm (n : ℕ) : ‖YY e n‖ ≤ (1 / 2) ^ n := by
  unfold YY cc
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have : 0 ≤ ‖XX e n‖ := norm_nonneg _
  have : (0:ℝ) ≤ (1/2) ^ n := by positivity
  nlinarith

lemma YY_summable : Summable (YY e) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (YY_norm e)

noncomputable def hh : A := ∑' n, YY e n

lemma hh_nonneg : 0 ≤ hh e := tsum_nonneg (YY_nonneg e)

lemma YY_le (n : ℕ) : YY e n ≤ hh e :=
  (YY_summable e).le_tsum n (fun m _ => YY_nonneg e m)

noncomputable def aa (k : ℕ) : A := cfcₙ (ff k) (hh e)

lemma aa_nonneg (k : ℕ) : 0 ≤ aa e k := cfcₙ_nonneg (fun t _ => ff_nonneg k t)

lemma aa_norm (k : ℕ) : ‖aa e k‖ ≤ 1 :=
  norm_cfcₙ_le (fun t _ => by rw [Real.norm_of_nonneg (ff_nonneg k t)]; exact ff_le_one k t)

lemma cmul (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) : cfcₙ (fun t => f t * g t) (hh e) = cfcₙ f (hh e) * cfcₙ g (hh e) :=
  cfcₙ_mul f g (hh e) hf.continuousOn hf0 hg.continuousOn hg0

lemma cadd (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) : cfcₙ (fun t => f t + g t) (hh e) = cfcₙ f (hh e) + cfcₙ g (hh e) :=
  cfcₙ_add f g (hh e) hf.continuousOn hf0 hg.continuousOn hg0

lemma csub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hf0 : f 0 = 0)
    (hg0 : g 0 = 0) : cfcₙ (fun t => f t - g t) (hh e) = cfcₙ f (hh e) - cfcₙ g (hh e) :=
  cfcₙ_sub f g (hh e) hf.continuousOn hf0 hg.continuousOn hg0

lemma aa_mono : Monotone (aa e) := by
  refine monotone_nat_of_le_succ fun k => ?_
  exact cfcₙ_mono (fun t _ => ff_mono k t) (ff_cont k).continuousOn
    (ff_cont (k + 1)).continuousOn (ff_zero k) (ff_zero (k + 1))

lemma aa_comm (m n : ℕ) : aa e m * aa e n = aa e n * aa e m := by
  unfold aa
  rw [← cmul e _ _ (ff_cont m) (ff_cont n) (ff_zero m) (ff_zero n),
    ← cmul e _ _ (ff_cont n) (ff_cont m) (ff_zero n) (ff_zero m)]
  simp only [mul_comm]

lemma aa_succ (n : ℕ) : aa e (n + 1) * aa e n = aa e n := by
  unfold aa
  rw [← cmul e _ _ (ff_cont (n + 1)) (ff_cont n) (ff_zero (n + 1)) (ff_zero n)]
  simp only [ff_mul]

lemma hcfc (k : ℕ) : hh e - aa e k * hh e - hh e * aa e k + aa e k * hh e * aa e k =
    cfcₙ (fun t => t * (1 - ff k t) ^ 2) (hh e) := by
  have hF := ff_cont k
  have hI : Continuous (fun t : ℝ => t) := continuous_id
  have h1 : (fun t : ℝ => t * (1 - ff k t) ^ 2) =
      fun t => ((t - ff k t * t) - t * ff k t) + (ff k t * t) * ff k t := by
    funext t; ring
  have hid : cfcₙ (fun t : ℝ => t) (hh e) = hh e := cfcₙ_id' ℝ (hh e) (hh_nonneg e).isSelfAdjoint
  rw [h1, cadd e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    csub e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    csub e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    cmul e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    cmul e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    cmul e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]),
    cmul e _ _ (by fun_prop) (by fun_prop) (by simp [ff_zero]) (by simp [ff_zero]), hid]
  rfl

lemma key (n k : ℕ) : cc e n * ‖e n - e n * aa e k‖ ^ 2 ≤ (1 / 2) ^ k := by
  have ha : IsSelfAdjoint (aa e k) := (aa_nonneg e k).isSelfAdjoint
  set a := aa e k with ha_def
  set w := e n - e n * a with hw_def
  have hw : star w * w = XX e n - a * XX e n - XX e n * a + a * XX e n * a := by
    simp only [hw_def, XX, star_sub, star_mul, ha.star_eq]
    noncomm_ring
  have hc : cc e n • (star w * w) ≤ hh e - a * hh e - hh e * a + a * hh e * a := by
    have := conj_mono a (YY e n) (hh e) ha (YY_le e n)
    convert this using 1
    rw [hw]
    simp only [YY, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
  have h0 : 0 ≤ cc e n • (star w * w) := smul_nonneg (cc_pos e n).le (star_mul_self_nonneg _)
  have hn := CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 hc
  rw [hcfc e k, norm_smul, CStarRing.norm_star_mul_self, Real.norm_of_nonneg (cc_pos e n).le]
    at hn
  have hb : ‖cfcₙ (fun t => t * (1 - ff k t) ^ 2) (hh e)‖ ≤ (1 / 2) ^ k := by
    refine norm_cfcₙ_le (fun t ht => ?_)
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg (hh e) (hh_nonneg e) t ht
    have := gg_bound k t ht0
    rw [Real.norm_of_nonneg this.1]; exact this.2
  rw [sq]; exact hn.trans hb

lemma right_tendsto (he : ∀ m : A, Tendsto (fun n => m * e n) atTop (𝓝 m)) (m : A) :
    Tendsto (fun k => m * aa e k) atTop (𝓝 m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (he m)) (ε / 3) h3
  have hn' := hn n le_rfl
  rw [dist_eq_norm] at hn'
  set δ := ε / 3 / (‖m‖ + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hcδ : 0 < cc e n * δ ^ 2 := mul_pos (cc_pos e n) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hcδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hkey := key e n k
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hw : ‖e n - e n * aa e k‖ < δ := by
    have h1 : cc e n * ‖e n - e n * aa e k‖ ^ 2 < cc e n * δ ^ 2 := by linarith
    have h2 : ‖e n - e n * aa e k‖ ^ 2 < δ ^ 2 := lt_of_mul_lt_mul_left h1 (cc_pos e n).le
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ0.le (by norm_num)).mp h2
  have hid : m * aa e k - m =
      -((m - m * e n) - (m - m * e n) * aa e k + m * (e n - e n * aa e k)) := by
    noncomm_ring
  rw [hid, norm_neg]
  have hx : ‖m - m * e n‖ < ε / 3 := by rw [norm_sub_rev]; exact hn'
  calc ‖(m - m * e n) - (m - m * e n) * aa e k + m * (e n - e n * aa e k)‖
      ≤ ‖m - m * e n‖ + ‖m - m * e n‖ * ‖aa e k‖ + ‖m‖ * ‖e n - e n * aa e k‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl (norm_mul_le _ _))) (norm_mul_le _ _))
    _ ≤ ‖m - m * e n‖ + ‖m - m * e n‖ * 1 + ‖m‖ * δ := by
        gcongr
        · exact aa_norm e k
    _ < ε := by
        have : ‖m‖ * δ ≤ ε / 3 := by
          rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [norm_nonneg m]
        nlinarith

theorem solution_aux (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (e : ℕ → A) (he : (Filter.map e Filter.atTop).IsApproximateUnit) :
    ∃ a : ℕ → A, (Filter.map a Filter.atTop).IsApproximateUnit ∧
      (∀ n, 0 ≤ a n) ∧ (∀ n, ‖a n‖ ≤ 1) ∧ Monotone a ∧
      (∀ m n, a m * a n = a n * a m) ∧ ∀ n, a (n + 1) * a n = a n := by
  have he' : ∀ m : A, Tendsto (fun n => m * e n) atTop (𝓝 m) := fun m =>
    tendsto_map'_iff.mp (he.tendsto_mul_left m)
  have hl : ∀ m : A, Tendsto (m * ·) (Filter.map (aa e) atTop) (𝓝 m) := fun m =>
    tendsto_map'_iff.mpr (right_tendsto e he' m)
  have hsa : ∀ᶠ x in Filter.map (aa e) atTop, IsSelfAdjoint x :=
    eventually_map.mpr (Eventually.of_forall fun k => (aa_nonneg e k).isSelfAdjoint)
  refine ⟨aa e, ⟨hl, (CStarAlgebra.tendsto_mul_left_iff_tendsto_mul_right hsa).mp hl⟩,
    aa_nonneg e, aa_norm e, aa_mono e, aa_comm e, aa_succ e⟩

end OMA.W198

theorem OMA.solution : type_of% @OMA.S_mo_243074.main := by
  intro A _ _ _ ⟨e, he⟩
  exact OMA.W198.solution_aux A e he
