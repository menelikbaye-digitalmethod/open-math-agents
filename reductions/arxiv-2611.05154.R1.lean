import OMAStatements.S_arxiv_2611_05154
import Mathlib

/-!
# Reduction of arxiv-2611.05154 (Stein's generalized spherical maximal operator)

The target is Conjecture 1.7 of Nowak, Roncal and Szarek, as stated in the survey
arXiv:2611.05154: the maximal operator `M^α f = sup_{t > 0} |M^α_t f|` is bounded on `L^p(ℝ^n)`
exactly in the region given there.

The four hypotheses use the local maximal operator, where the supremum runs over `0 < t ≤ 1` only,
in every positive statement.

* `H1`: necessity. Boundedness of the full maximal operator forces `p > 1` and the stated region.
  This is known (Stein; Nowak, Roncal and Szarek; Liu, Shen, Song and Yan).
* `H2`: the local maximal operator is bounded for `1 < p < 2` and `α > 1 - n + n / p`
  (Stein's range, known).
* `H3`: the local maximal operator is bounded in the open region for `p ≥ 2`
  (known for `n = 2`, open for `n ≥ 3` and `2 < p < P_n`).
* `H4`: the local maximal operator is bounded on the boundary segment `p > 2n/(n-1)`,
  `α = -(n-1)/p` (open in every dimension).

Proved here:

* `fourier_dilate`, `sphericalMean_dilate`: the generalized spherical means commute with dilations,
  `M^α_t (f(c ·))(x) = M^α_{tc} f (c x)`.
* `continuous_sphericalMean`, `measurable_localMax`: every mean is continuous in `x`, so each
  truncated maximal function is lower semicontinuous and measurable.
* `lintegral_comp_smul_pos`: the change of variables `x ↦ c x` for lower integrals.
* `strongBounded_of_local`: a bound for the supremum over `0 < t ≤ 1` gives the same bound, with the
  same constant, for the supremum over `0 < t ≤ T` (dilation), and then for the supremum over all
  `t > 0` (monotone convergence).
-/

namespace OMA.R_arxiv_2611_05154_R1

open OMA.S_arxiv_2611_05154
open MeasureTheory
open scoped ENNReal NNReal FourierTransform

/-- Necessity: boundedness of the full maximal operator forces `p > 1` and the conjectured
region. -/
def H1 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 ≤ p → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    StrongBounded n α p →
      1 < p ∧
        ((p < 2 ∧ 1 - (n : ℝ) + (n : ℝ) / p < α) ∨
         (2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
         (criticalExponent n < p ∧ -((n : ℝ) - 1) / p ≤ α))

/-- Stein's range `1 < p < 2`, for the local maximal operator (supremum over `0 < t ≤ 1`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 1 < p → p < 2 → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    1 - (n : ℝ) + (n : ℝ) / p < α →
      ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
        (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
            ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

/-- The open region for `p ≥ 2`, for the local maximal operator (supremum over `0 < t ≤ 1`). -/
def H3 : Prop :=
  ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → (∀ j : ℕ, α + (n : ℝ) / 2 ≠ -(j : ℝ)) →
    ((2 ≤ p ∧ p ≤ criticalExponent n ∧ 1 / p - ((n : ℝ) - 1) / 2 < α) ∨
      (criticalExponent n < p ∧ -((n : ℝ) - 1) / p < α)) →
      ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
        (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
            ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
          (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

/-- The boundary segment `p > 2n/(n-1)`, `α = -(n-1)/p`, for the local maximal operator
(supremum over `0 < t ≤ 1`). -/
def H4 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 2 ≤ n → criticalExponent n < p →
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
      (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ENNReal.ofReal ‖sphericalMean (-((n : ℝ) - 1) / p) t.val f x‖) ^ p) ≤
        (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p

/-! ### Dilations -/

/-- The dilate `x ↦ f (c x)` of a Schwartz function is a Schwartz function. -/
lemma exists_dilate {n : ℕ} {c : ℝ} (hc : 0 < c) (f : SchwartzMap (Space n) ℂ) :
    ∃ g : SchwartzMap (Space n) ℂ, ∀ x, g x = f (c • x) := by
  let e : Space n ≃L[ℝ] Space n :=
    { toFun := fun x => c • x
      invFun := fun x => c⁻¹ • x
      map_add' := smul_add c
      map_smul' := fun r x => smul_comm c r x
      left_inv := fun x => inv_smul_smul₀ hc.ne' x
      right_inv := fun x => smul_inv_smul₀ hc.ne' x
      continuous_toFun := continuous_const_smul c
      continuous_invFun := continuous_const_smul c⁻¹ }
  exact ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f, fun x => rfl⟩

/-- The Fourier transform of a dilate. No integrability is needed. -/
lemma fourier_dilate {n : ℕ} (g : Space n → ℂ) {c : ℝ} (hc : 0 < c) (ξ : Space n) :
    𝓕 (fun v : Space n => g (c • v)) ξ = ((c ^ n)⁻¹ : ℝ) • 𝓕 g (c⁻¹ • ξ) := by
  have h0 := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
    (fun u : Space n => 𝐞 (-(inner ℝ u (c⁻¹ • ξ))) • g u) c
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc n))] at h0
  rw [Real.fourier_eq, Real.fourier_eq]
  refine Eq.trans ?_ h0
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hin : inner ℝ (c • v) (c⁻¹ • ξ) = inner ℝ v ξ := by
    rw [real_inner_smul_left, real_inner_smul_right, mul_inv_cancel_left₀ hc.ne']
  simp only [hin]

/-- Dilation covariance of the generalized spherical means:
`M^α_t (f (c ·)) (x) = M^α_{t c} f (c x)`. -/
lemma sphericalMean_dilate {n : ℕ} (α t : ℝ) {c : ℝ} (hc : 0 < c)
    (f g : SchwartzMap (Space n) ℂ) (hg : ∀ x, g x = f (c • x)) (x : Space n) :
    sphericalMean α t g x = sphericalMean α (t * c) f (c • x) := by
  have hgfun : (g : Space n → ℂ) = fun v : Space n => f (c • v) := funext hg
  have hG := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure (Space n)))
    (fun η : Space n => 𝐞 (inner ℝ η (c • x)) •
      ((sphericalMultiplier n α (t * c * ‖η‖) : ℂ) * 𝓕 (f : Space n → ℂ) η)) c⁻¹
  have habs : |((c⁻¹) ^ n)⁻¹| = c ^ n := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hc n)]
  rw [finrank_euclideanSpace_fin, habs] at hG
  have e1 : sphericalMean α t g x = ∫ ξ : Space n, 𝐞 (inner ℝ ξ x) •
      ((sphericalMultiplier n α (t * ‖ξ‖) : ℂ) * 𝓕 (fun v : Space n => f (c • v)) ξ) := by
    rw [← hgfun]
    exact Real.fourierInv_eq _ _
  have e2 : sphericalMean α (t * c) f (c • x) = ∫ η : Space n, 𝐞 (inner ℝ η (c • x)) •
      ((sphericalMultiplier n α (t * c * ‖η‖) : ℂ) * 𝓕 (f : Space n → ℂ) η) :=
    Real.fourierInv_eq _ _
  have key : ∀ ξ : Space n,
      𝐞 (inner ℝ ξ x) • ((sphericalMultiplier n α (t * ‖ξ‖) : ℂ) *
        𝓕 (fun v : Space n => f (c • v)) ξ) =
      ((c ^ n)⁻¹ : ℝ) • (𝐞 (inner ℝ (c⁻¹ • ξ) (c • x)) •
        ((sphericalMultiplier n α (t * c * ‖c⁻¹ • ξ‖) : ℂ) *
          𝓕 (f : Space n → ℂ) (c⁻¹ • ξ))) := by
    intro ξ
    have h2 : inner ℝ (c⁻¹ • ξ) (c • x) = inner ℝ ξ x := by
      rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hc.ne']
    have h3 : t * c * ‖c⁻¹ • ξ‖ = t * ‖ξ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), mul_assoc,
        mul_inv_cancel_left₀ hc.ne']
    rw [fourier_dilate (f : Space n → ℂ) hc ξ, h2, h3]
    simp only [Circle.smul_def, Complex.real_smul, smul_eq_mul]
    ring
  rw [e1, e2]
  calc ∫ ξ : Space n, 𝐞 (inner ℝ ξ x) •
        ((sphericalMultiplier n α (t * ‖ξ‖) : ℂ) * 𝓕 (fun v : Space n => f (c • v)) ξ)
      = ∫ ξ : Space n, ((c ^ n)⁻¹ : ℝ) • (𝐞 (inner ℝ (c⁻¹ • ξ) (c • x)) •
          ((sphericalMultiplier n α (t * c * ‖c⁻¹ • ξ‖) : ℂ) *
            𝓕 (f : Space n → ℂ) (c⁻¹ • ξ))) :=
        integral_congr_ae (Filter.Eventually.of_forall key)
    _ = ((c ^ n)⁻¹ : ℝ) • ∫ ξ : Space n, (𝐞 (inner ℝ (c⁻¹ • ξ) (c • x)) •
          ((sphericalMultiplier n α (t * c * ‖c⁻¹ • ξ‖) : ℂ) *
            𝓕 (f : Space n → ℂ) (c⁻¹ • ξ))) :=
        integral_smul _ _
    _ = ((c ^ n)⁻¹ : ℝ) • (c ^ n • ∫ η : Space n, 𝐞 (inner ℝ η (c • x)) •
          ((sphericalMultiplier n α (t * c * ‖η‖) : ℂ) * 𝓕 (f : Space n → ℂ) η)) := by
        exact congrArg (fun z : ℂ => ((c ^ n)⁻¹ : ℝ) • z) hG
    _ = ∫ η : Space n, 𝐞 (inner ℝ η (c • x)) •
          ((sphericalMultiplier n α (t * c * ‖η‖) : ℂ) * 𝓕 (f : Space n → ℂ) η) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_pos hc n).ne', one_smul]

/-- Change of variables `x ↦ c x` in a lower integral. No measurability is needed. -/
lemma lintegral_comp_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (F : Space n → ℝ≥0∞) :
    ∫⁻ x, F (c • x) = ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ x, F x := by
  have hmap := MeasureTheory.Measure.map_addHaar_smul (μ := (volume : Measure (Space n))) hc.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hc n))] at hmap
  have h1 : ∫⁻ a, F a ∂(Measure.map (fun x : Space n => c • x) volume) = ∫⁻ a, F (c • a) :=
    MeasureTheory.lintegral_map_equiv F (MeasurableEquiv.smul₀ c hc.ne')
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

/-! ### Continuity and measurability -/

/-- The inverse Fourier integral of any function is continuous: if the function is not
integrable, the integral is identically zero. -/
lemma continuous_fourierInv_any {n : ℕ} (g : Space n → ℂ) : Continuous (𝓕⁻ g) := by
  by_cases hg : Integrable g
  · have h1 : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg
    have h2 : 𝓕⁻ g = fun w : Space n => 𝓕 g (-w) :=
      funext fun w => Real.fourierInv_eq_fourier_neg g w
    rw [h2]
    exact h1.comp continuous_neg
  · have h0 : 𝓕⁻ g = fun _ : Space n => (0 : ℂ) := by
      funext w
      rw [Real.fourierInv_eq]
      refine integral_undef fun hint => hg ?_
      have hiff := Real.fourierIntegral_convergent_iff (μ := (volume : Measure (Space n)))
        (f := g) (-w)
      simp only [inner_neg_right, neg_neg] at hiff
      exact hiff.mp hint
    rw [h0]
    exact continuous_const

/-- Every generalized spherical mean of a Schwartz function is continuous. -/
lemma continuous_sphericalMean {n : ℕ} (α t : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Continuous (sphericalMean α t f) :=
  continuous_fourierInv_any _

/-- The truncated maximal function is lower semicontinuous, hence measurable. -/
lemma measurable_localMax {n : ℕ} (α T p : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun x : Space n => (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
      ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) := by
  have hlsc : LowerSemicontinuous (fun x : Space n => ⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
      ENNReal.ofReal ‖sphericalMean α t.val f x‖) := by
    refine lowerSemicontinuous_iSup fun t => Continuous.lowerSemicontinuous ?_
    exact ENNReal.continuous_ofReal.comp
      (continuous_norm.comp (continuous_sphericalMean α t.val f))
  exact hlsc.measurable.pow_const p

/-! ### From the local to the global maximal operator -/

/-- A bound for the supremum over `0 < t ≤ 1` gives the same bound, with the same constant, for
the supremum over `0 < t ≤ T`. -/
lemma local_bound_scale {n : ℕ} {α p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hC : ∀ f : SchwartzMap (Space n) ℂ,
      (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
        (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p)
    (f : SchwartzMap (Space n) ℂ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
        ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
      (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p := by
  obtain ⟨g, hg⟩ := exists_dilate hT f
  have hpt : ∀ x : Space n,
      (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T}, ENNReal.ofReal ‖sphericalMean α t.val f (T • x)‖) ≤
        ⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1}, ENNReal.ofReal ‖sphericalMean α t.val g x‖ := by
    intro x
    refine iSup_le fun t => ?_
    have ht1 : 0 < t.val / T ∧ t.val / T ≤ 1 :=
      ⟨div_pos t.2.1 hT, (div_le_one hT).mpr t.2.2⟩
    have heq : sphericalMean α (t.val / T) g x = sphericalMean α t.val f (T • x) := by
      rw [sphericalMean_dilate α (t.val / T) hT f g hg x, div_mul_cancel₀ _ hT.ne']
    rw [← heq]
    exact le_iSup (fun s : {t : ℝ // 0 < t ∧ t ≤ 1} =>
      ENNReal.ofReal ‖sphericalMean α s.val g x‖) ⟨t.val / T, ht1⟩
  have hL : (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
        ENNReal.ofReal ‖sphericalMean α t.val f (T • x)‖) ^ p) ≤
      ∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
        ENNReal.ofReal ‖sphericalMean α t.val g x‖) ^ p :=
    lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hp.le
  have hR : (∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ p) = ∫⁻ x, (ENNReal.ofReal ‖f (T • x)‖) ^ p := by
    simp only [hg]
  have s1 := lintegral_comp_smul_pos hT (fun y : Space n =>
    (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T}, ENNReal.ofReal ‖sphericalMean α t.val f y‖) ^ p)
  have s2 := lintegral_comp_smul_pos hT (fun y : Space n => (ENNReal.ofReal ‖f y‖) ^ p)
  have hchain : ENNReal.ofReal ((T ^ n)⁻¹) * (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
        ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
      ENNReal.ofReal ((T ^ n)⁻¹) * ((C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p) :=
    calc ENNReal.ofReal ((T ^ n)⁻¹) * (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
          ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p)
        = ∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ T},
          ENNReal.ofReal ‖sphericalMean α t.val f (T • x)‖) ^ p := s1.symm
      _ ≤ ∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ENNReal.ofReal ‖sphericalMean α t.val g x‖) ^ p := hL
      _ ≤ (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖g x‖) ^ p := hC g
      _ = (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f (T • x)‖) ^ p := by rw [hR]
      _ = (C : ℝ≥0∞) * (ENNReal.ofReal ((T ^ n)⁻¹) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p) :=
          congrArg (fun z : ℝ≥0∞ => (C : ℝ≥0∞) * z) s2
      _ = ENNReal.ofReal ((T ^ n)⁻¹) * ((C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p) :=
          mul_left_comm _ _ _
  have hc0 : ENNReal.ofReal ((T ^ n)⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr (pow_pos hT n)
  exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp hchain

/-- Local boundedness (supremum over `0 < t ≤ 1`) implies boundedness of the full maximal
operator, with the same constant. -/
theorem strongBounded_of_local {n : ℕ} {α p : ℝ} (hp : 0 < p)
    (h : ∃ C : ℝ≥0, ∀ f : SchwartzMap (Space n) ℂ,
      (∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ 1},
          ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p) ≤
        (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p) :
    StrongBounded n α p := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun f => ?_⟩
  have hsup : ∀ x : Space n, sphericalMaximal α f x =
      ⨆ N : ℕ, ⨆ t : {t : ℝ // 0 < t ∧ t ≤ (N : ℝ) + 1},
        ENNReal.ofReal ‖sphericalMean α t.val f x‖ := by
    intro x
    unfold sphericalMaximal
    apply le_antisymm
    · refine iSup_le fun t => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge t.val
      refine le_iSup_of_le N ?_
      exact le_iSup (fun s : {t : ℝ // 0 < t ∧ t ≤ (N : ℝ) + 1} =>
        ENNReal.ofReal ‖sphericalMean α s.val f x‖) ⟨t.val, t.2, by linarith⟩
    · refine iSup_le fun N => iSup_le fun t => ?_
      exact le_iSup (fun s : {t : ℝ // 0 < t} =>
        ENNReal.ofReal ‖sphericalMean α s.val f x‖) ⟨t.val, t.2.1⟩
  have hpow : ∀ x : Space n, (sphericalMaximal α f x) ^ p =
      ⨆ N : ℕ, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ (N : ℝ) + 1},
        ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p := by
    intro x
    rw [hsup x]
    exact (ENNReal.orderIsoRpow p hp).map_iSup _
  calc (∫⁻ x, (sphericalMaximal α f x) ^ p)
      = ∫⁻ x, ⨆ N : ℕ, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ (N : ℝ) + 1},
          ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p :=
        lintegral_congr hpow
    _ = ⨆ N : ℕ, ∫⁻ x, (⨆ t : {t : ℝ // 0 < t ∧ t ≤ (N : ℝ) + 1},
          ENNReal.ofReal ‖sphericalMean α t.val f x‖) ^ p := by
        refine lintegral_iSup (fun N => measurable_localMax α ((N : ℝ) + 1) p f) ?_
        intro N M hNM x
        refine ENNReal.rpow_le_rpow (iSup_le fun t => ?_) hp.le
        have hNM' : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
        exact le_iSup (fun s : {t : ℝ // 0 < t ∧ t ≤ (M : ℝ) + 1} =>
          ENNReal.ofReal ‖sphericalMean α s.val f x‖) ⟨t.val, t.2.1, by linarith [t.2.2]⟩
    _ ≤ (C : ℝ≥0∞) * ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p :=
        iSup_le fun N => local_bound_scale hp hC f (by positivity)

/-! ### The reduction -/

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_05154.main := by
  intro h1 h2 h3 h4 n α p hn hp hpole
  constructor
  · exact h1 n α p hn hp hpole
  · rintro ⟨hp1, hcase⟩
    have hp0 : 0 < p := by linarith
    rcases hcase with ⟨hp2, hα⟩ | ⟨hp2, hpc, hα⟩ | ⟨hpc, hα⟩
    · exact strongBounded_of_local hp0 (h2 n α p hn hp1 hp2 hpole hα)
    · exact strongBounded_of_local hp0 (h3 n α p hn hpole (Or.inl ⟨hp2, hpc, hα⟩))
    · rcases lt_or_eq_of_le hα with hlt | heq
      · exact strongBounded_of_local hp0 (h3 n α p hn hpole (Or.inr ⟨hpc, hlt⟩))
      · subst heq
        exact strongBounded_of_local hp0 (h4 n p hn hpc)

end OMA.R_arxiv_2611_05154_R1
