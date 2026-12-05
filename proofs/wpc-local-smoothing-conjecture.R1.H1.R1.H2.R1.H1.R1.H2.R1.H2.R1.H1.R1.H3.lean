import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0), Analysis/Fourier/WavePackets. -/
namespace OMA.RestrictedPort
noncomputable section
section
-- Periodization

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def wQ8 (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

instance (n : ℕ) : DiscreteTopology (wQ8 n) := by
  unfold wQ8
  infer_instance

instance (n : ℕ) : IsZLattice ℝ (wQ8 n) := by
  unfold wQ8
  infer_instance

theorem integerLattice_coordinate {n : ℕ} (k : wQ8 n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi
end

section
-- Periodic

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Integer frequency vectors in Euclidean coordinates. -/
def wQ2 {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem integerVector_injective {n : ℕ} : Function.Injective (@wQ2 n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : wQ2 k ∈ wQ8 n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [wQ2]⟩

noncomputable def wQ40 (n : ℕ) : (Fin n → ℤ) ≃ wQ8 n :=
  Equiv.ofBijective (fun k => ⟨wQ2 k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

/-- Compact symbols meet only finitely many lattice frequencies. -/
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • wQ2 k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖wQ2 k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖wQ2 k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [wQ2, Real.norm_eq_abs] using
        PiLp.norm_apply_le (wQ2 k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [wQ2, Real.norm_eq_abs] using
        PiLp.norm_apply_le (wQ2 k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2

/-- The angular frequencies of the physical torus of side `100`. -/
noncomputable def wQ37 {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • wQ2 k

noncomputable def wQ6 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖wQ37 k‖ : ℝ) : ℂ)) *
    φ (h • wQ37 k)

theorem wQ32 {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (wQ6 φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change wQ6 φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • wQ2 k) ≠ 0
  contrapose! hk
  simp [wQ6, wQ37, smul_smul, hk]

/-- Kernel relative to physical Lebesgue measure on a fundamental cube of
side `100`. `UnitAddTorus` is used as the coordinate model `x/100`. -/
noncomputable def wQ41 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, wQ6 φ h T k * UnitAddTorus.mFourier k x

/-- Frequency-localized half-wave on the physical torus of side `100`.
Fourier coefficients use probability Haar measure, cancelling the physical
volume normalization in the convolution formula. -/
noncomputable def wQ1 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, wQ6 φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x

open UnitAddTorus in
theorem wQ9 {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ6 φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold wQ6
    fun_prop
  exact hc.measurable

theorem wQ20 {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    Summable (fun k : Fin n → ℤ => wQ6 φ h T k *
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x) := by
  apply summable_of_hasFiniteSupport
  apply (wQ32 hs hh T).subset
  intro k hk
  contrapose! hk
  simp only [Function.mem_support, not_not] at *
  simp [hk]

theorem wQ46 {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]

theorem wQ45 {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem wQ23 {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (wQ45 k y).le)

theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [wQ46, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl

/-- Fourier multiplication agrees with convolution by the normalized kernel. -/
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    wQ1 φ h T f x =
      (100 : ℂ) ^ n * ∫ y, wQ41 φ h T (x - y) * f y := by
  classical
  let S := (wQ32 hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : wQ6 φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, wQ6 φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, wQ6 φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : wQ1 φ h T f x =
      ∑ k ∈ S, wQ6 φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (wQ6 φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [wQ46, mul_assoc]
    exact ((wQ23 hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (wQ6 φ h T k)
  rw [hop]
  simp only [wQ41, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (wQ6 φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => wQ6 φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]
end

section
-- Poisson

open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def wQ4 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

theorem wQ34 {n : ℕ} : Continuous (@wQ4 n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : wQ4 (wQ2 k + x) = wQ4 x := by
  ext i
  simp [wQ4, wQ2]

theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (wQ2 k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (wQ8 n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (wQ40 n).tsum_eq _ |>.symm

theorem wQ36 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (wQ2 k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (wQ8 n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (wQ40 n).tsum_eq _ |>.symm

theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (wQ4 x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

/-- Fourier transform samples in the convention with the character `exp(-2π i k·x)`. -/
noncomputable def wQ12 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (wQ4 x) * f x

theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (wQ4 x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    wQ34).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (wQ45 k (wQ4 x)).le)

/-- The Fourier coefficients of an integrable lattice periodization are the
Euclidean Fourier transform sampled on the dual lattice. -/
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (wQ4 x) = ∑' k : Fin n → ℤ, f (wQ2 k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = wQ12 f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (wQ4 x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (wQ2 k + x) = UnitAddTorus.mFourier (-m) (wQ4 x) *
        f (wQ2 k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (wQ2 k))).restrict
  · rw [← wQ36 (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne

/-- Multidimensional Poisson summation for an integrable function whose
periodization is continuous and whose dual-lattice samples are summable. -/
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (wQ4 x) = ∑' k : Fin n → ℤ, f (wQ2 k + x))
    (hs : Summable (wQ12 f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (wQ2 k + x)) =
      ∑' k : Fin n → ℤ, wQ12 f k *
        UnitAddTorus.mFourier k (wQ4 x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = wQ12 f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (wQ4 x)).tsum_eq.symm

theorem wQ18 {n : ℕ} : Function.Surjective (@wQ4 n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i

theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@wQ4 n) := by
  apply IsOpenMap.isQuotientMap _ wQ34 wQ18
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap

theorem wQ43 {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : wQ4 x = wQ4 y) :
    ∃ k : Fin n → ℤ, x = wQ2 k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [wQ4] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]

theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    wQ2 (k + l) = wQ2 k + wQ2 l := by
  ext i
  simp [wQ2]

theorem wQ44 {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (wQ2 l + (wQ2 k + x))) =
      ∑' l : Fin n → ℤ, f (wQ2 l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (wQ2 l + x))

/-- Local normal convergence allows the periodized sum to descend continuously
to the torus. This is a construction, rather than an assumed periodic extension. -/
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (wQ2 k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (wQ4 x) = ∑' k : Fin n → ℤ, f (wQ2 k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (wQ2 k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (wQ2 k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (wQ18 x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (wQ4 x) = g x := by
    have hq := (wQ18 (wQ4 x)).choose_spec
    obtain ⟨k, hk⟩ := wQ43 hq
    dsimp [F]
    rw [hk, hg, wQ44, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ wQ4 = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩

set_option maxHeartbeats 2000000 in
private theorem summable_subtypeWeight (n M : ℕ) (hM : Module.finrank ℤ (wQ8 n) < M) :
    Summable (fun k : wQ8 n => ((1 + ‖k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : wQ8 n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (wQ8 n) M hM)
  have hw : Summable (fun z : wQ8 n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  exact hw

set_option maxHeartbeats 2000000 in
theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (wQ8 n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖wQ2 k‖) ^ M)⁻¹) := by
  have h := (summable_subtypeWeight n M hM).comp_injective (wQ40 n).injective
  apply h.congr
  intro k
  rfl

/-- Schwartz decay gives locally normal convergence of all lattice translates. -/
theorem wQ25 {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (wQ2 k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (wQ8 n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (wQ2 k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖wQ2 k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖wQ2 k‖ ≤ (1 + R) * (1 + ‖wQ2 k + x‖) := by
      have ht := norm_sub_le (wQ2 k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (wQ2 k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖wQ2 k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (wQ2 k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (wQ2 k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x

theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (wQ4 x) =
      Complex.exp (((2 * Real.pi * ⟪x, wQ2 k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, wQ4,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, wQ2, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

theorem wQ26 {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    wQ12 f k = 𝓕 f (wQ2 k) := by
  rw [wQ12, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : wQ2 (-k) = -wQ2 k := by ext i; simp [wQ2]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring

theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (wQ2 k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (wQ25 f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  apply ha.congr
  intro k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl

/-- Poisson summation on the full Euclidean integer lattice, in every finite dimension. -/
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (wQ2 k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (wQ2 k) *
        UnitAddTorus.mFourier k (wQ4 x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (wQ25 f)
  have hs : Summable (wQ12 (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [wQ26, SchwartzMap.fourier_coe]
  simpa only [wQ26, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x
end

section
-- LinearKernel

open _root_.MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp

/-- Exact change of variables for the Fourier kernel under an arbitrary
invertible linear frequency transformation, including anisotropic ones. -/
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl

/-- Jacobian-normalized spatial changes of variables preserve kernel L1
norms. The transpose determinant is what cancels the frequency Jacobian. -/
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]

/-- In particular, rotating and anisotropically rescaling a multiplier
does not change the L1 norm of its inverse-Fourier kernel. -/
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ
end

section
-- KernelIdentity

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform

noncomputable def wQ33 {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ

theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (wQ33 φ h T) :=
  hs.mul_left

theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (wQ33 φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (wQ33 φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)

/-- The Schwartz symbol expressed in the unit-torus dual coordinate. -/
noncomputable def wQ19 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))

theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    wQ19 hs hφ hzero hh T ξ =
      wQ33 φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl

theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    wQ19 hs hφ hzero hh T (wQ2 k) = wQ6 φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold wQ33 wQ6 wQ37
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp

/-- The exact Poisson identity for the cutoff wave symbol, with the physical
side-100 kernel normalization. -/
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    wQ41 φ h T (wQ4 x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (wQ19 hs hφ hzero hh T)) (wQ2 k + x) := by
  rw [tsum_mul_left, wQ41]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]
end

section
-- Young

open _root_.MeasureTheory
open scoped ENNReal NNReal

/-- Hölder's inequality against the constant function, with no finiteness
assumption on the measure or integral. -/
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow

/-- Weighted Hölder in a form suited to convolution. -/
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-- Young's inequality for the nonnegative convolution, before taking the
`p`-th root. It allows infinite integrals. -/
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring

/-- Complex convolution, written explicitly to expose the operator used by
the Euclidean transfer argument. -/
noncomputable def wQ14 (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ

theorem aestronglyMeasurable_complexConvolution {k f : G → ℂ}
    (hk : AEStronglyMeasurable k μ) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (wQ14 k f μ) μ := by
  exact (hk.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf).integral_prod_right'

theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖wQ14 k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [wQ14, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))

/-- The finite-exponent `L¹ × Lᵖ → Lᵖ` Young inequality. -/
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (wQ14 k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
  have hp₀ : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr₀ : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top]
  have hb := ENNReal.rpow_le_rpow (complexConvolution_rpow_integral_le (μ := μ) hk hf hpr)
    (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr₀.ne', ENNReal.rpow_one] using hb

end Convolution

section WaveTail

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

end WaveTail
end

section
-- PeriodicKernel

open _root_.MeasureTheory
open scoped ENNReal

noncomputable local instance periodicKernelCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance periodicKernelCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance periodicKernelCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (wQ4 x) := by
  rw [UnitAddTorus.lintegral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setLIntegral_comp_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

noncomputable def wQ39 {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val

theorem measurable_torusRepresentative {n : ℕ} : Measurable (@wQ39 n) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).measurable)

theorem torusProjection_representative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    wQ4 (wQ39 x) = x := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).symm
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x) = x
  exact MeasurableEquiv.symm_apply_apply _ x

/-- Periodization as an actual measurable function on the compact torus. -/
noncomputable def wQ7 {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (wQ2 k + wQ39 x)

theorem wQ29 {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) : Measurable (wQ7 K) := by
  apply Measurable.tsum
  intro k
  exact hK.comp (measurable_const.add measurable_torusRepresentative)

theorem wQ27 {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    wQ7 K (wQ4 x) = ∑' k : Fin n → ℤ, K (wQ2 k + x) := by
  obtain ⟨k, hk⟩ := wQ43 (torusProjection_representative (wQ4 x))
  unfold wQ7
  rw [hk, wQ44]

/-- Periodization does not increase the L1 norm, with normalized torus Haar
measure. This holds for measurable kernels, not merely Schwartz kernels. -/
theorem wQ28 {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) :
    eLpNorm (wQ7 K) 1 volume ≤ eLpNorm K 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm, lintegral_torus_eq_unitCell,
    wQ36]
  simp_rw [wQ27]
  calc
    _ ≤ ∫⁻ x in unitCell n, ∑' k : Fin n → ℤ, ‖K (wQ2 k + x)‖ₑ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := by
      rw [lintegral_tsum]
      intro k
      exact (hK.enorm.comp (measurable_const.add measurable_id)).aemeasurable

/-- Uniform L1 control of a Euclidean kernel immediately gives all finite
`Lp` multiplier bounds on the torus. -/
theorem eLpNorm_periodized_convolution_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    eLpNorm (wQ14 (wQ7 K) f volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume :=
  (eLpNorm_complexConvolution_le_of_measurable (wQ29 hK) hf hp hp_top).trans
    (mul_le_mul' (wQ28 hK) le_rfl)

/-- The endpoint Young estimate in pointwise form, useful for the
amplitude pieces in the restricted-sector argument. -/
theorem enorm_complexConvolution_le_of_enorm_bound {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {k f : G → ℂ} (hk : Measurable k) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) (x : G) :
    ‖wQ14 k f μ x‖ₑ ≤ eLpNorm k 1 μ * B := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * B ∂μ := lintegral_mono fun y => by
      rw [enorm_mul]
      exact mul_le_mul' le_rfl (hf (x - y))
    _ = _ := lintegral_mul_const B hk.enorm

theorem eLpNorm_periodized_convolution_top_le {n : ℕ}
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K)
    {f : UnitAddTorus (Fin n) → ℂ} (hfm : Measurable f) {B : ℝ≥0∞}
    (hf : ∀ y, ‖f y‖ₑ ≤ B) :
    eLpNorm (wQ14 (wQ7 K) f volume) ∞ volume ≤
      eLpNorm K 1 volume * B := by
  rw [eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  exact Filter.Eventually.of_forall fun x =>
    (enorm_complexConvolution_le_of_enorm_bound (wQ29 hK) hf x).trans
      (mul_le_mul' (wQ28 hK) le_rfl)
end

section
-- SectorMultiplier

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable local instance sectorCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance sectorCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance sectorCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance sectorTorusNegInvariant (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq

noncomputable def wQ13 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (wQ19 hs hφ hz hh T)

/-- The actual Fourier-series operator is convolution by the periodized
inverse symbol. Physical side-length factors cancel exactly. -/
theorem wQ16 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) :
    wQ1 φ h T f = wQ14
      (wQ7 (wQ13 hs hφ hz hh T)) f volume := by
  let K : EuclideanSpace ℝ (Fin n) → ℂ := wQ13 hs hφ hz hh T
  have hk (z : UnitAddTorus (Fin n)) : wQ41 φ h T z =
      ((100 : ℂ) ^ n)⁻¹ * wQ7 K z := by
    obtain ⟨y, rfl⟩ := wQ18 z
    rw [periodicKernel_eq_inverseSymbol_sum hs hφ hz hh, wQ27,
      tsum_mul_left]
    rfl
  funext x
  rw [periodicHalfWave_eq_kernel_integral hs hh T hf]
  simp_rw [hk, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  change (∫ y, wQ7 K (x - y) * f y) =
    ∫ y, wQ7 K y * f (x - y)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y => wQ7 K y * f (x - y)) volume x

/-- The unit-torus symbol at zero time is just a positive scalar frequency
rescaling; its inverse Fourier kernel has the original L1 norm. -/
theorem wQ21 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (wQ13 hs hφ hz hh 0) 1 volume =
      eLpNorm (𝓕⁻ φ) 1 volume := by
  let a := h * (2 * Real.pi / 100)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n)) (Units.mk0 a ha)
  have he : (wQ19 hs hφ hz hh 0 : EuclideanSpace ℝ (Fin n) → ℂ) = φ ∘ A := by
    funext ξ
    change wQ33 φ h 0 (a • ξ) = φ (a • ξ)
    simp [wQ33]
  have hi : Measurable (𝓕⁻ φ) := by
    have heq : ((𝓕⁻ (hs.toSchwartzMap hφ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φ := by
      rw [SchwartzMap.fourierInv_coe]
      rfl
    rw [← heq]
    exact (𝓕⁻ (hs.toSchwartzMap hφ)).continuous.measurable
  unfold wQ13
  rw [SchwartzMap.fourierInv_coe, he]
  exact eLpNorm_fourierInv_comp_linearEquiv A φ hi

/-- Uniform in the semiclassical scale, the actual periodic cutoff has
operator norm at most the L1 norm of the unscaled inverse symbol. -/
theorem wQ35 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (wQ1 φ h 0 f) p volume ≤
      eLpNorm (𝓕⁻ φ) 1 volume * eLpNorm f p volume := by
  rw [wQ16 hs hφ hz hh 0 hfi]
  have hb := eLpNorm_periodized_convolution_le
    (wQ13 hs hφ hz hh 0).continuous.measurable hf hp hp_top
  rwa [wQ21 hs hφ hz hh] at hb

/-- The endpoint bound required after applying a sector projection to an
amplitude shell. The input bound is pointwise and the output is the genuine
Fourier multiplier, not a separately postulated operator. -/
theorem wQ31 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {B : ℝ≥0∞}
    (hb : ∀ x, ‖f x‖ₑ ≤ B) :
    eLpNorm (wQ1 φ h 0 f) ⊤ volume ≤ eLpNorm (𝓕⁻ φ) 1 volume * B := by
  rw [wQ16 hs hφ hz hh 0 hfi]
  have he := eLpNorm_periodized_convolution_top_le
    (wQ13 hs hφ hz hh 0).continuous.measurable hf hb
  rwa [wQ21 hs hφ hz hh] at he
end

section
-- Cubes

open _root_.MeasureTheory
open scoped ENNReal

theorem wQ38 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]
end

section
-- Amplitude

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable def wQ3 {X : Type*} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f

noncomputable def wQ5 {X : Type*} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f

theorem wQ11 {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (a : ℝ) : Measurable (wQ3 a f) :=
  hf.indicator (measurableSet_lt hf.norm measurable_const)

theorem wQ10 {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (j : ℕ) : Measurable (wQ5 j f) :=
  hf.indicator ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_lt hf.norm measurable_const))

theorem amplitudeTruncation_succ {X : Type*} (f : X → ℂ) (j : ℕ) :
    wQ3 ((2 : ℝ) ^ (j + 1)) f =
      wQ3 ((2 : ℝ) ^ j) f + wQ5 j f := by
  funext x
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  by_cases h₀ : ‖f x‖ < (2 : ℝ) ^ j
  · have h₁ := lt_of_lt_of_le h₀ hpow
    simp [wQ3, wQ5, h₀, h₁, not_le.mpr h₀]
  · by_cases h₁ : ‖f x‖ < (2 : ℝ) ^ (j + 1)
    · simp [wQ3, wQ5, h₀, h₁, le_of_not_gt h₀]
    · simp [wQ3, wQ5, h₀, h₁]

/-- A bounded function decomposes exactly into the low-amplitude piece
and finitely many dyadic shells; the pieces need not be frequency localized. -/
theorem amplitude_decomposition {X : Type*} (f : X → ℂ) (N : ℕ)
    (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    f = wQ3 1 f + ∑ j ∈ Finset.range N, wQ5 j f := by
  have hsum : wQ3 ((2 : ℝ) ^ N) f =
      wQ3 1 f + ∑ j ∈ Finset.range N, wQ5 j f := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih => rw [amplitudeTruncation_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [← hsum]
  funext x
  simp [wQ3, hN x]

theorem wQ17 {X : Type*} (f : X → ℂ) (x : X) :
    ‖wQ3 1 f x‖ₑ ≤ 1 := by
  by_cases hx : ‖f x‖ < 1
  · rw [wQ3, Set.indicator_of_mem (show x ∈ {x | ‖f x‖ < 1} from hx),
      ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.le
  · simp [wQ3, hx]

theorem amplitudeTruncation_one_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (wQ3 1 f) p μ ≤ 1 := by
  simpa using eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := p)
    (Filter.Eventually.of_forall (wQ17 f))

theorem wQ42 {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) :
    ‖wQ5 j f x‖ₑ ≤ (2 : ℝ≥0∞) ^ (j + 1) := by
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [wQ5, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hx.2.le
  · simp [wQ5, hx]

/-- The shell's lower amplitude gives precisely the mixed-norm bound
needed for the sector estimate, with no finite-integral convention. -/
theorem amplitudePiece_mixed_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (∫⁻ x, ‖wQ5 j f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul _ ((wQ10 hf j).enorm.pow_const _)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [wQ5, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    have ha : (2 : ℝ≥0∞) ^ j ≤ ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hx.1
    calc
      _ ≤ ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow ha (by linarith)) le_rfl
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
        congr 1
        ring
  · simp [wQ5, hx]

theorem amplitudePiece_mixed_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (wQ5 j f) 2 μ) ^ (2 : ℝ) ≤
      (eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
  have hp₀ : 0 < p := by linarith
  have htwo : (eLpNorm (wQ5 j f) 2 μ) ^ (2 : ℝ) =
      ∫⁻ x, ‖wQ5 j f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using wQ38 (p := 2) (by norm_num) (by simp)
      (wQ10 hf j).aestronglyMeasurable
  have hpow : (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using wQ38
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [htwo, hpow]
  exact amplitudePiece_mixed_integral_le hf j hp

theorem wQ22 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (j : ℕ) :
    Integrable (wQ5 j f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(wQ10 hf j).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (Filter.Eventually.of_forall (wQ42 f j)))
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

theorem wQ15 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) :
    Integrable (wQ3 1 f) μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(wQ11 hf 1).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (Filter.Eventually.of_forall (wQ17 f)))
  simp

theorem mixed_product_bound {K X Y A : ℝ≥0∞} {p : ℝ} (hp : 2 ≤ p)
    (hY : Y ≤ K * (2 * A)) :
    Y ^ (p - 2) * (K * X) ^ (2 : ℝ) ≤
      K ^ p * (2 : ℝ≥0∞) ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ)) := by
  calc
    _ ≤ (K * (2 * A)) ^ (p - 2) * (K * X) ^ (2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hY (by linarith)) le_rfl
    _ = (K ^ (p - 2) * K ^ (2 : ℝ)) *
        (2 ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ))) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
        sub_add_cancel]
      ac_rfl

section Periodic

noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance amplitudeCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance amplitudeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Applying the sector multiplier after amplitude truncation preserves
the exact mixed-norm control needed by the restricted sector theorem. -/
theorem projected_amplitudePiece_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (wQ1 φ h 0 (wQ5 j f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (wQ1 φ h 0 (wQ5 j f)) 2 volume) ^ (2 : ℝ) ≤
    (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
      (eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := wQ22 (μ := volume) hf j
  have htwo := wQ35 hs hφ hz hh
    (wQ10 hf j) hi (p := 2) (by norm_num) (by simp)
  have htop := wQ31 hs hφ hz hh
    (wQ10 hf j) hi (wQ42 f j)
  have htop' : eLpNorm (wQ1 φ h 0 (wQ5 j f)) ⊤ volume ≤
      K * (2 * (2 : ℝ≥0∞) ^ j) := by simpa [K, pow_succ, mul_comm] using htop
  calc
    _ ≤ (eLpNorm (wQ1 φ h 0 (wQ5 j f)) ⊤ volume) ^ (p - 2) *
        (K * eLpNorm (wQ5 j f) 2 volume) ^ (2 : ℝ) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ ≤ K ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
        (((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (wQ5 j f) 2 volume) ^ (2 : ℝ)) :=
      mixed_product_bound hp htop'
    _ ≤ _ := mul_le_mul' le_rfl (amplitudePiece_mixed_norm_le hf j hp)

theorem projected_lowAmplitude_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (wQ1 φ h 0 (wQ3 1 f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (wQ1 φ h 0 (wQ3 1 f)) 2 volume) ^ (2 : ℝ) ≤
      (eLpNorm (𝓕⁻ φ) 1 volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := wQ15 (μ := volume) hf
  have ht : eLpNorm (wQ1 φ h 0 (wQ3 1 f)) ⊤ volume ≤ K := by
    simpa only [mul_one] using wQ31 hs hφ hz hh
      (wQ11 hf 1) hi (wQ17 f)
  have htwo : eLpNorm (wQ1 φ h 0 (wQ3 1 f)) 2 volume ≤ K := by
    have hb := wQ35 hs hφ hz hh
      (wQ11 hf 1) hi (p := 2) (by norm_num) (by simp)
    calc
      _ ≤ K * eLpNorm (wQ3 1 f) 2 volume := hb
      _ ≤ K * 1 := mul_le_mul' le_rfl (amplitudeTruncation_one_norm_le (μ := volume) hf 2)
      _ = K := mul_one K
  calc
    _ ≤ K ^ (p - 2) * K ^ (2 : ℝ) := mul_le_mul'
      (ENNReal.rpow_le_rpow ht (by linarith)) (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]

end Periodic
end

section
-- SectorAssembly

open _root_.MeasureTheory
open scoped ENNReal FourierTransform

noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance assemblyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance assemblyCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem periodicHalfWave_finset_symbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    wQ1 (∑ i ∈ s, φ i) h T f = ∑ i ∈ s, wQ1 (φ i) h T f := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i hi => wQ20 (hs i hi) hh T f x)
  simpa only [wQ1, wQ6, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_mul] using ht

theorem mFourierCoeff_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, f i) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (f i) k := by
  simp only [UnitAddTorus.mFourierCoeff, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => wQ23 (hf i hi) (-k))

theorem periodicHalfWave_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : ι → UnitAddTorus (Fin n) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    wQ1 φ h T (∑ i ∈ s, f i) = ∑ i ∈ s, wQ1 φ h T (f i) := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i (_ : i ∈ s) => wQ20 hs hh T (f i) x)
  simpa only [wQ1, mFourierCoeff_finset_input_sum s f hf,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] using ht

theorem periodicHalfWave_add_input {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    wQ1 φ h T (f + g) = wQ1 φ h T f + wQ1 φ h T g := by
  have hc (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
    simp only [UnitAddTorus.mFourierCoeff, Pi.add_apply, smul_eq_mul, mul_add]
    exact integral_add (wQ23 hf (-k)) (wQ23 hg (-k))
  funext x
  simp only [wQ1, hc, mul_add, add_mul, Pi.add_apply]
  exact (wQ20 hs hh T f x).tsum_add (wQ20 hs hh T g x)

/-- The order of operations in the manuscript: amplitude decomposition
first, and only then frequency projection and half-wave propagation. -/
theorem periodicHalfWave_amplitude_decomposition {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    wQ1 φ h T f = wQ1 φ h T (wQ3 1 f) +
      ∑ j ∈ Finset.range N, wQ1 φ h T (wQ5 j f) := by
  have hsum : Integrable (∑ j ∈ Finset.range N, wQ5 j f) := by
    exact integrable_finsetSum' (Finset.range N)
      (fun j _ => wQ22 (μ := volume) hf j)
  calc
    _ = wQ1 φ h T (wQ3 1 f +
        ∑ j ∈ Finset.range N, wQ5 j f) :=
      congrArg (wQ1 φ h T) (amplitude_decomposition f N hN)
    _ = _ := by
      rw [periodicHalfWave_add_input hs hh T (wQ15 hf) hsum,
        periodicHalfWave_finset_input_sum _ hs hh T _ (fun j _ => wQ22 hf j)]

/-- Summing the actual propagated amplitude pieces costs at most their
number. This is valid for any spacetime observation measure. -/
theorem periodic_amplitude_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 φ h q.1 (wQ3 1 f) q.2) p μ ≤ D)
    (hhi : ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 φ h q.1 (wQ5 j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 φ h q.1 f q.2) p μ ≤
      (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 φ h q.1 f q.2) =
      (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 φ h q.1 (wQ3 1 f) q.2) +
      ∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
        wQ1 φ h q.1 (wQ5 j f) q.2) := by
    funext q
    rw [periodicHalfWave_amplitude_decomposition hs hh q.1 hf N hN]
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    _ ≤ eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
          wQ1 φ h q.1 (wQ3 1 f) q.2) p μ +
        eLpNorm (∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
          wQ1 φ h q.1 (wQ5 j f) q.2)) p μ := eLpNorm_add_le
            (wQ9 _ _ _).aestronglyMeasurable
            (Finset.aestronglyMeasurable_sum _ (fun j _ => (wQ9 _ _ _).aestronglyMeasurable)) hp
    _ ≤ D + ∑ _j ∈ Finset.range N, D := add_le_add hlo
      ((eLpNorm_sum_le (fun i _ => (wQ9 _ _ _).aestronglyMeasurable) hp).trans (Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_range.mp hj))))
    _ = _ := by simp [nsmul_eq_mul, add_mul, add_comm]

/-- Finite angular and amplitude decompositions assemble into the genuine
periodic half-wave estimate with precisely the product of their counts. -/
theorem periodic_sector_amplitude_norm_bound {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 (φ i) h q.1 (wQ3 1 f) q.2) p μ ≤ D)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 (φ i) h q.1 (wQ5 j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 (∑ i ∈ s, φ i) h q.1 f q.2) =
      ∑ i ∈ s, (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 (φ i) h q.1 f q.2) := by
    funext q
    rw [periodicHalfWave_finset_symbol_sum s φ hs hh]
    simp only [Finset.sum_apply]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        wQ1 (φ i) h q.1 f q.2) p μ := eLpNorm_sum_le (fun i _ => (wQ9 _ _ _).aestronglyMeasurable) hp
    _ ≤ ∑ _i ∈ s, (N + 1 : ℝ≥0∞) * D := Finset.sum_le_sum fun i hi =>
      periodic_amplitude_norm_bound (hs i hi) hh hf N hN hp (hlo i hi) (hhi i hi)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]
end

section
-- RestrictedSector

open _root_.MeasureTheory
open scoped ENNReal FourierTransform ContDiff

noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance restrictedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance restrictedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem wQ30 {A R B : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : A ^ p ≤ R * B ^ p) : A ≤ R ^ (1 / p) * B := by
  have hh := ENNReal.rpow_le_rpow h (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using hh

/-- The restricted sector estimate is used only on the individual frequency
projections of amplitude pieces. The mixed L∞/L² input is bounded by the
genuine Lᵖ input, with the cutoff's proved L¹ kernel constant. -/
theorem wQ24 {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) {R : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hr : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 φ h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (wQ1 φ h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (wQ1 φ h 0 g) 2 volume) ^ (2 : ℝ))) :
    let D := (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
      max 1 (eLpNorm f (.ofReal p) volume)
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 φ h q.1 (wQ3 1 f) q.2) (.ofReal p) μ ≤ D ∧
    ∀ j, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 φ h q.1 (wQ5 j f) q.2) (.ofReal p) μ ≤ D := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have h2 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (p - 2) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (show 0 ≤ p - 2 by linarith)
  constructor
  · have hl := (hr _ (wQ11 hf 1)
      (wQ15 hf)).trans
      (mul_le_mul' le_rfl (projected_lowAmplitude_mixed_norm_le hs hφ hz hh hf hp))
    have hl' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        wQ1 φ h q.1 (wQ3 1 f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) * 1 ^ p := by
      simpa only [ENNReal.one_rpow, mul_one] using hl.trans
        (show R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p ≤
            R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) from
          le_mul_of_one_le_right' h2)
    exact (wQ30 hp0 hl').trans
      (mul_le_mul' le_rfl (le_max_left _ _))
  · intro j
    have hj := (hr _ (wQ10 hf j) (wQ22 hf j)).trans
      (mul_le_mul' le_rfl (projected_amplitudePiece_mixed_norm_le hs hφ hz hh hf j hp))
    have hj' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        wQ1 φ h q.1 (wQ5 j f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) *
          (eLpNorm f (.ofReal p) volume) ^ p := by
      simpa only [mul_assoc] using hj
    exact (wQ30 hp0 hj').trans
      (mul_le_mul' le_rfl (le_max_right _ _))

/-- The manuscript's restricted-type sector estimate assembles into an
ordinary Lᵖ estimate for bounded data. The only analytic premise here is
the displayed mixed-norm estimate for individual narrow sectors. -/
theorem periodic_bound_of_restricted_sectors {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (hz : ∀ i ∈ s, (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {p : ℝ} (hp : 2 ≤ p) {R K : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hK : ∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K)
    (hr : ∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => wQ1 (φ i) h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (wQ1 (φ i) h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (wQ1 (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      wQ1 (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume)) := by
  have hp0 : 0 < p := by linarith
  have hpc : (1 : ℝ≥0∞) ≤ .ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hm (i : ι) (hi : i ∈ s) :
      (R * (eLpNorm (𝓕⁻ (φ i)) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) ≤
      (R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) := by
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hK i hi) hp0.le)) le_rfl)
      (one_div_nonneg.mpr hp0.le)) le_rfl
  apply periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hpc
  · intro i hi
    exact (wQ24 (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).1.trans (hm i hi)
  · intro i hi j _
    exact ((wQ24 (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).2 j).trans (hm i hi)
end

end
end OMA.RestrictedPort

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n ι s φ freq W hs hφ hz h hh f hf N hN p hp R K μ hK hr
  exact OMA.RestrictedPort.periodic_bound_of_restricted_sectors s φ hs hφ hz hh hf N hN hp hK hr
