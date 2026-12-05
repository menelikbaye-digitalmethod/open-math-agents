import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0). -/

noncomputable section

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set

open scoped ContDiff

def angularGridSize (R γ : ℝ) : ℕ := ⌈R / γ⌉₊

/-- A grid in a fixed `d`-dimensional chart has the sharp `γ⁻ᵈ`
cardinality, including the endpoint and rounding costs. -/
theorem angularGrid_card_bound (d : ℕ) {R γ : ℝ} (hR : 0 ≤ R)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) :
    (Fintype.card (Fin d → Fin (2 * angularGridSize R γ + 1)) : ℝ) ≤
      ((2 * R + 3) / γ) ^ d := by
  have hM := (Nat.ceil_lt_add_one (div_nonneg hR hγ.le)).le
  change (angularGridSize R γ : ℝ) ≤ R / γ + 1 at hM
  have hb : (2 * angularGridSize R γ + 1 : ℝ) ≤ (2 * R + 3) / γ := by
    apply (le_div_iff₀ hγ).mpr
    have hm := (mul_le_mul_of_nonneg_right hM hγ.le)
    rw [add_mul, div_mul_cancel₀ _ hγ.ne'] at hm
    nlinarith
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hb d

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory FourierTransform

open scoped Real

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ENNReal NNReal

open scoped ContDiff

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
noncomputable def complexConvolution (k f : G → ℂ) (μ : Measure G) (x : G) : ℂ :=
  ∫ y, k y * f (x - y) ∂μ

theorem complexConvolution_rpow_integral_le {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, ‖complexConvolution k f μ x‖ₑ ^ p ∂μ) ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  apply le_trans ?_ (lintegral_convolution_rpow_le hk.enorm hf.enorm hp)
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow ?_ (by linarith)
  simpa only [complexConvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (fun y => k y * f (x - y))

/-- The finite-exponent `L¹ × Lᵖ → Lᵖ` Young inequality. -/
theorem eLpNorm_complexConvolution_le_of_measurable {k f : G → ℂ}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (complexConvolution k f μ) p μ ≤ eLpNorm k 1 μ * eLpNorm f p μ := by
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

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance

instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance

theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ContDiff RealInnerProductSpace

/-- Integer frequency vectors in Euclidean coordinates. -/
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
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
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2

/-- The angular frequencies of the physical torus of side `100`. -/
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k

noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)

theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]

/-- Kernel relative to physical Lebesgue measure on a fundamental cube of
side `100`. `UnitAddTorus` is used as the coordinate model `x/100`. -/
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x

/-- Frequency-localized half-wave on the physical torus of side `100`.
Fourier coefficients use probability Haar measure, cancelling the physical
volume normalization in the convolution formula. -/
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x

theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]

theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)

theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl

/-- Fourier multiplication agrees with convolution by the normalized kernel. -/
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open Topology

open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]

theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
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
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x

theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)

/-- The Fourier coefficients of an integrable lattice periodization are the
Euclidean Fourier transform sampled on the dual lattice. -/
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne

/-- Multidimensional Poisson summation for an integrable function whose
periodization is continuous and whose dual-lattice samples are summable. -/
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm

theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i

theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap

theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]

theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]

theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))

/-- Local normal convergence allows the periodized sum to descend continuously
to the torus. This is a construction, rather than an assumed periodic extension. -/
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩

theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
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
  convert hw.comp_injective (integerLatticeEquiv n).injective using 1 <;> rfl

/-- Schwartz decay gives locally normal convergence of all lattice translates. -/
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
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
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring

theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  convert ha using 1 <;> try rfl
  funext k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl

/-- Poisson summation on the full Euclidean integer lattice, in every finite dimension. -/
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory Set

open scoped ComplexConjugate

def torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) : C(UnitAddTorus D, ℂ) :=
  ∑ i, a i • UnitAddTorus.mFourier (m i)

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set Metric

open scoped ContDiff

theorem exists_compact_complex_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : E → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ∀ x ∈ K, f x = 1 := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, hf, hfr, hfs, hfe⟩ := exists_contMDiff_support_eq_eq_one_iff (modelWithCornersSelf ℝ E) (n := ⊤) hVo hK.isClosed hKV
  have he : tsupport (fun x => (f x : ℂ)) = closure V := by
    unfold tsupport
    congr 1
    ext x
    simpa only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using
      (iff_of_eq (congrArg (x ∈ ·) hfs))
  refine ⟨fun x => (f x : ℂ), ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp hf.contDiff
  · change IsCompact (tsupport (fun x => (f x : ℂ)))
    rw [he]
    exact hVc
  · exact he ▸ hVU
  · intro x hx
    dsimp only
    rw [(hfe x).mp hx]
    simp

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set _root_.MeasureTheory

open scoped ComplexConjugate

theorem mFourierCoeff_torusIndexedWave {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) :
    UnitAddTorus.mFourierCoeff (torusIndexedWave m a) k =
      ∑ i, if m i = k then a i else 0 := by
  classical
  have hi : UnitAddTorus.mFourierCoeff (torusIndexedWave m a) k =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        (ContinuousMap.toLp 2 volume ℂ (torusIndexedWave m a)) := by
    rw [ContinuousMap.inner_toLp]
    simp only [UnitAddTorus.mFourierCoeff, ← UnitAddTorus.mFourier_neg, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hi]
  simp only [torusIndexedWave, map_sum, map_smul, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier]
  by_cases he : m i = k
  · simp [he]
  · simp [he, Ne.symm he]

theorem mFourierCoeff_torusIndexedWave_at {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (hm : Function.Injective m) (a : ι → ℂ) (i : ι) :
    UnitAddTorus.mFourierCoeff (torusIndexedWave m a) (m i) = a i := by
  classical
  rw [mFourierCoeff_torusIndexedWave]
  simp [hm.eq_iff]

theorem mFourierCoeff_torusIndexedWave_off {D ι : Type*} [Fintype D] [Fintype ι]
    (m : ι → D → ℤ) (a : ι → ℂ) (k : D → ℤ) (hk : k ∉ Set.range m) :
    UnitAddTorus.mFourierCoeff (torusIndexedWave m a) k = 0 := by
  rw [mFourierCoeff_torusIndexedWave]
  apply Finset.sum_eq_zero
  intro i hi
  exact if_neg (fun h => hk ⟨i, h⟩)

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set _root_.MeasureTheory

def spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    C(UnitAddTorus (Fin n), ℂ) :=
  torusIndexedWave (fun k : s => k.val)
    (fun k => φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val)

theorem periodicHalfWave_eq_finite_sum {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h t f x =
      ∑ k : s, Complex.exp (-Complex.I * ((t * ‖periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x := by
  rw [Finset.sum_coe_sort s (fun k : Fin n → ℤ =>
    Complex.exp (-Complex.I * ((t * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
      (φ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourier k x)]
  unfold periodicHalfWave
  rw [tsum_eq_sum (s := s)]
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [periodicSymbol]
    ring
  · intro k hk
    simp [periodicSymbol, hs k hk]

theorem periodicHalfWave_zero_eq_spectralTorusPolynomial {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h 0 f = spectralTorusPolynomial s φ h f := by
  funext x
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  simp [spectralTorusPolynomial, torusIndexedWave]

theorem exists_spectral_index_set {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) :
    ∃ s : Finset (Fin n → ℤ),
      (∀ k ∈ s, φ (h • periodicFrequency k) ≠ 0) ∧
      (∀ k ∉ s, φ (h • periodicFrequency k) = 0) := by
  classical
  have hf : (Function.support (fun k => φ (h • periodicFrequency k))).Finite := by
    simpa only [periodicFrequency, smul_smul] using
      finite_support_lattice_sample hφ (show 0 < h * (2 * Real.pi / 100) by positivity)
  refine ⟨hf.toFinset, ?_, ?_⟩
  · intro k hk
    exact hf.mem_toFinset.mp hk
  · intro k hk
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ContDiff RealInnerProductSpace FourierTransform

noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ

theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left

theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)

/-- The Schwartz symbol expressed in the unit-torus dual coordinate. -/
noncomputable def periodicSchwartzSymbol {n : ℕ}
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
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl

theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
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
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set _root_.MeasureTheory

open scoped ENNReal

theorem norm_periodicHalfWave_finite_le {n : ℕ} (s : Finset (Fin n → ℤ))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (hs : ∀ k ∉ s, φ (h • periodicFrequency k) = 0)
    (f : UnitAddTorus (Fin n) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin n)) :
    ‖periodicHalfWave φ h t f x‖ ≤
      ∑ k : s, ‖φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ := by
  rw [periodicHalfWave_eq_finite_sum s φ h hs]
  calc
    _ ≤ ∑ k : s, ‖Complex.exp (-Complex.I * ((t * ‖periodicFrequency k.val‖ : ℝ) : ℂ)) *
        (φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val) *
          UnitAddTorus.mFourier k.val x‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [Complex.norm_exp, norm_mFourier_apply]

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set _root_.MeasureTheory

open scoped ENNReal

def frequencyBox (n M : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ))

theorem card_frequencyBox (n M : ℕ) : (frequencyBox n M).card = (2 * M + 1) ^ n := by
  have he : (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) := by push_cast; ring
  simp only [frequencyBox, Fintype.card_piFinset, Int.card_Icc, he, Int.toNat_natCast]
  simp

/-- A compact symbol samples at most `O(h⁻ⁿ)` lattice frequencies,
uniformly on the fixed side-100 torus. -/
theorem exists_uniform_frequency_count {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ s : Finset (Fin n → ℤ), (s.card : ℝ) ≤ C * (h⁻¹) ^ n ∧
        ∀ k ∉ s, φ (h • periodicFrequency k) = 0 := by
  obtain ⟨B, hB, hbound⟩ := hc.isBounded.exists_pos_norm_le
  let c : ℝ := 2 * Real.pi / 100
  have hc0 : 0 < c := by dsimp [c]; positivity
  let R : ℝ := B / c
  have hR : 0 < R := div_pos hB hc0
  refine ⟨(2 * R + 3) ^ n, by positivity, ?_⟩
  intro h hh hh1
  let M := angularGridSize R h
  refine ⟨frequencyBox n M, ?_, ?_⟩
  · rw [card_frequencyBox, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have ht := angularGrid_card_bound n hR.le hh hh1
    simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv, mul_pow, M] using ht
  · intro k hk
    by_contra hn
    have hnorm : h * c * ‖integerVector k‖ ≤ B := by
      have hb := hbound _ (subset_tsupport φ hn)
      simpa only [periodicFrequency, norm_smul, Real.norm_eq_abs, abs_of_pos hh,
        abs_of_pos hc0, ← mul_assoc, c] using hb
    have hnorm' : ‖integerVector k‖ ≤ R / h := by
      apply (le_div_iff₀ hh).mpr
      dsimp [R]
      apply (le_div_iff₀ hc0).mpr
      nlinarith
    have hall (i : Fin n) : |((k i : ℤ) : ℝ)| ≤ (M : ℝ) := by
      have hi : |((k i : ℤ) : ℝ)| ≤ ‖integerVector k‖ := by
        simpa only [integerVector, Real.norm_eq_abs] using PiLp.norm_apply_le (integerVector k) i
      exact hi.trans (hnorm'.trans (Nat.le_ceil _))
    apply hk
    simp only [frequencyBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    constructor
    · exact_mod_cast (abs_le.mp (hall i)).1
    · exact_mod_cast (abs_le.mp (hall i)).2

theorem norm_mFourierCoeff_le_integral {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ)
    (k : Fin n → ℤ) : ‖UnitAddTorus.mFourierCoeff f k‖ ≤ ∫ x, ‖f x‖ := by
  unfold UnitAddTorus.mFourierCoeff
  have ht := norm_integral_le_integral_norm (μ := volume)
    (fun x => UnitAddTorus.mFourier (-k) x • f x)
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using ht

/-- The coarse Bernstein bound sufficient for the logarithmic amplitude
count. Its `h⁻ⁿ` exponent is deliberately nonsharp; no loss is introduced
in the final logarithmic power. -/
theorem periodic_coarse_bernstein {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : UnitAddTorus (Fin n) → ℂ, ∀ t x,
        ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by
  obtain ⟨C, hC, hcount⟩ := exists_uniform_frequency_count hc
  obtain ⟨B, hφB⟩ := hφ.norm.bddAbove_range_of_hasCompactSupport hc.norm
  let D : ℝ := max 1 B
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφD (ξ : Space n) : ‖φ ξ‖ ≤ D := (hφB ⟨ξ, rfl⟩).trans (le_max_right _ _)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro h hh hh1 f t x
  obtain ⟨s, hs, hoff⟩ := hcount h hh hh1
  have hfi : 0 ≤ ∫ y, ‖f y‖ := integral_nonneg (fun _ => norm_nonneg _)
  calc
    _ ≤ ∑ k : s, ‖φ (h • periodicFrequency k.val) * UnitAddTorus.mFourierCoeff f k.val‖ :=
      norm_periodicHalfWave_finite_le s φ h hoff f t x
    _ ≤ ∑ _k : s, D * ∫ y, ‖f y‖ := by
      apply Finset.sum_le_sum
      intro k hk
      rw [norm_mul]
      exact mul_le_mul (hφD _) (norm_mFourierCoeff_le_integral f k.val)
        (norm_nonneg _) hD.le
    _ = (s.card : ℝ) * (D * ∫ y, ‖f y‖) := by simp
    _ ≤ (C * (h⁻¹) ^ n) * (D * ∫ y, ‖f y‖) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg hD.le hfi)
    _ = (C * D) * (h⁻¹) ^ n * ∫ y, ‖f y‖ := by ring

theorem periodic_coarse_bernstein_normalized {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
        Integrable f → eLpNorm f p volume ≤ 1 → ∀ t x,
          ‖periodicHalfWave φ h t f x‖ ≤ C * (h⁻¹) ^ n := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein hφ hc
  refine ⟨C, hC, ?_⟩
  intro h hh hh1 p hp f hf hfn t x
  have hL1 : ENNReal.ofReal (∫ y, ‖f y‖) ≤ 1 := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hf,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp hf.aestronglyMeasurable).trans hfn
  have hL1' : (∫ y, ‖f y‖) ≤ 1 := by exact_mod_cast hL1
  exact (hbound h hh hh1 f t x).trans
    (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL1'
      (show 0 ≤ C * (h⁻¹) ^ n by positivity)))

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ENNReal

/-- Polynomially bounded amplitudes require only logarithmically many
dyadic levels, with the constant uniform in the semiclassical scale. -/
theorem exists_logarithmic_amplitude_count (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        C * (h⁻¹) ^ n < (2 : ℝ) ^ N := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogC : 0 ≤ Real.log (C + 1) := Real.log_nonneg (by linarith)
  let a := Real.log (C + 1) / Real.log 2
  let b := (n : ℝ) / Real.log 2
  have ha : 0 ≤ a := div_nonneg hlogC hlog2.le
  have hb : 0 ≤ b := div_nonneg (by positivity) hlog2.le
  refine ⟨a + b + 3, by linarith, ?_⟩
  intro h hh hh1
  have hhi : 0 < h⁻¹ := inv_pos.mpr hh
  have hl : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  let x := (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) / Real.log 2
  have hx : 0 ≤ x := div_nonneg (by positivity) hlog2.le
  let N := ⌈x⌉₊ + 1
  have hround : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hxexpand : x = a + b * Real.log h⁻¹ := by dsimp [x, a, b]; ring
  refine ⟨N, ?_, ?_⟩
  · have hN : (N + 1 : ℝ) < x + 3 := by
      dsimp [N]
      push_cast
      linarith
    apply hN.le.trans
    rw [hxexpand]
    nlinarith [mul_nonneg ha hl, mul_nonneg hb hl]
  · have hceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hxmul : x * Real.log 2 = Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ :=
      div_mul_cancel₀ _ hlog2.ne'
    have hNlog : Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹ < (N : ℝ) * Real.log 2 := by
      have ht := mul_le_mul_of_nonneg_right hceil hlog2.le
      rw [hxmul] at ht
      dsimp [N]
      push_cast
      nlinarith
    calc
      C * (h⁻¹) ^ n < (C + 1) * (h⁻¹) ^ n :=
        mul_lt_mul_of_pos_right (by linarith) (pow_pos hhi n)
      _ = Real.exp (Real.log (C + 1) + (n : ℝ) * Real.log h⁻¹) := by
        rw [Real.exp_add, Real.exp_log (by linarith : 0 < C + 1),
          Real.exp_nat_mul, Real.exp_log hhi]
      _ < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlog
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- Actual annularly projected normalized inputs admit a uniform
logarithmic number of amplitude pieces. -/
theorem periodic_projected_amplitude_count {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
        ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : UnitAddTorus (Fin n) → ℂ,
          Integrable f → eLpNorm f p volume ≤ 1 →
          ∀ x, ‖periodicHalfWave φ h 0 f x‖ < (2 : ℝ) ^ N := by
  obtain ⟨C, hC, hbound⟩ := periodic_coarse_bernstein_normalized hφ hc
  obtain ⟨D, hD, hcount⟩ := exists_logarithmic_amplitude_count n hC.le
  refine ⟨D, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hCN⟩ := hcount h hh hh1
  exact ⟨N, hN, fun p hp f hf hfn x => (hbound h hh hh1 p hp f hf hfn 0 x).trans_lt hCN⟩

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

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
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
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

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ENNReal

theorem lintegral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∫⁻ x in unitCell n, f (torusProjection x) := by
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

noncomputable def torusRepresentative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x).val

theorem measurable_torusRepresentative {n : ℕ} : Measurable (@torusRepresentative n) := by
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).measurable)

theorem torusProjection_representative {n : ℕ} (x : UnitAddTorus (Fin n)) :
    torusProjection (torusRepresentative x) = x := by
  change (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)).symm
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => 0)) x) = x
  exact MeasurableEquiv.symm_apply_apply _ x

/-- Periodization as an actual measurable function on the compact torus. -/
noncomputable def latticePeriodization {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, K (integerVector k + torusRepresentative x)

theorem measurable_latticePeriodization {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) : Measurable (latticePeriodization K) := by
  apply Measurable.tsum
  intro k
  exact hK.comp (measurable_const.add measurable_torusRepresentative)

theorem latticePeriodization_projection {n : ℕ} (K : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    latticePeriodization K (torusProjection x) = ∑' k : Fin n → ℤ, K (integerVector k + x) := by
  obtain ⟨k, hk⟩ := torusProjection_fiber (torusProjection_representative (torusProjection x))
  unfold latticePeriodization
  rw [hk, lattice_sum_periodic]

/-- Periodization does not increase the L1 norm, with normalized torus Haar
measure. This holds for measurable kernels, not merely Schwartz kernels. -/
theorem eLpNorm_latticePeriodization_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) :
    eLpNorm (latticePeriodization K) 1 volume ≤ eLpNorm K 1 volume := by
  rw [eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_one_eq_lintegral_enorm, lintegral_torus_eq_unitCell,
    lintegral_eq_tsum_unitCell]
  simp_rw [latticePeriodization_projection]
  calc
    _ ≤ ∫⁻ x in unitCell n, ∑' k : Fin n → ℤ, ‖K (integerVector k + x)‖ₑ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = _ := by
      rw [lintegral_tsum]
      intro k
      exact (hK.enorm.comp (measurable_const.add measurable_id)).aemeasurable

/-- Uniform L1 control of a Euclidean kernel immediately gives all finite
`Lp` multiplier bounds on the torus. -/
theorem eLpNorm_periodized_convolution_le {n : ℕ} {K : EuclideanSpace ℝ (Fin n) → ℂ}
    (hK : Measurable K) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (complexConvolution (latticePeriodization K) f volume) p volume ≤
      eLpNorm K 1 volume * eLpNorm f p volume :=
  (eLpNorm_complexConvolution_le_of_measurable (measurable_latticePeriodization hK) hf hp hp_top).trans
    (mul_le_mul' (eLpNorm_latticePeriodization_le hK) le_rfl)

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open _root_.MeasureTheory

open scoped ENNReal FourierTransform ContDiff

local instance sectorTorusNegInvariant (n : ℕ) : (volume : Measure (UnitAddTorus (Fin n))).IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin n => (volume : Measure UnitAddCircle))
    (fun _ : Fin n => (volume : Measure UnitAddCircle)) (fun _ => Measure.measurePreserving_neg volume)).map_eq

noncomputable def periodicSchwartzKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  𝓕⁻ (periodicSchwartzSymbol hs hφ hz hh T)

/-- The actual Fourier-series operator is convolution by the periodized
inverse symbol. Physical side-length factors cancel exactly. -/
theorem periodicHalfWave_eq_periodized_convolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) :
    periodicHalfWave φ h T f = complexConvolution
      (latticePeriodization (periodicSchwartzKernel hs hφ hz hh T)) f volume := by
  let K : EuclideanSpace ℝ (Fin n) → ℂ := periodicSchwartzKernel hs hφ hz hh T
  have hk (z : UnitAddTorus (Fin n)) : periodicKernel φ h T z =
      ((100 : ℂ) ^ n)⁻¹ * latticePeriodization K z := by
    obtain ⟨y, rfl⟩ := torusProjection_surjective z
    rw [periodicKernel_eq_inverseSymbol_sum hs hφ hz hh, latticePeriodization_projection,
      tsum_mul_left]
    rfl
  funext x
  rw [periodicHalfWave_eq_kernel_integral hs hh T hf]
  simp_rw [hk, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  change (∫ y, latticePeriodization K (x - y) * f y) =
    ∫ y, latticePeriodization K y * f (x - y)
  simpa only [sub_sub_cancel] using integral_sub_left_eq_self
    (fun y => latticePeriodization K y * f (x - y)) volume x

/-- The unit-torus symbol at zero time is just a positive scalar frequency
rescaling; its inverse Fourier kernel has the original L1 norm. -/
theorem periodicSchwartzSymbol_zero_kernel_norm {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (periodicSchwartzKernel hs hφ hz hh 0) 1 volume =
      eLpNorm (𝓕⁻ φ) 1 volume := by
  let a := h * (2 * Real.pi / 100)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  let A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin n)) (Units.mk0 a ha)
  have he : (periodicSchwartzSymbol hs hφ hz hh 0 : EuclideanSpace ℝ (Fin n) → ℂ) = φ ∘ A := by
    funext ξ
    change waveAmplitude φ h 0 (a • ξ) = φ (a • ξ)
    simp [waveAmplitude]
  have hi : Measurable (𝓕⁻ φ) := by
    have heq : ((𝓕⁻ (hs.toSchwartzMap hφ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
        EuclideanSpace ℝ (Fin n) → ℂ) = 𝓕⁻ φ := by
      rw [SchwartzMap.fourierInv_coe]
      rfl
    rw [← heq]
    exact (𝓕⁻ (hs.toSchwartzMap hφ)).continuous.measurable
  unfold periodicSchwartzKernel
  rw [SchwartzMap.fourierInv_coe, he]
  exact eLpNorm_fourierInv_comp_linearEquiv A φ hi

/-- Uniform in the semiclassical scale, the actual periodic cutoff has
operator norm at most the L1 norm of the unscaled inverse symbol. -/
theorem periodic_cutoff_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (periodicHalfWave φ h 0 f) p volume ≤
      eLpNorm (𝓕⁻ φ) 1 volume * eLpNorm f p volume := by
  rw [periodicHalfWave_eq_periodized_convolution hs hφ hz hh 0 hfi]
  have hb := eLpNorm_periodized_convolution_le
    (periodicSchwartzKernel hs hφ hz hh 0).continuous.measurable hf hp hp_top
  rwa [periodicSchwartzSymbol_zero_kernel_norm hs hφ hz hh] at hb

end OMA.PreprojectionPort

namespace OMA.PreprojectionPort

open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open Set _root_.MeasureTheory

open scoped ENNReal FourierTransform ContDiff

theorem mFourierCoeff_periodic_cutoff {n : ℕ} {ψ : Space n → ℂ}
    (hc : HasCompactSupport ψ) {h : ℝ} (hh : 0 < h)
    (f : UnitAddTorus (Fin n) → ℂ) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k =
      ψ (h • periodicFrequency k) * UnitAddTorus.mFourierCoeff f k := by
  classical
  obtain ⟨s, hs, hoff⟩ := exists_spectral_index_set hc hh
  rw [periodicHalfWave_zero_eq_spectralTorusPolynomial s ψ h hoff]
  unfold spectralTorusPolynomial
  by_cases hk : k ∈ s
  · exact mFourierCoeff_torusIndexedWave_at (fun j : s => j.val)
      Subtype.val_injective _ ⟨k, hk⟩
  · rw [mFourierCoeff_torusIndexedWave_off]
    · simp [hoff k hk]
    · simpa using hk

/-- Inserting a smooth enlarged annular projection is an exact identity
for the actual periodic half-wave. -/
theorem periodicHalfWave_preproject {n : ℕ} {φ ψ : Space n → ℂ}
    (hψ : HasCompactSupport ψ) (hψφ : ∀ ξ ∈ tsupport φ, ψ ξ = 1)
    {h : ℝ} (hh : 0 < h) (t : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  funext x
  change (∑' k, periodicSymbol φ h t k *
      UnitAddTorus.mFourierCoeff (periodicHalfWave ψ h 0 f) k * UnitAddTorus.mFourier k x) =
    ∑' k, periodicSymbol φ h t k * UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x
  apply tsum_congr
  intro k
  rw [mFourierCoeff_periodic_cutoff hψ hh]
  by_cases hφk : φ (h • periodicFrequency k) = 0
  · simp [periodicSymbol, hφk]
  · rw [hψφ _ (subset_tsupport φ hφk), one_mul]

theorem exists_enlarged_annular_projection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ ψ : Space n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      0 ∉ tsupport ψ ∧ ∀ ξ ∈ tsupport φ, ψ ξ = 1 := by
  obtain ⟨ψ, hψ, hcψ, hsψ, heψ⟩ := exists_compact_complex_cutoff hc
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set (Space n))) (by
      intro ξ hξ
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (show ξ ≠ 0 from fun he => hz (he ▸ hξ)))
  refine ⟨ψ, hψ, hcψ, ?_, heψ⟩
  intro h0
  simpa using hsψ h0

theorem inverse_kernel_norm_lt_top {n : ℕ} {ψ : Space n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    eLpNorm (𝓕⁻ ψ) 1 volume < ⊤ := by
  have he : ((𝓕⁻ (hcψ.toSchwartzMap hψ) : SchwartzMap (Space n) ℂ) : Space n → ℂ) =
      𝓕⁻ ψ := by rw [SchwartzMap.fourierInv_coe]; rfl
  rw [← he]
  let g : SchwartzMap (Space n) ℂ := 𝓕⁻ (hcψ.toSchwartzMap hψ)
  have hg : MemLp (g : Space n → ℂ) 1 volume := SchwartzMap.memLp g 1 volume
  exact hg.eLpNorm_lt_top

/-- Fixed enlarged projection with both a uniform `Lᵖ` bound and the
uniform logarithmic amplitude count used in sector assembly. -/
theorem uniform_preprojection {n : ℕ} {φ : Space n → ℂ}
    (hc : HasCompactSupport φ) (hz : 0 ∉ tsupport φ) :
    ∃ (ψ : Space n → ℂ) (B D : ℝ),
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
      (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
          ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ,
            Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
            eLpNorm (periodicHalfWave ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧
            (∀ x, ‖periodicHalfWave ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
            ∀ t, periodicHalfWave φ h t (periodicHalfWave ψ h 0 f) = periodicHalfWave φ h t f := by
  obtain ⟨ψ, hψ, hcψ, hzψ, heψ⟩ := exists_enlarged_annular_projection hc hz
  obtain ⟨D, hD, hcount⟩ := periodic_projected_amplitude_count hψ.continuous hcψ
  let B := (eLpNorm (𝓕⁻ ψ) 1 volume).toReal + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [ENNReal.toReal_nonneg (a := eLpNorm (𝓕⁻ ψ) 1 volume)]
  have hk : eLpNorm (𝓕⁻ ψ) 1 volume ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal (inverse_kernel_norm_lt_top hψ hcψ).ne]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    linarith
  refine ⟨ψ, B, D, hψ, hcψ, hzψ, heψ, hB, hD, ?_⟩
  intro h hh hh1
  obtain ⟨N, hN, hNf⟩ := hcount h hh hh1
  refine ⟨N, hN, ?_⟩
  intro p hp hpt f hf hfi hfn
  refine ⟨?_, hNf p hp f hfi hfn, fun t => periodicHalfWave_preproject hcψ heψ hh t f⟩
  exact (periodic_cutoff_norm_bound hcψ hψ hzψ hh hf hfi hp hpt).trans
    (by simpa only [mul_one] using mul_le_mul' hk hfn)

end OMA.PreprojectionPort

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by

  intro n φ hc hz

  exact OMA.PreprojectionPort.uniform_preprojection hc hz
