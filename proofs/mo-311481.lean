import OMAStatements.S_mo_311481
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Proof of `OMA.S_mo_311481.main` (MathOverflow 311481: Positive splitting of Sobolev convergence).

We construct an explicit `C¹` splitting map `v = (v₁, v₂)` on `[0, ∞)³ \ {0}` with uniformly
bounded partial derivatives (`≤ 49`), extended by `v(0, 0, 0) = (0, 0)`:
  `ψ(a, b, c) = max(c² - a² - b², 0)² / (a² + b² + c²)^{3/2}`,
  `w(a, b, c) = (a + ψ, b + ψ)`,   `v(a, b, c) = c · w / ‖w‖`.
Then `g_k = v₁(g, h, f_k)` and `h_k = v₂(g, h, f_k)` satisfy `g_k, h_k ≥ 0`, `g_k² + h_k² = f_k²`,
and `g_k → g`, `h_k → h` strongly in `H¹(ℝⁿ)`.
-/

open scoped Topology ENNReal
open MeasureTheory Filter Set OMA.S_mo_311481

namespace MO311481

/-! ### Section 1: 1D and `n`-D product mollifier -/

/-- Smooth 1D bump supported in `[-1, 1]`, equal to `1` on `[-1/2, 1/2]`, and even. -/
noncomputable def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * t ^ 2)

lemma bump1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

lemma bump1D_continuous : Continuous bump1D :=
  bump1D_contDiff.continuous

lemma bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  Real.smoothTransition.nonneg _

lemma bump1D_le_one (t : ℝ) : bump1D t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma bump1D_even (t : ℝ) : bump1D (-t) = bump1D t := by
  simp [bump1D]

lemma bump1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : bump1D t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
  linarith

lemma bump1D_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : bump1D t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs t, abs_nonneg t]
  linarith

lemma tsupport_bump1D_subset : tsupport bump1D ⊆ Icc (-1 : ℝ) 1 := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  by_contra h
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  have habs : 1 ≤ |t| := by
    rcases h with h1 | h1
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ht (bump1D_eq_zero_of_one_le_abs habs)

lemma bump1D_hasCompactSupport : HasCompactSupport bump1D :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (subset_closure.trans tsupport_bump1D_subset)

lemma bump1D_integrable : Integrable bump1D (volume : Measure ℝ) :=
  bump1D_continuous.integrable_of_hasCompactSupport bump1D_hasCompactSupport

lemma bump1D_integral_pos : 0 < ∫ t : ℝ, bump1D t := by
  have hind_int : Integrable (Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)))
      (volume : Measure ℝ) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hle : (∫ t : ℝ, Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) t) ≤
      ∫ t : ℝ, bump1D t := by
    refine integral_mono hind_int bump1D_integrable fun t => ?_
    by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem ht]
      have habs : |t| ≤ 1 / 2 := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
      rw [bump1D_eq_one_of_abs_le_half habs]
    · rw [Set.indicator_of_notMem ht]
      exact bump1D_nonneg t
  have hval : ∫ t : ℝ, Set.indicator (Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ => (1 : ℝ)) t = 1 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  linarith

/-- Normalized 1D smooth mollifier kernel. -/
noncomputable def mol1D (t : ℝ) : ℝ :=
  bump1D t / ∫ s : ℝ, bump1D s

lemma mol1D_contDiff : ContDiff ℝ (⊤ : ℕ∞) mol1D :=
  bump1D_contDiff.div_const _

lemma mol1D_continuous : Continuous mol1D :=
  mol1D_contDiff.continuous

lemma mol1D_nonneg (t : ℝ) : 0 ≤ mol1D t :=
  div_nonneg (bump1D_nonneg t) bump1D_integral_pos.le

lemma mol1D_even (t : ℝ) : mol1D (-t) = mol1D t := by
  simp [mol1D, bump1D_even]

lemma mol1D_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : mol1D t = 0 := by
  simp [mol1D, bump1D_eq_zero_of_one_le_abs ht]

lemma mol1D_hasCompactSupport : HasCompactSupport mol1D := by
  have heq : mol1D = fun t => bump1D t * (∫ s : ℝ, bump1D s)⁻¹ := by
    ext t; simp [mol1D, div_eq_mul_inv]
  rw [heq]
  exact bump1D_hasCompactSupport.mul_right

lemma mol1D_integral_eq_one : ∫ t : ℝ, mol1D t = 1 := by
  simp only [mol1D, integral_div]
  exact div_self bump1D_integral_pos.ne'

/-- Product mollifier on `ℝⁿ`: `ρ_ε(x) = ∏_j (1/ε) mol1D (x_j / ε)`. -/
noncomputable def molN (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j : Fin n, (1 / ε) * mol1D (x j / ε)

lemma molN_contDiff (n : ℕ) (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (molN n ε) := by
  unfold molN
  refine contDiff_prod fun j _ => contDiff_const.mul ?_
  exact mol1D_contDiff.comp ((contDiff_apply ℝ ℝ j).div_const ε)

lemma molN_continuous (n : ℕ) (ε : ℝ) : Continuous (molN n ε) :=
  (molN_contDiff n ε).continuous

lemma molN_nonneg (n : ℕ) {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) : 0 ≤ molN n ε x :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (by positivity) (mol1D_nonneg _)

lemma molN_even (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : molN n ε (-x) = molN n ε x := by
  unfold molN
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [neg_div, mol1D_even]

lemma molN_eq_zero_of_coord_ge {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ}
    {j : Fin n} (hj : ε ≤ |x j|) : molN n ε x = 0 := by
  unfold molN
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have h1 : 1 ≤ |x j / ε| := by
    rw [abs_div, abs_of_pos hε, one_le_div hε]
    exact hj
  rw [mol1D_eq_zero_of_one_le_abs h1, mul_zero]

lemma molN_eq_zero_of_norm_ge {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ}
    (hx : ε ≤ ‖x‖) : molN n ε x = 0 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hex : ∃ j : Fin n, ε ≤ |x j| := by
    by_contra h
    push Not at h
    have hlt : ‖x‖ < ε := by
      rw [pi_norm_lt_iff hε]
      intro j
      simpa [Real.norm_eq_abs] using h j
    linarith
  rcases hex with ⟨j, hj⟩
  exact molN_eq_zero_of_coord_ge hε hj

lemma tsupport_molN_subset {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    tsupport (molN n ε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (molN_eq_zero_of_norm_ge hn hε hgt.le)

lemma molN_hasCompactSupport {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (molN n ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    (subset_closure.trans (tsupport_molN_subset hn hε))

lemma molN_integral_eq_one (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin n → ℝ, molN n ε x = 1 := by
  unfold molN
  have hpow := integral_fintype_prod_volume_eq_pow (ι := Fin n) (fun t : ℝ => (1 / ε) * mol1D (t / ε))
  rw [hpow]
  have h1 : ∫ t : ℝ, (1 / ε) * mol1D (t / ε) = 1 := by
    rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hε,
      mol1D_integral_eq_one, mul_one, one_div_mul_cancel hε.ne']
  rw [h1, one_pow]

lemma molN_memLp {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    MemLp (molN n ε) 2 (volume : Measure (Fin n → ℝ)) :=
  (molN_continuous n ε).memLp_of_hasCompactSupport (molN_hasCompactSupport hn hε)

lemma molN_shift_contDiff (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => molN n ε (x - y)) :=
  (molN_contDiff n ε).comp (contDiff_const.sub contDiff_id)

lemma molN_shift_hasCompactSupport {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) :
    HasCompactSupport (fun y => molN n ε (x - y)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hgt
  push Not at hgt
  exact hy (molN_eq_zero_of_norm_ge hn hε hgt.le)

lemma molN_shift_memLp {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (x : Fin n → ℝ) :
    MemLp (fun y => molN n ε (x - y)) 2 (volume : Measure (Fin n → ℝ)) :=
  (molN_shift_contDiff n ε x).continuous.memLp_of_hasCompactSupport
    (molN_shift_hasCompactSupport hn hε x)

/-! ### Section 2: Mollification operator, `L²` contraction, convergence, and weak-deriv identity -/

/-- Mollification `(M_ε u)(x) = ∫ y, u(y) ρ_ε(x - y)`. -/
noncomputable def mollify {n : ℕ} (ε : ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, u y * molN n ε (x - y)

/-- By evenness of `molN` and translation invariance, `M_ε u x = ∫ z, u (x + z) ρ_ε(z)`. -/
lemma mollify_eq_add {n : ℕ} (ε : ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    mollify ε u x = ∫ z : Fin n → ℝ, u (x + z) * molN n ε z := by
  unfold mollify
  have hev : (fun y : Fin n → ℝ => u y * molN n ε (x - y)) =
      fun y => u y * molN n ε (y - x) := by
    ext y
    rw [← molN_even n ε (x - y), neg_sub]
  rw [hev]
  have htr := (integral_add_left_eq_self (fun y => u y * molN n ε (y - x)) x (μ := volume)).symm
  simpa [add_sub_cancel_left] using htr

lemma mollify_congr_ae {n : ℕ} (ε : ℝ) {u v : (Fin n → ℝ) → ℝ}
    (h : u =ᵐ[volume] v) (x : Fin n → ℝ) :
    mollify ε u x = mollify ε v x := by
  unfold mollify
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

lemma mollify_sub {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {u v : (Fin n → ℝ) → ℝ}
    (hu : MemLp u 2 (volume : Measure (Fin n → ℝ)))
    (hv : MemLp v 2 (volume : Measure (Fin n → ℝ))) (x : Fin n → ℝ) :
    mollify ε (fun y => u y - v y) x = mollify ε u x - mollify ε v x := by
  unfold mollify
  have h1 : Integrable (fun y => u y * molN n ε (x - y)) volume :=
    hu.integrable_mul (molN_shift_memLp hn hε x)
  have h2 : Integrable (fun y => v y * molN n ε (x - y)) volume :=
    hv.integrable_mul (molN_shift_memLp hn hε x)
  simp_rw [sub_mul]
  exact integral_sub h1 h2

lemma continuous_mollify {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin n → ℝ))) :
    Continuous (mollify ε u) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨M, hM⟩ := (molN_continuous n ε).bounded_above_of_compact_support
    (molN_hasCompactSupport hn hε)
  have hM_le : ∀ z, molN n ε z ≤ M := fun z => by
    have := hM z
    rwa [Real.norm_eq_abs, abs_of_nonneg (molN_nonneg n hε z)] at this
  let K : Set (Fin n → ℝ) := Metric.closedBall x₀ (1 + ε)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hK_memLp : MemLp (Set.indicator K (fun _ => M)) 2 volume :=
    memLp_indicator_const 2 hK_meas M (Or.inr hK_fin.ne)
  have hbound_int : Integrable (fun y => |u y| * Set.indicator K (fun _ => M) y) volume :=
    hu.norm.integrable_mul hK_memLp
  refine continuousAt_of_dominated (bound := fun y => |u y| * Set.indicator K (fun _ => M) y)
    ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun x => ?_
    exact hu.aestronglyMeasurable.mul (molN_shift_contDiff n ε x).continuous.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molN_nonneg n hε _)]
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact mul_le_mul_of_nonneg_left (hM_le _) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hdist : ε ≤ ‖x - y‖ := by
        have h1 : 1 + ε < dist y x₀ := by simpa [K, Metric.mem_closedBall] using hy
        have h2 : dist x x₀ < 1 := hx
        have h3 : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        rw [dist_comm y x] at h3
        simp only [dist_eq_norm] at h1 h2 h3
        linarith
      rw [molN_eq_zero_of_norm_ge hn hε hdist, mul_zero]
  · refine Eventually.of_forall fun y => ?_
    exact continuousAt_const.mul
      ((molN_continuous n ε).continuousAt.comp (continuousAt_id.sub continuousAt_const))

/-- Pointwise Jensen inequality for mollification: `(M_ε u x)² ≤ ∫ z, (u (x + z))² ρ_ε(z)`. -/
lemma mollify_sq_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin n → ℝ))) (x : Fin n → ℝ) :
    (mollify ε u x) ^ 2 ≤ ∫ z : Fin n → ℝ, (u (x + z)) ^ 2 * molN n ε z := by
  let c : ℝ := mollify ε u x
  have hshift_memLp : MemLp (fun z => u (x + z)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_left volume x)
  have hint_sq : Integrable (fun z => (u (x + z)) ^ 2 * molN n ε z) volume := by
    obtain ⟨M, hM⟩ := (molN_continuous n ε).bounded_above_of_compact_support
      (molN_hasCompactSupport hn hε)
    have hM_le : ∀ z, molN n ε z ≤ M := fun z => by
      have := hM z
      rwa [Real.norm_eq_abs, abs_of_nonneg (molN_nonneg n hε z)] at this
    have hsq : Integrable (fun z => (u (x + z)) ^ 2) volume := by
      simpa [sq, Pi.mul_def] using hshift_memLp.integrable_mul hshift_memLp
    refine Integrable.mono' (hsq.const_mul M)
      ((hshift_memLp.aestronglyMeasurable.pow 2).mul (molN_continuous n ε).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (molN_nonneg n hε z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM_le z) (sq_nonneg _)
  have hint_lin : Integrable (fun z => u (x + z) * molN n ε z) volume :=
    hshift_memLp.integrable_mul (molN_memLp hn hε)
  have hint_mol : Integrable (molN n ε) volume :=
    (molN_continuous n ε).integrable_of_hasCompactSupport (molN_hasCompactSupport hn hε)
  have hnonneg : 0 ≤ ∫ z : Fin n → ℝ, (u (x + z) - c) ^ 2 * molN n ε z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (molN_nonneg n hε z)
  have hexpand : (fun z => (u (x + z) - c) ^ 2 * molN n ε z) =
      fun z => ((u (x + z)) ^ 2 * molN n ε z - 2 * c * (u (x + z) * molN n ε z)) +
        c ^ 2 * molN n ε z := by
    ext z; ring
  have hsub_int : Integrable (fun z => (u (x + z)) ^ 2 * molN n ε z -
      2 * c * (u (x + z) * molN n ε z)) volume :=
    hint_sq.sub (hint_lin.const_mul (2 * c))
  rw [hexpand] at hnonneg
  rw [integral_add hsub_int (hint_mol.const_mul (c ^ 2))] at hnonneg
  rw [integral_sub hint_sq (hint_lin.const_mul (2 * c))] at hnonneg
  rw [integral_const_mul, integral_const_mul, molN_integral_eq_one n hε, ← mollify_eq_add] at hnonneg
  change 0 ≤ (∫ z, (u (x + z)) ^ 2 * molN n ε z) - 2 * c * c + c ^ 2 * 1 at hnonneg
  nlinarith

/-- `M_ε` is a contraction on `L²(ℝⁿ)`. -/
lemma eLpNorm_mollify_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin n → ℝ))) :
    eLpNorm (mollify ε u) 2 (volume : Measure (Fin n → ℝ)) ≤
      eLpNorm u 2 (volume : Measure (Fin n → ℝ)) := by
  let u' : (Fin n → ℝ) → ℝ := hu.aestronglyMeasurable.mk u
  have hu'_eq : u =ᵐ[volume] u' := hu.aestronglyMeasurable.ae_eq_mk
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_memLp : MemLp u' 2 volume := hu.ae_eq hu'_eq
  have hm_eq : mollify ε u = mollify ε u' := funext fun x => mollify_congr_ae ε hu'_eq x
  rw [hm_eq, eLpNorm_congr_ae hu'_eq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hsq_enorm : ∀ r : ℝ, ‖r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
    rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]
  have hstep1 : ∀ x : Fin n → ℝ,
      ‖mollify ε u' x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ z : Fin n → ℝ, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (molN n ε z) := by
    intro x
    have hsq := mollify_sq_le hn hε hu'_memLp x
    rw [hsq_enorm]
    have hshift_memLp : MemLp (fun z => u' (x + z)) 2 volume :=
      hu'_memLp.comp_measurePreserving (measurePreserving_add_left volume x)
    have hint_sq : Integrable (fun z => (u' (x + z)) ^ 2 * molN n ε z) volume := by
      obtain ⟨M, hM⟩ := (molN_continuous n ε).bounded_above_of_compact_support
        (molN_hasCompactSupport hn hε)
      have hM_le : ∀ z, molN n ε z ≤ M := fun z => by
        have := hM z
        rwa [Real.norm_eq_abs, abs_of_nonneg (molN_nonneg n hε z)] at this
      have hsq' : Integrable (fun z => (u' (x + z)) ^ 2) volume := by
        simpa [sq, Pi.mul_def] using hshift_memLp.integrable_mul hshift_memLp
      refine Integrable.mono' (hsq'.const_mul M)
        ((hshift_memLp.aestronglyMeasurable.pow 2).mul (molN_continuous n ε).aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (molN_nonneg n hε z), mul_comm]
      exact mul_le_mul_of_nonneg_right (hM_le z) (sq_nonneg _)
    calc ENNReal.ofReal ((mollify ε u' x) ^ 2)
        ≤ ENNReal.ofReal (∫ z, (u' (x + z)) ^ 2 * molN n ε z) := ENNReal.ofReal_le_ofReal hsq
      _ = ∫⁻ z, ENNReal.ofReal ((u' (x + z)) ^ 2 * molN n ε z) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_sq
            (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (molN_nonneg n hε z))]
      _ = ∫⁻ z, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (molN n ε z) := by
          refine lintegral_congr fun z => ?_
          rw [ENNReal.ofReal_mul (sq_nonneg _), hsq_enorm]
  have hmeas_prod : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      ‖u' (p.1 + p.2)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (molN n ε p.2)) := by
    refine ((hu'_meas.comp (measurable_fst.add measurable_snd)).enorm.pow_const (2 : ℝ)).mul ?_
    exact ENNReal.measurable_ofReal.comp ((molN_continuous n ε).measurable.comp measurable_snd)
  calc ∫⁻ x, ‖mollify ε u' x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x, ∫⁻ z, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (molN n ε z) :=
        lintegral_mono hstep1
    _ = ∫⁻ z, ∫⁻ x, ‖u' (x + z)‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (molN n ε z) :=
        lintegral_lintegral_swap hmeas_prod.aemeasurable
    _ = ∫⁻ z, (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (molN n ε z) := by
        refine lintegral_congr fun z => ?_
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_right_eq_self (fun x => ‖u' x‖ₑ ^ (2 : ℝ)) z
    _ = (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ)) * ∫⁻ z, ENNReal.ofReal (molN n ε z) := by
        have hm : Measurable (fun z => ENNReal.ofReal (molN n ε z)) :=
          ENNReal.measurable_ofReal.comp (molN_continuous n ε).measurable
        exact lintegral_const_mul (∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ)) hm
    _ = ∫⁻ x, ‖u' x‖ₑ ^ (2 : ℝ) := by
        have hint_mol : Integrable (molN n ε) volume :=
          (molN_continuous n ε).integrable_of_hasCompactSupport (molN_hasCompactSupport hn hε)
        rw [← ofReal_integral_eq_lintegral_ofReal hint_mol
          (Eventually.of_forall (molN_nonneg n hε)),
          molN_integral_eq_one n hε, ENNReal.ofReal_one, mul_one]

lemma memLp_mollify {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (volume : Measure (Fin n → ℝ))) :
    MemLp (mollify ε u) 2 (volume : Measure (Fin n → ℝ)) :=
  ⟨(continuous_mollify hn hε hu).aestronglyMeasurable,
    lt_of_le_of_lt (eLpNorm_mollify_le hn hε hu) hu.eLpNorm_lt_top⟩

/-- `M_ε g → g` in `L²` for continuous compactly supported `g`. -/
lemma tendsto_eLpNorm_mollify_of_continuous_hasCompactSupport {n : ℕ} (hn : 1 ≤ n)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Tendsto (fun k : ℕ =>
      eLpNorm (fun x => mollify (1 / (k + 1 : ℝ)) g x - g x) 2 (volume : Measure (Fin n → ℝ)))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨R, hR⟩ := hg_supp.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let K : Set (Fin n → ℝ) := Metric.closedBall 0 (max R 0 + 1)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hC_pos : 0 < (volume K).toReal ^ (1 / 2 : ℝ) + 1 := by positivity
  have hδ' : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * (volume K) ^ (1 / 2 : ℝ) ≤ δ := by
    by_cases htop : δ = ⊤
    · exact ⟨1, zero_lt_one, by simp [htop]⟩
    · have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
      let η : ℝ := δ.toReal / ((volume K).toReal ^ (1 / 2 : ℝ) + 1)
      refine ⟨η, div_pos hδ_pos hC_pos, ?_⟩
      have hVK_eq : (volume K) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((volume K).toReal ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
          ENNReal.ofReal_toReal hK_fin.ne]
      rw [hVK_eq, ← ENNReal.ofReal_mul (div_pos hδ_pos hC_pos).le]
      calc ENNReal.ofReal (η * (volume K).toReal ^ (1 / 2 : ℝ))
          ≤ ENNReal.ofReal δ.toReal := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (volume K).toReal ^ (1 / 2 : ℝ) ≤ (volume K).toReal ^ (1 / 2 : ℝ) + 1 :=
              by linarith
            calc η * (volume K).toReal ^ (1 / 2 : ℝ)
                ≤ η * ((volume K).toReal ^ (1 / 2 : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left hle (div_pos hδ_pos hC_pos).le
              _ = δ.toReal := div_mul_cancel₀ _ hC_pos.ne'
        _ = δ := ENNReal.ofReal_toReal htop
  rcases hδ' with ⟨η, hη, hη_le⟩
  have huc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr, huc_r⟩ := huc η hη
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / r) 1)
  refine ⟨N, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_r : ε < r := by
    have hk1 : (1 / r : ℝ) < (k + 1 : ℝ) := by
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [le_max_left (1 / r) 1]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
    rwa [div_lt_iff₀ hr, mul_comm] at hk1
  have hpw : ∀ x : Fin n → ℝ,
      ‖mollify ε g x - g x‖ ≤ Set.indicator K (fun _ => η) x := by
    intro x
    have hdiff : mollify ε g x - g x = ∫ z, (g (x + z) - g x) * molN n ε z := by
      rw [mollify_eq_add]
      have h1 : Integrable (fun z => g (x + z) * molN n ε z) volume := by
        have hgm : MemLp (fun z => g (x + z)) 2 volume :=
          (hg_cont.memLp_of_hasCompactSupport hg_supp).comp_measurePreserving
            (measurePreserving_add_left volume x)
        exact hgm.integrable_mul (molN_memLp hn hε_pos)
      have h2 : Integrable (fun z => g x * molN n ε z) volume :=
        ((molN_continuous n ε).integrable_of_hasCompactSupport
          (molN_hasCompactSupport hn hε_pos)).const_mul _
      simp_rw [sub_mul]
      rw [integral_sub h1 h2, integral_const_mul, molN_integral_eq_one n hε_pos, mul_one]
    rw [hdiff]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hbd : ∀ z : Fin n → ℝ, ‖(g (x + z) - g x) * molN n ε z‖ ≤ η * molN n ε z := by
        intro z
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molN_nonneg n hε_pos z)]
        by_cases hz : ‖z‖ < ε
        · have hdist : dist (x + z) x < r := by
            rw [dist_eq_norm, add_sub_cancel_left]
            exact hz.trans hε_lt_r
          have hgz : |g (x + z) - g x| ≤ η := by
            simpa [Real.dist_eq] using (huc_r hdist).le
          exact mul_le_mul_of_nonneg_right hgz (molN_nonneg n hε_pos z)
        · push Not at hz
          rw [molN_eq_zero_of_norm_ge hn hε_pos hz, mul_zero, mul_zero]
      calc ‖∫ z, (g (x + z) - g x) * molN n ε z‖
          ≤ ∫ z, ‖(g (x + z) - g x) * molN n ε z‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ z, η * molN n ε z := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (((molN_continuous n ε).integrable_of_hasCompactSupport
                (molN_hasCompactSupport hn hε_pos)).const_mul η)
              (Eventually.of_forall hbd)
        _ = η := by rw [integral_const_mul, molN_integral_eq_one n hε_pos, mul_one]
    · rw [Set.indicator_of_notMem hx]
      have hgt : max R 0 + 1 < ‖x‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      have hε_le_one : ε ≤ 1 := by
        have hk1 : (1 : ℝ) < (k + 1 : ℝ) := by
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [le_max_right (1 / r) 1]
        exact (div_le_one (by positivity)).mpr hk1.le
      have hzero : ∀ z : Fin n → ℝ, (g (x + z) - g x) * molN n ε z = 0 := by
        intro z
        by_cases hz : ‖z‖ < ε
        · have hx0 : g x = 0 := by
            by_contra hne
            have hmem : x ∈ Metric.closedBall 0 R := hR (subset_closure hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            linarith [le_max_left R 0]
          have hxz0 : g (x + z) = 0 := by
            by_contra hne
            have hmem : x + z ∈ Metric.closedBall 0 R := hR (subset_closure hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hmem
            have htri : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by
              calc ‖x‖ = ‖(x + z) + (-z)‖ := by simp
                _ ≤ ‖x + z‖ + ‖-z‖ := norm_add_le _ _
                _ = ‖x + z‖ + ‖z‖ := by rw [norm_neg]
            linarith [le_max_left R 0]
          simp [hx0, hxz0]
        · push Not at hz
          rw [molN_eq_zero_of_norm_ge hn hε_pos hz, mul_zero]
      simp [hzero]
  calc eLpNorm (fun x => mollify ε g x - g x) 2 volume
      ≤ eLpNorm (Set.indicator K (fun _ => η)) 2 volume := eLpNorm_mono_real hpw
    _ = ‖η‖ₑ * (volume K) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        rw [eLpNorm_indicator_const hK_meas (by norm_num) ENNReal.ofNat_ne_top]
    _ = ENNReal.ofReal η * (volume K) ^ (1 / 2 : ℝ) := by
        rw [Real.enorm_eq_ofReal hη.le]; simp
    _ ≤ δ := hη_le

/-- `M_{1/(k+1)} u → u` strongly in `L²(ℝⁿ)` for every `u ∈ L²(ℝⁿ)`. -/
lemma tendsto_eLpNorm_mollify {n : ℕ} (hn : 1 ≤ n) {u : (Fin n → ℝ) → ℝ}
    (hu : MemLp u 2 (volume : Measure (Fin n → ℝ))) :
    Tendsto (fun k : ℕ =>
      eLpNorm (fun x => mollify (1 / (k + 1 : ℝ)) u x - u x) 2 (volume : Measure (Fin n → ℝ)))
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  have hδ3 : δ / 3 ≠ 0 := by
    intro h
    rw [ENNReal.div_eq_zero_iff] at h
    rcases h with h1 | h2
    · exact hδ.ne' h1
    · norm_num at h2
  obtain ⟨g, hg_supp, hug, hg_cont, hg_memLp⟩ :=
    hu.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ3
  have htend := tendsto_eLpNorm_mollify_of_continuous_hasCompactSupport hn hg_cont hg_supp
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨N, hN⟩ := htend (δ / 3) (pos_iff_ne_zero.mpr hδ3)
  refine ⟨N, fun k hk => ?_⟩
  let ε : ℝ := 1 / (k + 1 : ℝ)
  have hε : 0 < ε := by positivity
  have hsplit : (fun x => mollify ε u x - u x) =
      (fun x => mollify ε (fun y => u y - g y) x) +
      ((fun x => mollify ε g x - g x) + (fun x => g x - u x)) := by
    ext x
    simp only [Pi.add_apply, mollify_sub hn hε hu hg_memLp]
    ring
  rw [hsplit]
  have hm1 : AEStronglyMeasurable (fun x => mollify ε (fun y => u y - g y) x) volume :=
    (continuous_mollify hn hε (hu.sub hg_memLp)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => mollify ε g x - g x) volume :=
    (continuous_mollify hn hε hg_memLp).aestronglyMeasurable.sub hg_cont.aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun x => g x - u x) volume :=
    hg_cont.aestronglyMeasurable.sub hu.aestronglyMeasurable
  have hle1 := eLpNorm_add_le hm1 (hm2.add hm3) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hle2 := eLpNorm_add_le hm2 hm3 (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgu : eLpNorm (fun x => g x - u x) 2 volume = eLpNorm (u - g) 2 volume := by
    have : (fun x => g x - u x) = -(u - g) := by ext x; simp
    rw [this, eLpNorm_neg]
  have hmg : eLpNorm (fun x => mollify ε (fun y => u y - g y) x) 2 volume ≤
      eLpNorm (u - g) 2 volume := eLpNorm_mollify_le hn hε (hu.sub hg_memLp)
  have hsum3 : δ / 3 + (δ / 3 + δ / 3) = δ := by
    by_cases htop : δ = ⊤
    · simp [htop, ENNReal.top_div_of_ne_top]
    · calc δ / 3 + (δ / 3 + δ / 3)
          = (δ + (δ + δ)) / 3 := by rw [ENNReal.add_div, ENNReal.add_div]
        _ = δ * 3 / 3 := by
            congr 1
            rw [show (3 : ℝ≥0∞) = 1 + (1 + 1) by norm_num, mul_add, mul_add, mul_one]
        _ = δ := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
  calc eLpNorm _ 2 volume
      ≤ eLpNorm (fun x => mollify ε (fun y => u y - g y) x) 2 volume +
          eLpNorm ((fun x => mollify ε g x - g x) + (fun x => g x - u x)) 2 volume := hle1
    _ ≤ eLpNorm (u - g) 2 volume +
          (eLpNorm (fun x => mollify ε g x - g x) 2 volume +
           eLpNorm (fun x => g x - u x) 2 volume) := add_le_add hmg hle2
    _ = eLpNorm (u - g) 2 volume +
          (eLpNorm (fun x => mollify ε g x - g x) 2 volume + eLpNorm (u - g) 2 volume) := by
        rw [hgu]
    _ ≤ δ / 3 + (δ / 3 + δ / 3) := add_le_add hug (add_le_add (hN k hk) hug)
    _ = δ := hsum3

/-- Fundamental lemma of the calculus of variations in `L²(ℝⁿ)`. -/
lemma ae_eq_zero_of_integral_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) {w : (Fin n → ℝ) → ℝ}
    (hw : MemLp w 2 (volume : Measure (Fin n → ℝ)))
    (hzero : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, w x * φ x = 0) :
    w =ᵐ[volume] 0 := by
  have hm_zero : ∀ (ε : ℝ), 0 < ε → ∀ x, mollify ε w x = 0 := fun ε hε x =>
    hzero (fun y => molN n ε (x - y)) (molN_shift_contDiff n ε x)
      (molN_shift_hasCompactSupport hn hε x)
  have htend := tendsto_eLpNorm_mollify hn hw
  have hconst : (fun k : ℕ =>
      eLpNorm (fun x => mollify (1 / (k + 1 : ℝ)) w x - w x) 2 volume) =
      fun _ => eLpNorm w 2 volume := by
    ext k
    have h1 : (fun x => mollify (1 / (k + 1 : ℝ)) w x - w x) = -w := by
      ext x
      rw [hm_zero (1 / (k + 1 : ℝ)) (by positivity) x, zero_sub]
      rfl
    rw [h1, eLpNorm_neg]
  rw [hconst] at htend
  have heq0 : eLpNorm w 2 volume = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact (eLpNorm_eq_zero_iff hw.aestronglyMeasurable (by norm_num)).mp heq0

/-- Uniqueness of weak partial derivatives. -/
lemma isWeakDeriv_unique {n : ℕ} (hn : 1 ≤ n) {u v₁ v₂ : (Fin n → ℝ) → ℝ} {i : Fin n}
    (h1 : IsWeakDeriv u i v₁) (h2 : IsWeakDeriv u i v₂) :
    v₁ =ᵐ[volume] v₂ := by
  have hdiff : (fun x => v₁ x - v₂ x) =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_mul_eq_zero hn (h1.1.sub h2.1) fun φ hφ_sm hφ_supp => ?_
    have hφ_memLp : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_supp
    have hi1 : Integrable (fun x => v₁ x * φ x) volume := h1.1.integrable_mul hφ_memLp
    have hi2 : Integrable (fun x => v₂ x * φ x) volume := h2.1.integrable_mul hφ_memLp
    simp_rw [sub_mul]
    rw [integral_sub hi1 hi2]
    have e1 := h1.2 φ hφ_sm hφ_supp
    have e2 := h2.2 φ hφ_sm hφ_supp
    linarith
  filter_upwards [hdiff] with x hx
  exact sub_eq_zero.mp hx

/-- 1D coordinate derivative of a mollified Sobolev function: `∂_i (M_ε u) = M_ε (∂_i u)`. -/
lemma hasDerivAt_mollify_update {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {u v : (Fin n → ℝ) → ℝ} {i : Fin n}
    (hu : MemLp u 2 (volume : Measure (Fin n → ℝ)))
    (hv : IsWeakDeriv u i v) (x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => mollify ε u (Function.update x i s))
      (mollify ε v (Function.update x i t)) t := by
  let x₀ : Fin n → ℝ := Function.update x i t
  let g : (Fin n → ℝ) → ℝ := fun z => fderiv ℝ (molN n ε) z (Pi.single i 1)
  have hg_cont : Continuous g :=
    (((molN_contDiff n ε).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hg_zero_of_gt : ∀ z : Fin n → ℝ, ε < ‖z‖ → g z = 0 := by
    intro z hgt
    have hev : molN n ε =ᶠ[𝓝 z] 0 := by
      have hopen : IsOpen (Metric.closedBall (0 : Fin n → ℝ) ε)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hmem : z ∈ (Metric.closedBall (0 : Fin n → ℝ) ε)ᶜ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hgt
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hw' : ε < ‖w‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
      exact molN_eq_zero_of_norm_ge hn hε hw'.le
    have hfd : fderiv ℝ (molN n ε) z = 0 := by
      rw [hev.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    simp [g, hfd]
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε) ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hz (hg_zero_of_gt z hgt)
  obtain ⟨M', hM'⟩ := hg_cont.bounded_above_of_compact_support hg_supp
  have hM'_le : ∀ z, |g z| ≤ M' := fun z => by simpa [Real.norm_eq_abs] using hM' z
  let K : Set (Fin n → ℝ) := Metric.closedBall x₀ (1 + ε)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hK_fin : volume K < ⊤ := measure_closedBall_lt_top
  have hK_memLp : MemLp (Set.indicator K (fun _ => M')) 2 volume :=
    memLp_indicator_const 2 hK_meas M' (Or.inr hK_fin.ne)
  have hbound_int : Integrable (fun y => |u y| * Set.indicator K (fun _ => M') y) volume :=
    hu.norm.integrable_mul hK_memLp
  have hupd_eq : ∀ s : ℝ, Function.update x i s = Function.update x i 0 + s • Pi.single i 1 := by
    intro s
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hdiff_kern : ∀ (y : Fin n → ℝ) (s : ℝ),
      HasDerivAt (fun r => molN n ε (Function.update x i r - y))
        (g (Function.update x i s - y)) s := by
    intro y s
    have hline : HasDerivAt (fun r : ℝ => Function.update x i r - y) (Pi.single i (1 : ℝ)) s := by
      have : (fun r : ℝ => Function.update x i r - y) =
          fun r => (Function.update x i 0 - y) + r • Pi.single i (1 : ℝ) := by
        ext r j; rw [hupd_eq r]; simp [add_sub_right_comm]
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ))).const_add
        (Function.update x i 0 - y)
    have hfd : HasFDerivAt (molN n ε) (fderiv ℝ (molN n ε) (Function.update x i s - y))
        (Function.update x i s - y) :=
      ((molN_contDiff n ε).differentiable (by simp) _).hasFDerivAt
    change HasDerivAt (molN n ε ∘ fun r => Function.update x i r - y)
      (g (Function.update x i s - y)) s
    exact hfd.comp_hasDerivAt s hline
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => u y * molN n ε (Function.update x i s - y))
    (F' := fun s y => u y * g (Function.update x i s - y))
    (bound := fun y => |u y| * Set.indicator K (fun _ => M') y)
    (s := Ioo (t - 1) (t + 1)) (x₀ := t) (μ := volume)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s =>
      hu.aestronglyMeasurable.mul
        (molN_shift_contDiff n ε (Function.update x i s)).continuous.aestronglyMeasurable)
    (hu.integrable_mul (molN_shift_memLp hn hε x₀))
    (hu.aestronglyMeasurable.mul
      (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_left (hM'_le _) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have hdist_sx : ‖Function.update x i s - x₀‖ < 1 := by
          have : Function.update x i s - x₀ = (s - t) • Pi.single i (1 : ℝ) := by
            ext j; by_cases hj : j = i
            · subst hj; simp [x₀]
            · simp [x₀, hj]
          rw [this, norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one]
          rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
        have hdist : ε < ‖Function.update x i s - y‖ := by
          have h1 : 1 + ε < dist y x₀ := by simpa [K, Metric.mem_closedBall] using hy
          have h2 : dist y x₀ ≤ dist y (Function.update x i s) + dist (Function.update x i s) x₀ :=
            dist_triangle _ _ _
          rw [dist_comm y (Function.update x i s)] at h2
          simp only [dist_eq_norm] at h1 h2
          linarith [h1, h2, hdist_sx]
        rw [hg_zero_of_gt _ hdist, abs_zero, mul_zero])
    hbound_int
    (Eventually.of_forall fun y s _ => (hdiff_kern y s).const_mul (u y))
  have hval : (∫ y, u y * g (x₀ - y)) = mollify ε v x₀ := by
    let φ : (Fin n → ℝ) → ℝ := fun y => molN n ε (x₀ - y)
    have hφ_fderiv : ∀ y, fderiv ℝ φ y (Pi.single i 1) = - g (x₀ - y) := by
      intro y
      have h1 : HasFDerivAt (fun y : Fin n → ℝ => x₀ - y)
          (-ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := by
        have := (hasFDerivAt_const (𝕜 := ℝ) x₀ y).sub (hasFDerivAt_id (𝕜 := ℝ) y)
        simpa [Pi.sub_def] using this
      have h2 : HasFDerivAt (molN n ε) (fderiv ℝ (molN n ε) (x₀ - y)) (x₀ - y) :=
        ((molN_contDiff n ε).differentiable (by simp) _).hasFDerivAt
      have hcomp := (h2.comp y h1).fderiv
      change fderiv ℝ (molN n ε ∘ fun y => x₀ - y) y (Pi.single i 1) = - g (x₀ - y)
      rw [hcomp]
      simp [g]
    have hibp := hv.2 φ (molN_shift_contDiff n ε x₀) (molN_shift_hasCompactSupport hn hε x₀)
    have hneg : ∫ y, u y * fderiv ℝ φ y (Pi.single i 1) = - ∫ y, u y * g (x₀ - y) := by
      simp_rw [hφ_fderiv, mul_neg, integral_neg]
    rw [hneg] at hibp
    have : ∫ y, u y * g (x₀ - y) = ∫ y, v y * φ y := by linarith
    exact this
  change HasDerivAt (fun s => ∫ y, u y * molN n ε (Function.update x i s - y))
    (mollify ε v x₀) t
  rw [← hval]
  exact hparam.2

/-! ### Section 3: Reusable fast-subsequence `L²` majorant, Fact A (chain rule), Fact B (Stampacchia) -/

/-- From any finite family of sequences converging in `L²(ℝⁿ)`, extract a common strictly
increasing subsequence that converges pointwise a.e. and admits `L²` dominating functions. -/
lemma exists_subseq_ae_tendsto_dom {n : ℕ} {α : Type*} [Fintype α]
    (f : α → ℕ → (Fin n → ℝ) → ℝ) (f₀ : α → (Fin n → ℝ) → ℝ)
    (hf : ∀ a k, MemLp (f a k) 2 (volume : Measure (Fin n → ℝ)))
    (hf₀ : ∀ a, MemLp (f₀ a) 2 (volume : Measure (Fin n → ℝ)))
    (htend : ∀ a, Tendsto (fun k => eLpNorm (fun x => f a k x - f₀ a x) 2 volume) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (M : α → (Fin n → ℝ) → ℝ),
      StrictMono φ ∧
      (∀ a, MemLp (M a) 2 volume) ∧
      (∀ a, ∀ᵐ x ∂volume, Tendsto (fun j => f a (φ j) x) atTop (𝓝 (f₀ a x))) ∧
      (∀ a, ∀ᵐ x ∂volume, ∀ j, |f a (φ j) x| ≤ M a x) := by
  have hexN : ∀ j : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ a : α,
      eLpNorm (fun x => f a k x - f₀ a x) 2 volume ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.pow_pos (by simp) j
    have hper : ∀ a : α, ∃ Na : ℕ, ∀ k ≥ Na,
        eLpNorm (fun x => f a k x - f₀ a x) 2 volume ≤ (2⁻¹ : ℝ≥0∞) ^ j := fun a =>
      (ENNReal.tendsto_atTop_zero.mp (htend a)) _ hpos
    choose Na hNa using hper
    refine ⟨Finset.univ.sup Na, fun k hk a => hNa a k ?_⟩
    exact le_trans (Finset.le_sup (Finset.mem_univ a)) hk
  choose N hN using hexN
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun j prev => max (prev + 1) (N (j + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    change φ j < max (φ j + 1) (N (j + 1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge : ∀ j, N j ≤ φ j := by
    intro j
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hφ_bound : ∀ a j,
      eLpNorm (fun x => f a (φ j) x - f₀ a x) 2 volume ≤ (2⁻¹ : ℝ≥0∞) ^ j :=
    fun a j => hN j (φ j) (hφ_ge j) a
  let d : α → ℕ → (Fin n → ℝ) → ℝ := fun a j x => f a (φ j) x - f₀ a x
  have hd_memLp : ∀ a j, MemLp (d a j) 2 volume := fun a j => (hf a (φ j)).sub (hf₀ a)
  let A : α → (Fin n → ℝ) → ℝ≥0∞ := fun a x => ∑' j : ℕ, ‖d a j x‖ₑ
  have hA_meas : ∀ a, AEMeasurable (A a) volume := fun a =>
    AEMeasurable.tsum fun j => (hd_memLp a j).aestronglyMeasurable.enorm
  have hA_int_le : ∀ a, ∫⁻ x, (A a x) ^ (2 : ℝ) ≤ 4 := by
    intro a
    let S : ℕ → (Fin n → ℝ) → ℝ≥0∞ := fun m x => ∑ j ∈ Finset.range m, ‖d a j x‖ₑ
    have hS_mono : Monotone fun m => fun x => (S m x) ^ (2 : ℝ) := by
      intro m₁ m₂ hm x
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)
    have hS_sup : ∀ x, (A a x) ^ (2 : ℝ) = ⨆ m : ℕ, (S m x) ^ (2 : ℝ) := by
      intro x
      have h1 : A a x = ⨆ m : ℕ, S m x := ENNReal.tsum_eq_iSup_nat
      rw [h1]
      exact Monotone.map_iSup_of_continuousAt
        (f := fun t : ℝ≥0∞ => t ^ (2 : ℝ))
        (g := fun m => S m x)
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt
        (fun x y hxy => ENNReal.rpow_le_rpow hxy (by positivity))
        (by simp)
    simp_rw [hS_sup]
    have hSm : ∀ m : ℕ, AEMeasurable (fun x => (S m x) ^ (2 : ℝ)) volume := fun m =>
      (Finset.aemeasurable_fun_sum _ fun j _ =>
        (hd_memLp a j).aestronglyMeasurable.enorm).pow_const (2 : ℝ)
    rw [lintegral_iSup' hSm
      (Eventually.of_forall fun x m₁ m₂ hm =>
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hm)) (by positivity))]
    refine iSup_le fun m => ?_
    let SR : (Fin n → ℝ) → ℝ := fun x => ∑ j ∈ Finset.range m, |d a j x|
    have hSR_norm : ∀ x, ‖SR x‖ₑ = S m x := by
      intro x
      rw [Real.enorm_eq_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      simp only [S]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      congr 1; ext j; exact (Real.enorm_eq_ofReal_abs _).symm
    have hSR_eLp : eLpNorm SR 2 volume ≤ 2 := by
      have htri : ∀ k : ℕ, eLpNorm (fun x => ∑ j ∈ Finset.range k, |d a j x|) 2 volume ≤
          ∑ j ∈ Finset.range k, eLpNorm (d a j) 2 volume := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          simp_rw [Finset.sum_range_succ]
          have h1 : AEStronglyMeasurable (fun x => ∑ j ∈ Finset.range k, |d a j x|) volume :=
            (memLp_finsetSum _ fun j _ => (hd_memLp a j).norm).aestronglyMeasurable
          have h2 : AEStronglyMeasurable (fun x => |d a k x|) volume :=
            (hd_memLp a k).norm.aestronglyMeasurable
          calc eLpNorm (fun x => (∑ j ∈ Finset.range k, |d a j x|) + |d a k x|) 2 volume
              ≤ eLpNorm (fun x => ∑ j ∈ Finset.range k, |d a j x|) 2 volume +
                  eLpNorm (fun x => |d a k x|) 2 volume :=
                eLpNorm_add_le h1 h2 (by norm_num)
            _ = eLpNorm (fun x => ∑ j ∈ Finset.range k, |d a j x|) 2 volume +
                  eLpNorm (d a k) 2 volume := by
                congr 1
                have heq : (fun x => |d a k x|) = fun x => ‖d a k x‖ := rfl
                rw [heq, eLpNorm_norm (d a k)]
            _ ≤ (∑ j ∈ Finset.range k, eLpNorm (d a j) 2 volume) + eLpNorm (d a k) 2 volume := by
                gcongr
      calc eLpNorm SR 2 volume
          ≤ ∑ j ∈ Finset.range m, eLpNorm (d a j) 2 volume := htri m
        _ ≤ ∑ j ∈ Finset.range m, (2⁻¹ : ℝ≥0∞) ^ j :=
            Finset.sum_le_sum fun j _ => hφ_bound a j
        _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.sum_le_tsum _
        _ = 2 := by
            rw [ENNReal.tsum_geometric]
            have hhalf_ne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
            have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              have h1 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
                rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
              conv_lhs => rw [h1]
              exact ENNReal.add_sub_cancel_right hhalf_ne
            rw [hsub, inv_inv]
    have hSR_lint : (∫⁻ x, (S m x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ 2 := by
      have hEq : eLpNorm SR 2 volume = (∫⁻ x, (S m x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
        simp only [ENNReal.toReal_ofNat]
        congr 1; exact lintegral_congr fun x => by rw [hSR_norm x]
      rwa [← hEq]
    calc ∫⁻ x, (S m x) ^ (2 : ℝ)
        = ((∫⁻ x, (S m x) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
      _ ≤ (2 : ℝ≥0∞) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hSR_lint (by norm_num)
      _ = 4 := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast]
          norm_num
  let M : α → (Fin n → ℝ) → ℝ := fun a x => |f₀ a x| + (A a x).toReal
  refine ⟨φ, M, hφ_strict, ?_, ?_, ?_⟩
  · intro a
    have hA_memLp : MemLp (fun x => (A a x).toReal) 2 volume := by
      refine ⟨(hA_meas a).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      refine ne_of_lt (lt_of_le_of_lt ?_ (lt_of_le_of_lt (hA_int_le a) (by norm_num : (4 : ℝ≥0∞) < ⊤)))
      refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    exact (hf₀ a).norm.add hA_memLp
  · intro a
    have hfin : ∀ᵐ x ∂volume, A a x ≠ ⊤ := by
      have hlt : ∫⁻ x, (A a x) ^ (2 : ℝ) < ⊤ :=
        lt_of_le_of_lt (hA_int_le a) (by norm_num)
      filter_upwards [ae_lt_top' ((hA_meas a).pow_const (2 : ℝ)) hlt.ne] with x hx
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl ⊤ hx
    filter_upwards [hfin] with x hx
    have hsum : Summable (fun j => |d a j x|) := by
      refine summable_of_sum_le (fun j => abs_nonneg _) (c := (A a x).toReal) fun s => ?_
      have hle_e : ENNReal.ofReal (∑ j ∈ s, |d a j x|) ≤ A a x := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
        calc ∑ j ∈ s, ENNReal.ofReal |d a j x|
            = ∑ j ∈ s, ‖d a j x‖ₑ := Finset.sum_congr rfl fun j _ => (Real.enorm_eq_ofReal_abs _).symm
          _ ≤ ∑' j : ℕ, ‖d a j x‖ₑ := ENNReal.sum_le_tsum s
      have := ENNReal.toReal_mono hx hle_e
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    have hd0 : Tendsto (fun j => |d a j x|) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have hd0' : Tendsto (fun j => d a j x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hd0)
    have hrew : (fun j => f a (φ j) x) = fun j => d a j x + f₀ a x := by
      ext j; simp [d]
    rw [hrew]
    simpa using hd0'.add_const (f₀ a x)
  · intro a
    have hfin : ∀ᵐ x ∂volume, A a x ≠ ⊤ := by
      have hlt : ∫⁻ x, (A a x) ^ (2 : ℝ) < ⊤ :=
        lt_of_le_of_lt (hA_int_le a) (by norm_num)
      filter_upwards [ae_lt_top' ((hA_meas a).pow_const (2 : ℝ)) hlt.ne] with x hx
      intro htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hx
      exact lt_irrefl ⊤ hx
    filter_upwards [hfin] with x hx j
    have hle_e : ‖d a j x‖ₑ ≤ A a x := ENNReal.le_tsum j
    have hle_r : |d a j x| ≤ (A a x).toReal := by
      have := ENNReal.toReal_mono hx hle_e
      simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using this
    have htri : |f a (φ j) x| ≤ |f₀ a x| + |d a j x| := by
      calc |f a (φ j) x| = |f₀ a x + d a j x| := by simp [d]
        _ ≤ |f₀ a x| + |d a j x| := abs_add_le _ _
    linarith

/-- Linear growth bound from uniform coordinate partial derivative bounds on `ℝ³`. -/
lemma abs_sub_le_of_partial_le {F : (Fin 3 → ℝ) → ℝ} {L : ℝ}
    (hF : ContDiff ℝ 1 F)
    (hbd : ∀ p : Fin 3 → ℝ, ∀ r : Fin 3, |fderiv ℝ F p (Pi.single r 1)| ≤ L)
    (p q : Fin 3 → ℝ) :
    |F p - F q| ≤ L * (|p 0 - q 0| + |p 1 - q 1| + |p 2 - q 2|) := by
  have h1d : ∀ (x : Fin 3 → ℝ) (r : Fin 3) (a b : ℝ),
      |F (Function.update x r a) - F (Function.update x r b)| ≤ L * |a - b| := by
    intro x r a b
    let g : ℝ → ℝ := fun t => F (Function.update x r t)
    have hg_diff : ∀ t : ℝ, HasDerivAt g (fderiv ℝ F (Function.update x r t) (Pi.single r 1)) t := by
      intro t
      have hline : HasDerivAt (fun s : ℝ => Function.update x r s)
          (Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ)) t := by
        have : (fun s : ℝ => Function.update x r s) =
            fun s => Function.update x r 0 + s • Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ) := by
          ext s j; by_cases hj : j = r <;> simp [hj]
        rw [this]
        simpa using ((hasDerivAt_id t).smul_const
          (Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ))).const_add (Function.update x r 0)
      exact ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => fderiv ℝ F (Function.update x r t) (Pi.single r 1))
      (s := Set.univ) (C := L)
      (fun t _ => (hg_diff t).hasDerivWithinAt)
      (fun t _ => by simpa [Real.norm_eq_abs] using hbd _ r)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [g, Real.norm_eq_abs] using hmv
  let p1 : Fin 3 → ℝ := Function.update p 0 (q 0)
  let p2 : Fin 3 → ℝ := Function.update p1 1 (q 1)
  have hp0 : Function.update p 0 (p 0) = p := Function.update_eq_self 0 p
  have hp1 : Function.update p1 1 (p 1) = p1 := by
    have : p1 1 = p 1 := by simp [p1]
    rw [← this, Function.update_eq_self]
  have hp2 : Function.update p2 2 (p 2) = p2 := by
    have : p2 2 = p 2 := by simp [p2, p1]
    rw [← this, Function.update_eq_self]
  have hq : Function.update p2 2 (q 2) = q := by
    ext r; fin_cases r <;> simp [p2, p1]
  have s0 : |F p - F p1| ≤ L * |p 0 - q 0| := by
    simpa [hp0, p1] using h1d p 0 (p 0) (q 0)
  have s1 : |F p1 - F p2| ≤ L * |p 1 - q 1| := by
    simpa [hp1, p2] using h1d p1 1 (p 1) (q 1)
  have s2 : |F p2 - F q| ≤ L * |p 2 - q 2| := by
    simpa [hp2, hq] using h1d p2 2 (p 2) (q 2)
  have htri : |F p - F q| ≤ |F p - F p1| + |F p1 - F p2| + |F p2 - F q| := by
    have h1 : F p - F q = (F p - F p1) + ((F p1 - F p2) + (F p2 - F q)) := by ring
    rw [h1]
    linarith [abs_add_le (F p - F p1) ((F p1 - F p2) + (F p2 - F q)),
      abs_add_le (F p1 - F p2) (F p2 - F q)]
  linarith

/-- Integration by parts for `F(M_ε u_0, M_ε u_1, M_ε u_2)` against `φ ∈ C_c^∞(ℝ^{m+1})`. -/
lemma integral_comp_mollify_ibp {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {F : (Fin 3 → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    {u v : Fin 3 → (Fin (m + 1) → ℝ) → ℝ} {i : Fin (m + 1)}
    (hu : ∀ r, MemLp (u r) 2 (volume : Measure (Fin (m + 1) → ℝ)))
    (hv : ∀ r, IsWeakDeriv (u r) i (v r))
    {φ : (Fin (m + 1) → ℝ) → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ x, F (fun r => mollify ε (u r) x) * fderiv ℝ φ x (Pi.single i 1) =
      - ∫ x, (∑ r : Fin 3,
        fderiv ℝ F (fun s => mollify ε (u s) x) (Pi.single r 1) * mollify ε (v r) x) * φ x := by
  have hn : 1 ≤ m + 1 := Nat.succ_pos m
  let U : (Fin (m + 1) → ℝ) → (Fin 3 → ℝ) := fun x r => mollify ε (u r) x
  let V : (Fin (m + 1) → ℝ) → (Fin 3 → ℝ) := fun x r => mollify ε (v r) x
  have hU_cont : Continuous U := continuous_pi fun r => continuous_mollify hn hε (hu r)
  have hV_cont : Continuous V := continuous_pi fun r => continuous_mollify hn hε (hv r).1
  let dφ : (Fin (m + 1) → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hdφ_cont : Continuous dφ :=
    ((hφ_sm.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hdφ_supp : HasCompactSupport dφ := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne; exact hy (subset_closure hne)
    have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [dφ, hfd])
  let G : (Fin (m + 1) → ℝ) → ℝ := fun x =>
    F (U x) * dφ x + (∑ r : Fin 3, fderiv ℝ F (U x) (Pi.single r 1) * V x r) * φ x
  have hF1_cont : Continuous (fun x => F (U x) * dφ x) :=
    (hF.continuous.comp hU_cont).mul hdφ_cont
  have hF2_cont : Continuous (fun x =>
      (∑ r : Fin 3, fderiv ℝ F (U x) (Pi.single r 1) * V x r) * φ x) := by
    refine Continuous.mul ?_ hφ_sm.continuous
    refine continuous_finsetSum _ fun r _ => ?_
    exact (((hF.continuous_fderiv (by simp)).comp hU_cont).clm_apply continuous_const).mul
      ((continuous_apply r).comp hV_cont)
  have hF1_int : Integrable (fun x => F (U x) * dφ x) volume :=
    hF1_cont.integrable_of_hasCompactSupport (hdφ_supp.mul_left)
  have hF2_int : Integrable (fun x =>
      (∑ r : Fin 3, fderiv ℝ F (U x) (Pi.single r 1) * V x r) * φ x) volume :=
    hF2_cont.integrable_of_hasCompactSupport (hφ_supp.mul_left)
  suffices hG : ∫ x, G x = 0 by
    have hadd : ∫ x, G x = (∫ x, F (U x) * dφ x) +
        ∫ x, (∑ r : Fin 3, fderiv ℝ F (U x) (Pi.single r 1) * V x r) * φ x :=
      integral_add hF1_int hF2_int
    linarith
  have hG_int : Integrable G volume := hF1_int.add hF2_int
  let ins : ℝ → (Fin m → ℝ) → (Fin (m + 1) → ℝ) := fun t y => i.insertNth (α := fun _ => ℝ) t y
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
  rw [← hmp.integral_comp']
  have hG_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => G (ins p.1 p.2))
      (volume.prod volume) := by
    have h1 := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurableEmbedding).mpr hG_int
    simpa [Measure.volume_eq_prod, Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, ins] using h1
  have hG_eq : (∫ p : ℝ × (Fin m → ℝ),
      G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm p)) =
      ∫ p : ℝ × (Fin m → ℝ), G (ins p.1 p.2) ∂(volume.prod volume) := by
    simp [Measure.volume_eq_prod, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, ins]
  rw [hG_eq, integral_prod_symm _ hG_prod_int]
  obtain ⟨R, hR⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : Fin (m + 1) → ℝ)
  let R' : ℝ := max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  let H : ℝ → ℝ := fun t => F (U (ins t x')) * φ (ins t x')
  have hins_upd : ∀ (s t : ℝ), Function.update (ins t x') i s = ins s x' := by
    intro s t
    ext j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [ins]
    · intro k; simp [ins, Fin.succAbove_ne]
  have hins_line : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ins s x') (Pi.single i (1 : ℝ)) t := by
    intro t
    have heq : (fun s : ℝ => ins s x') = fun s => ins 0 x' + s • Pi.single i (1 : ℝ) := by
      ext s j
      refine Fin.succAboveCases i ?_ ?_ j
      · simp [ins]
      · intro k; simp [ins, Fin.succAbove_ne]
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (ins 0 x')
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (G (ins t x')) t := by
    intro t
    have hU_deriv : HasDerivAt (fun s => U (ins s x')) (V (ins t x')) t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hpi : HasFDerivAt (fun s r => U (ins s x') r)
          (ContinuousLinearMap.pi fun r => ContinuousLinearMap.toSpanSingleton ℝ (V (ins t x') r)) t := by
        rw [hasFDerivAt_pi]
        intro r
        have h1 := hasDerivAt_mollify_update hn hε (hu r) (hv r) (ins t x') t
        have h2 : HasDerivAt (fun s => U (ins s x') r) (V (ins t x') r) t := by
          simpa [U, V, hins_upd] using h1
        exact h2.hasFDerivAt
      have heq_clm : ContinuousLinearMap.pi (fun r => ContinuousLinearMap.toSpanSingleton ℝ (V (ins t x') r)) =
          ContinuousLinearMap.toSpanSingleton ℝ (V (ins t x')) := by
        ext s; simp
      simpa [heq_clm] using hpi
    have hFU_deriv : HasDerivAt (fun s => F (U (ins s x')))
        (∑ r : Fin 3, fderiv ℝ F (U (ins t x')) (Pi.single r 1) * V (ins t x') r) t := by
      have hcomp := ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hU_deriv
      have hsum_v : fderiv ℝ F (U (ins t x')) (V (ins t x')) =
          ∑ r : Fin 3, fderiv ℝ F (U (ins t x')) (Pi.single r 1) * V (ins t x') r := by
        have hvec : V (ins t x') =
            ∑ r : Fin 3, V (ins t x') r • Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ) := by
          ext r; simp [Pi.single_apply]
        conv_lhs => rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      rw [hsum_v] at hcomp
      exact hcomp
    have hφ_deriv : HasDerivAt (fun s => φ (ins s x')) (dφ (ins t x')) t :=
      ((hφ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hins_line t)
    have hmul := hFU_deriv.mul hφ_deriv
    have hG_eq' : (∑ r : Fin 3, fderiv ℝ F (U (ins t x')) (Pi.single r 1) * V (ins t x') r) *
        φ (ins t x') + F (U (ins t x')) * dφ (ins t x') = G (ins t x') := by
      simp only [G]; ring
    rw [hG_eq'] at hmul
    exact hmul
  have hvanish : ∀ t : ℝ, R' ≤ |t| → φ (ins t x') = 0 ∧ dφ (ins t x') = 0 := by
    intro t ht
    have hnorm : R < ‖ins t x'‖ := by
      have h1 : |t| ≤ ‖ins t x'‖ := by
        have := norm_le_pi_norm (ins t x') i
        simpa [ins, Real.norm_eq_abs] using this
      linarith [le_max_left R 0]
    have hnot : ins t x' ∉ tsupport φ := by
      intro hmem
      have := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have hφ0 : φ (ins t x') = 0 := by
      by_contra hne; exact hnot (subset_closure hne)
    have hdφ0 : dφ (ins t x') = 0 := by
      have hev : φ =ᶠ[𝓝 (ins t x')] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        by_contra hne; exact hy (subset_closure hne)
      have hfd : fderiv ℝ φ (ins t x') = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      simp [dφ, hfd]
    exact ⟨hφ0, hdφ0⟩
  have hG_zero_out : ∀ t : ℝ, t ∉ Ioc (-R') R' → G (ins t x') = 0 := by
    intro t ht
    rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    have habs : R' ≤ |t| := by
      rcases ht with h1 | h1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := hvanish t habs
    simp [G, h1, h2]
  have hG_cont_t : Continuous (fun t => G (ins t x')) := by
    have hins_cont : Continuous (fun t : ℝ => ins t x') := by
      have : (fun t : ℝ => ins t x') = fun t => ins 0 x' + t • Pi.single i (1 : ℝ) := by
        ext t j
        refine Fin.succAboveCases i ?_ ?_ j <;> simp [ins, Fin.succAbove_ne]
      rw [this]
      exact continuous_const.add (continuous_id.smul continuous_const)
    exact (hF1_cont.add hF2_cont).comp hins_cont
  have hEqInt : (∫ t : ℝ, G (ins t x')) = ∫ t in (-R')..R', G (ins t x') := by
    rw [intervalIntegral.integral_of_le (by linarith : -R' ≤ R')]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hG_zero_out
  rw [hEqInt, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hH_deriv t)
    (hG_cont_t.intervalIntegrable _ _)]
  have hR1 : φ (ins R' x') = 0 := (hvanish R' (by rw [abs_of_pos hR'_pos])).1
  have hR2 : φ (ins (-R') x') = 0 := (hvanish (-R') (by rw [abs_neg, abs_of_pos hR'_pos])).1
  simp [H, hR1, hR2]

/-- Fact A: `C¹` bounded-gradient chain rule in `H¹(ℝⁿ)`. -/
lemma isWeakDeriv_comp_contDiff {n : ℕ} (hn : 1 ≤ n)
    {F : (Fin 3 → ℝ) → ℝ} {L : ℝ} (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0) (hL : 0 ≤ L)
    (hbd : ∀ p : Fin 3 → ℝ, ∀ r : Fin 3, |fderiv ℝ F p (Pi.single r 1)| ≤ L)
    {u v : Fin 3 → (Fin n → ℝ) → ℝ} {i : Fin n}
    (hu : ∀ r, MemLp (u r) 2 (volume : Measure (Fin n → ℝ)))
    (hv : ∀ r, IsWeakDeriv (u r) i (v r)) :
    MemLp (fun x => F (fun r => u r x)) 2 volume ∧
    IsWeakDeriv (fun x => F (fun r => u r x)) i
      (fun x => ∑ r : Fin 3, fderiv ℝ F (fun s => u s x) (Pi.single r 1) * v r x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hF_lin : ∀ p : Fin 3 → ℝ, |F p| ≤ L * (|p 0| + |p 1| + |p 2|) := by
    intro p
    simpa [hF0] using abs_sub_le_of_partial_le hF hbd p 0
  have hu_meas : AEStronglyMeasurable (fun x => fun r : Fin 3 => u r x) volume :=
    (aemeasurable_pi_lambda _ fun r => (hu r).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hFu_memLp : MemLp (fun x => F (fun r => u r x)) 2 volume := by
    have hdom : MemLp (fun x => L * (|u 0 x| + |u 1 x| + |u 2 x|)) 2 volume :=
      (((hu 0).norm.add (hu 1).norm).add (hu 2).norm).const_mul L
    refine hdom.mono' (hF.continuous.comp_aestronglyMeasurable hu_meas)
      (Eventually.of_forall fun x => ?_)
    simpa [Real.norm_eq_abs] using hF_lin (fun r => u r x)
  have hW_memLp : MemLp (fun x =>
      ∑ r : Fin 3, fderiv ℝ F (fun s => u s x) (Pi.single r 1) * v r x) 2 volume := by
    refine memLp_finsetSum _ fun r _ => ?_
    have hdom : MemLp (fun x => L * |v r x|) 2 volume := (hv r).1.norm.const_mul L
    have hcont : Continuous (fun p : Fin 3 → ℝ => fderiv ℝ F p (Pi.single r 1)) :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    refine hdom.mono' ((hcont.comp_aestronglyMeasurable hu_meas).mul (hv r).1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbd _ r) (abs_nonneg _)
  refine ⟨hFu_memLp, hW_memLp, fun φ hφ_sm hφ_supp => ?_⟩
  let fam : Fin 3 ⊕ Fin 3 → (Fin (m + 1) → ℝ) → ℝ := Sum.elim u v
  have hfam : ∀ a, MemLp (fam a) 2 volume := fun a => by
    cases a with
    | inl r => exact hu r
    | inr r => exact (hv r).1
  obtain ⟨ψ, M, _, hM_memLp, hM_tend, hM_dom⟩ :=
    exists_subseq_ae_tendsto_dom
      (fun a k => mollify (1 / (k + 1 : ℝ)) (fam a))
      fam
      (fun a k => memLp_mollify hn (by positivity) (hfam a))
      hfam
      (fun a => tendsto_eLpNorm_mollify hn (hfam a))
  let dφ : (Fin (m + 1) → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hdφ_cont : Continuous dφ := (hφ_sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne; exact hy (subset_closure hne)
    have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [dφ, hfd])
  have hφ_memLp : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_supp
  have hdφ_memLp : MemLp dφ 2 volume := hdφ_cont.memLp_of_hasCompactSupport hdφ_supp
  have hLHS : Tendsto (fun j : ℕ =>
      ∫ x, F (fun r => mollify (1 / (ψ j + 1 : ℝ)) (u r) x) * dφ x)
      atTop (𝓝 (∫ x, F (fun r => u r x) * dφ x)) := by
    let bound : (Fin (m + 1) → ℝ) → ℝ := fun x =>
      L * (M (Sum.inl 0) x + M (Sum.inl 1) x + M (Sum.inl 2) x) * |dφ x|
    have hbound_int : Integrable bound volume :=
      ((((hM_memLp (Sum.inl 0)).add (hM_memLp (Sum.inl 1))).add
        (hM_memLp (Sum.inl 2))).const_mul L).integrable_mul hdφ_memLp.norm
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro j
      exact (hF.continuous.comp (continuous_pi fun r =>
        continuous_mollify hn (by positivity) (hu r))).aestronglyMeasurable.mul
        hdφ_cont.aestronglyMeasurable
    · intro j
      filter_upwards [hM_dom (Sum.inl 0), hM_dom (Sum.inl 1), hM_dom (Sum.inl 2)] with x h0 h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h0' : |mollify (1 / (ψ j + 1 : ℝ)) (u 0) x| ≤ M (Sum.inl 0) x := h0 j
      have h1' : |mollify (1 / (ψ j + 1 : ℝ)) (u 1) x| ≤ M (Sum.inl 1) x := h1 j
      have h2' : |mollify (1 / (ψ j + 1 : ℝ)) (u 2) x| ≤ M (Sum.inl 2) x := h2 j
      calc |F (fun r => mollify (1 / (ψ j + 1 : ℝ)) (u r) x)|
          ≤ L * (|mollify (1 / (ψ j + 1 : ℝ)) (u 0) x| +
                 |mollify (1 / (ψ j + 1 : ℝ)) (u 1) x| +
                 |mollify (1 / (ψ j + 1 : ℝ)) (u 2) x|) := hF_lin _
        _ ≤ L * (M (Sum.inl 0) x + M (Sum.inl 1) x + M (Sum.inl 2) x) :=
            mul_le_mul_of_nonneg_left (by linarith) hL
    · filter_upwards [hM_tend (Sum.inl 0), hM_tend (Sum.inl 1), hM_tend (Sum.inl 2)] with x h0 h1 h2
      have hpi : Tendsto (fun j => fun r : Fin 3 => mollify (1 / (ψ j + 1 : ℝ)) (u r) x)
          atTop (𝓝 (fun r : Fin 3 => u r x)) := by
        rw [tendsto_pi_nhds]
        intro r; fin_cases r
        · exact h0
        · exact h1
        · exact h2
      exact (hF.continuous.continuousAt.tendsto.comp hpi).mul_const (dφ x)
  have hRHS : Tendsto (fun j : ℕ =>
      ∫ x, (∑ r : Fin 3,
        fderiv ℝ F (fun s => mollify (1 / (ψ j + 1 : ℝ)) (u s) x) (Pi.single r 1) *
          mollify (1 / (ψ j + 1 : ℝ)) (v r) x) * φ x)
      atTop (𝓝 (∫ x, (∑ r : Fin 3,
        fderiv ℝ F (fun s => u s x) (Pi.single r 1) * v r x) * φ x)) := by
    let bound : (Fin (m + 1) → ℝ) → ℝ := fun x =>
      (∑ r : Fin 3, L * M (Sum.inr r) x) * |φ x|
    have hbound_int : Integrable bound volume :=
      (memLp_finsetSum _ fun r _ => (hM_memLp (Sum.inr r)).const_mul L).integrable_mul
        hφ_memLp.norm
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro j
      have hU_cont : Continuous (fun x => fun s : Fin 3 =>
          mollify (1 / (ψ j + 1 : ℝ)) (u s) x) :=
        continuous_pi fun s => continuous_mollify hn (by positivity) (hu s)
      refine (Continuous.mul ?_ hφ_sm.continuous).aestronglyMeasurable
      refine continuous_finsetSum _ fun r _ => ?_
      exact (((hF.continuous_fderiv (by simp)).comp hU_cont).clm_apply continuous_const).mul
        (continuous_mollify hn (by positivity) (hv r).1)
    · intro j
      filter_upwards [hM_dom (Sum.inr 0), hM_dom (Sum.inr 1), hM_dom (Sum.inr 2)] with x h0 h1 h2
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |∑ r : Fin 3, fderiv ℝ F _ (Pi.single r 1) * mollify (1 / (ψ j + 1 : ℝ)) (v r) x|
          ≤ ∑ r : Fin 3, |fderiv ℝ F _ (Pi.single r 1) * mollify (1 / (ψ j + 1 : ℝ)) (v r) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin 3, L * M (Sum.inr r) x := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul]
            refine mul_le_mul (hbd _ r) ?_ (abs_nonneg _) hL
            fin_cases r
            · exact h0 j
            · exact h1 j
            · exact h2 j
    · filter_upwards [hM_tend (Sum.inl 0), hM_tend (Sum.inl 1), hM_tend (Sum.inl 2),
        hM_tend (Sum.inr 0), hM_tend (Sum.inr 1), hM_tend (Sum.inr 2)] with x hu0 hu1 hu2 hv0 hv1 hv2
      have hpi : Tendsto (fun j => fun s : Fin 3 => mollify (1 / (ψ j + 1 : ℝ)) (u s) x)
          atTop (𝓝 (fun s : Fin 3 => u s x)) := by
        rw [tendsto_pi_nhds]; intro s; fin_cases s <;> assumption
      refine Tendsto.mul_const (φ x) (tendsto_finsetSum _ fun r _ => ?_)
      have hfd_cont : Continuous (fun p : Fin 3 → ℝ => fderiv ℝ F p (Pi.single r 1)) :=
        (hF.continuous_fderiv (by simp)).clm_apply continuous_const
      have hfd_t : Tendsto (fun j => fderiv ℝ F
          (fun s => mollify (1 / (ψ j + 1 : ℝ)) (u s) x) (Pi.single r 1))
          atTop (𝓝 (fderiv ℝ F (fun s => u s x) (Pi.single r 1))) :=
        hfd_cont.continuousAt.tendsto.comp hpi
      refine hfd_t.mul ?_
      fin_cases r <;> assumption
  have hEq : ∀ j,
      (∫ x, F (fun r => mollify (1 / (ψ j + 1 : ℝ)) (u r) x) * dφ x) =
      - ∫ x, (∑ r : Fin 3,
        fderiv ℝ F (fun s => mollify (1 / (ψ j + 1 : ℝ)) (u s) x) (Pi.single r 1) *
          mollify (1 / (ψ j + 1 : ℝ)) (v r) x) * φ x :=
    fun j => integral_comp_mollify_ibp (by positivity) hF hu hv hφ_sm hφ_supp
  exact tendsto_nhds_unique hLHS (by simpa only [hEq] using hRHS.neg)

/-- Fact B: Stampacchia vanishing for non-negative `H¹(ℝⁿ)` functions (`∂_i u = 0` a.e. on `{u = 0}`). -/
lemma stampacchia_zero_of_nonneg {n : ℕ} (hn : 1 ≤ n)
    {u v : (Fin n → ℝ) → ℝ} {i : Fin n}
    (hu : MemLp u 2 (volume : Measure (Fin n → ℝ)))
    (hv : IsWeakDeriv u i v) (hu_nn : ∀ x, 0 ≤ u x) :
    ∀ᵐ x ∂volume, u x = 0 → v x = 0 := by
  have hratio_meas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2)) volume := by
    intro k
    let η : ℝ := 1 / (k + 1 : ℝ)
    have hcont : Continuous (fun t : ℝ => t / Real.sqrt (t ^ 2 + η ^ 2)) :=
      continuous_id.div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
        (fun t => (Real.sqrt_pos.mpr (by positivity)).ne')
    exact hcont.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hmeas_ind : MemLp (fun x => if u x = 0 then 0 else v x) 2 volume := by
    have hlim_m : AEStronglyMeasurable (fun x => if u x = 0 then 0 else v x) volume := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun k : ℕ => fun x => u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) * v x)
        (fun k => (hratio_meas k).mul hv.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      by_cases hx : u x = 0
      · simp [hx]
      · rw [if_neg hx]
        have hupos : 0 < u x := lt_of_le_of_ne (hu_nn x) (Ne.symm hx)
        have hη0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hden : Tendsto (fun k : ℕ => Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
            atTop (𝓝 (u x)) := by
          have h1 : Tendsto (fun k : ℕ => (u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) atTop
              (𝓝 ((u x) ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hη0.pow 2)
          simpa [Real.sqrt_sq (hu_nn x)] using h1.sqrt
        have hrat : Tendsto (fun k : ℕ => u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
            atTop (𝓝 1) := by
          have h1 := (tendsto_const_nhds (x := u x)).div hden hupos.ne'
          simpa [Pi.div_def, div_self hupos.ne'] using h1
        simpa using hrat.mul_const (v x)
    exact hv.1.norm.mono' hlim_m (Eventually.of_forall fun x => by split_ifs <;> simp)
  have haux : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, (v x - (if u x = 0 then 0 else v x)) * φ x = 0 := by
    intro φ hφ_sm hφ_supp
    let dφ : (Fin n → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single i 1)
    have hdφ_cont : Continuous dφ := (hφ_sm.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_supp : HasCompactSupport dφ := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
      intro x hx
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        by_contra hne; exact hy (subset_closure hne)
      have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
      exact hx (by simp [dφ, hfd])
    have hφ_memLp : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_supp
    have hdφ_memLp : MemLp dφ 2 volume := hdφ_cont.memLp_of_hasCompactSupport hdφ_supp
    let Fη : ℝ → (Fin 3 → ℝ) → ℝ := fun η p => Real.sqrt ((p 0) ^ 2 + η ^ 2) - η
    have hFη_diff : ∀ {η : ℝ}, 0 < η → ContDiff ℝ 1 (Fη η) := by
      intro η hη
      have hpos : ∀ p : Fin 3 → ℝ, (p 0) ^ 2 + η ^ 2 ≠ 0 := fun p => by positivity
      exact (((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add contDiff_const).sqrt hpos |>.sub contDiff_const
    have hFη_partial : ∀ {η : ℝ}, 0 < η → ∀ (p : Fin 3 → ℝ) (r : Fin 3),
        fderiv ℝ (Fη η) p (Pi.single r 1) =
          if r = 0 then p 0 / Real.sqrt ((p 0) ^ 2 + η ^ 2) else 0 := by
      intro η hη p r
      have hline : HasDerivAt (fun t : ℝ => Fη η (p + t • Pi.single r (1 : ℝ)))
          (fderiv ℝ (Fη η) p (Pi.single r (1 : ℝ))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => p + t • Pi.single r (1 : ℝ)) (Pi.single r (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single r (1 : ℝ))).const_add p
        have h2 := ((hFη_diff hη).differentiable (by simp) p).hasFDerivAt
        exact h2.comp_hasDerivAt_of_eq 0 h1 (by simp)
      by_cases hr : r = 0
      · subst hr
        have h2 : HasDerivAt (fun t : ℝ => Fη η (p + t • Pi.single (0 : Fin 3) (1 : ℝ)))
            (p 0 / Real.sqrt ((p 0) ^ 2 + η ^ 2)) 0 := by
          have heq : (fun t : ℝ => Fη η (p + t • Pi.single (0 : Fin 3) (1 : ℝ))) =
              fun t => Real.sqrt ((p 0 + t) ^ 2 + η ^ 2) - η := by
            ext t; simp [Fη]
          rw [heq]
          have hd1 : HasDerivAt (fun t : ℝ => (p 0 + t) ^ 2 + η ^ 2) (2 * p 0) 0 := by
            have := ((hasDerivAt_id (0 : ℝ)).const_add (p 0)).pow 2
            simpa using this.add_const (η ^ 2)
          have hpos : (p 0 + 0) ^ 2 + η ^ 2 ≠ 0 := by positivity
          have hd2 := (hd1.sqrt hpos).sub_const η
          have hval : 2 * p 0 / (2 * Real.sqrt ((p 0 + 0) ^ 2 + η ^ 2)) =
              p 0 / Real.sqrt ((p 0) ^ 2 + η ^ 2) := by
            simp only [add_zero]
            have hsq : Real.sqrt ((p 0) ^ 2 + η ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp
          rwa [hval] at hd2
        rw [if_pos rfl]
        exact hline.unique h2
      · rw [if_neg hr]
        have h0 : (Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ)) 0 = 0 := by
          simp [Ne.symm hr]
        have heq : (fun t : ℝ => Fη η (p + t • Pi.single (M := fun _ : Fin 3 => ℝ) r (1 : ℝ))) =
            fun _ => Fη η p := by
          ext t
          simp only [Fη, Pi.add_apply, Pi.smul_apply, h0, smul_zero, add_zero]
        rw [heq] at hline
        exact hline.unique (hasDerivAt_const (0 : ℝ) _)
    have hstep : ∀ k : ℕ,
        ∫ x, (Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) - 1 / (k + 1 : ℝ)) * dφ x =
        - ∫ x, (u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) * v x) * φ x := by
      intro k
      let η : ℝ := 1 / (k + 1 : ℝ)
      have hη : 0 < η := by positivity
      have hF0 : Fη η 0 = 0 := by simp [Fη, Real.sqrt_sq hη.le]
      have hbd : ∀ p r, |fderiv ℝ (Fη η) p (Pi.single r 1)| ≤ 1 := by
        intro p r
        rw [hFη_partial hη p r]
        split_ifs
        · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
            div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc |p 0| = Real.sqrt ((p 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt ((p 0) ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
        · simp
      have hA := (isWeakDeriv_comp_contDiff hn (hFη_diff hη) hF0 zero_le_one hbd
        (u := fun _ => u) (v := fun _ => v) (fun _ => hu) (fun _ => hv)).2.2 φ hφ_sm hφ_supp
      have hsum_eq : ∀ x,
          (∑ r : Fin 3, fderiv ℝ (Fη η) (fun _ => u x) (Pi.single r 1) * v x) =
            u x / Real.sqrt ((u x) ^ 2 + η ^ 2) * v x := by
        intro x
        simp [hFη_partial hη]
      calc ∫ x, (Real.sqrt ((u x) ^ 2 + η ^ 2) - η) * dφ x
          = ∫ x, Fη η (fun _ => u x) * fderiv ℝ φ x (Pi.single i 1) := rfl
        _ = - ∫ x, (∑ r : Fin 3, fderiv ℝ (Fη η) (fun _ => u x) (Pi.single r 1) * v x) * φ x := hA
        _ = - ∫ x, (u x / Real.sqrt ((u x) ^ 2 + η ^ 2) * v x) * φ x := by
            congr 1; exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; rw [hsum_eq x])
    have hLHS : Tendsto (fun k : ℕ =>
        ∫ x, (Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) - 1 / (k + 1 : ℝ)) * dφ x)
        atTop (𝓝 (∫ x, u x * dφ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |u x| * |dφ x|) ?_
        (hu.norm.integrable_mul hdφ_memLp.norm) ?_ ?_
      · intro k
        have hcont : Continuous (fun t : ℝ => Real.sqrt (t ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) - 1 / (k + 1 : ℝ)) :=
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).sub continuous_const
        exact (hcont.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hdφ_cont.aestronglyMeasurable
      · intro k
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        let η : ℝ := 1 / (k + 1 : ℝ)
        have hη : 0 < η := by positivity
        have h1 : 0 ≤ Real.sqrt ((u x) ^ 2 + η ^ 2) - η := by
          have : η ≤ Real.sqrt ((u x) ^ 2 + η ^ 2) := by
            calc η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
              _ ≤ Real.sqrt ((u x) ^ 2 + η ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (u x)])
          linarith
        have h2 : Real.sqrt ((u x) ^ 2 + η ^ 2) - η ≤ |u x| := by
          have : Real.sqrt ((u x) ^ 2 + η ^ 2) ≤ |u x| + η := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ |u x| + η)]
            refine Real.sqrt_le_sqrt ?_
            nlinarith [sq_abs (u x), abs_nonneg (u x)]
          linarith
        rw [abs_of_nonneg h1]; exact h2
      · refine Eventually.of_forall fun x => ?_
        have hη0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hsq : Tendsto (fun k : ℕ =>
            Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) - 1 / (k + 1 : ℝ))
            atTop (𝓝 (Real.sqrt ((u x) ^ 2 + 0 ^ 2) - 0)) :=
          ((tendsto_const_nhds.add (hη0.pow 2)).sqrt).sub hη0
        have hu_eq : Real.sqrt ((u x) ^ 2 + 0 ^ 2) - 0 = u x := by
          simp [Real.sqrt_sq (hu_nn x)]
        rw [hu_eq] at hsq
        exact hsq.mul_const (dφ x)
    have hRHS : Tendsto (fun k : ℕ =>
        ∫ x, (u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) * v x) * φ x)
        atTop (𝓝 (∫ x, (if u x = 0 then 0 else v x) * φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |v x| * |φ x|) ?_
        (hv.1.norm.integrable_mul hφ_memLp.norm) ?_ ?_
      · intro k
        exact ((hratio_meas k).mul hv.1.aestronglyMeasurable).mul
          hφ_sm.continuous.aestronglyMeasurable
      · intro k
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hpos : 0 < Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) :=
          Real.sqrt_pos.mpr (by positivity)
        have hle1 : |u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2)| ≤ 1 := by
          rw [abs_div, abs_of_pos hpos, div_le_one hpos]
          calc |u x| = Real.sqrt ((u x) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
            _ ≤ Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (1 / (k + 1 : ℝ))])
        calc |u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2)| * |v x|
            ≤ 1 * |v x| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
          _ = |v x| := one_mul _
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : u x = 0
        · simp [hx]
        · rw [if_neg hx]
          have hupos : 0 < u x := lt_of_le_of_ne (hu_nn x) (Ne.symm hx)
          have hη0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hden : Tendsto (fun k : ℕ => Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
              atTop (𝓝 (u x)) := by
            have h1 : Tendsto (fun k : ℕ => (u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) atTop
                (𝓝 ((u x) ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hη0.pow 2)
            simpa [Real.sqrt_sq (hu_nn x)] using h1.sqrt
          have hrat : Tendsto (fun k : ℕ => u x / Real.sqrt ((u x) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
              atTop (𝓝 1) := by
            have h1 := (tendsto_const_nhds (x := u x)).div hden hupos.ne'
            simpa [Pi.div_def, div_self hupos.ne'] using h1
          simpa using (hrat.mul_const (v x)).mul_const (φ x)
    have hlim : ∫ x, u x * dφ x = - ∫ x, (if u x = 0 then 0 else v x) * φ x :=
      tendsto_nhds_unique hLHS (by simpa only [hstep] using hRHS.neg)
    have hiv := hv.2 φ hφ_sm hφ_supp
    have hi1 : Integrable (fun x => v x * φ x) volume := hv.1.integrable_mul hφ_memLp
    have hi2 : Integrable (fun x => (if u x = 0 then 0 else v x) * φ x) volume :=
      hmeas_ind.integrable_mul hφ_memLp
    simp_rw [sub_mul]
    rw [integral_sub hi1 hi2]
    linarith
  have hzero := ae_eq_zero_of_integral_mul_eq_zero hn (hv.1.sub hmeas_ind) haux
  filter_upwards [hzero] with x hx hux
  simp [hux] at hx
  exact hx

/-! ### Section 4: The explicit `C¹` splitting map `v = (v₁, v₂)` and its regularization `v_δ` -/

/-- `posSq t = max(t, 0)²`, a `C¹` function on `ℝ` with derivative `2 * max(t, 0)`. -/
def posSq (t : ℝ) : ℝ :=
  (max t 0) ^ 2

lemma posSq_nonneg (t : ℝ) : 0 ≤ posSq t := sq_nonneg _

lemma hasDerivAt_posSq (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    simp [posSq, max_eq_right hs.le]
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm' (a := fun h : ℝ => |h|) ?_
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [posSq, zero_add, max_self, zero_pow (by norm_num : 2 ≠ 0), sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    have hmax : |max h 0| ≤ |h| := by
      rcases le_total h 0 with hle | hge
      · rw [max_eq_right hle, abs_zero]; exact abs_nonneg _
      · rw [max_eq_left hge]
    have hpos : 0 < |h| := abs_pos.mpr hh
    calc |h|⁻¹ * |max h 0| ^ 2
        ≤ |h|⁻¹ * |h| ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hmax 2)
            (inv_nonneg.mpr hpos.le)
      _ = |h| := by field_simp
  · rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id t).fun_pow 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    simp [posSq, max_eq_left hs.le]

lemma contDiff_posSq : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_posSq t).differentiableAt, ?_⟩
  have heq : deriv posSq = fun t => 2 * max t 0 := funext fun t => (hasDerivAt_posSq t).deriv
  rw [heq]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- Coordinate non-negativity on `ℝ³`. -/
def IsNonneg3 (p : Fin 3 → ℝ) : Prop :=
  0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 0 ≤ p 2

/-- `R²(p) = p₀² + p₁² + p₂²`. -/
def splitRsq (p : Fin 3 → ℝ) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2

/-- Non-negative and nonzero in `ℝ³`. -/
def IsPos3 (p : Fin 3 → ℝ) : Prop :=
  IsNonneg3 p ∧ 0 < splitRsq p

noncomputable def splitR (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (splitRsq p)

noncomputable def splitPsi (p : Fin 3 → ℝ) : ℝ :=
  posSq ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) / (splitR p) ^ 3

noncomputable def splitW (r : Fin 2) (p : Fin 3 → ℝ) : ℝ :=
  (if r = 0 then p 0 else p 1) + splitPsi p

noncomputable def splitWnorm (p : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((splitW 0 p) ^ 2 + (splitW 1 p) ^ 2)

/-- Explicit `C¹` positive splitting map `v = (v₀, v₁)` on `[0, ∞)³ \ {0}`, `0` at `0`. -/
noncomputable def splitV (r : Fin 2) (p : Fin 3 → ℝ) : ℝ :=
  p 2 * (splitW r p / splitWnorm p)

lemma splitRsq_nonneg (p : Fin 3 → ℝ) : 0 ≤ splitRsq p := by
  unfold splitRsq; positivity

lemma splitPsi_nonneg (p : Fin 3 → ℝ) : 0 ≤ splitPsi p :=
  div_nonneg (posSq_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3)

lemma splitW_nonneg (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsNonneg3 p) : 0 ≤ splitW r p := by
  unfold splitW
  split_ifs
  · exact add_nonneg hp.1 (splitPsi_nonneg p)
  · exact add_nonneg hp.2.1 (splitPsi_nonneg p)

lemma splitV_nonneg (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsNonneg3 p) : 0 ≤ splitV r p :=
  mul_nonneg hp.2.2 (div_nonneg (splitW_nonneg r hp) (Real.sqrt_nonneg _))

lemma splitW_norm_sq_ge {p : Fin 3 → ℝ} (hp : IsNonneg3 p) :
    (1 / 8 : ℝ) * splitRsq p ≤ (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 := by
  by_cases h0 : splitRsq p = 0
  · rw [h0, mul_zero]; positivity
  have hpos : 0 < splitRsq p := lt_of_le_of_ne (splitRsq_nonneg p) (Ne.symm h0)
  have hR_pos : 0 < splitR p := Real.sqrt_pos.mpr hpos
  have hR_sq : (splitR p) ^ 2 = splitRsq p := Real.sq_sqrt hpos.le
  have hbase : (p 0) ^ 2 + (p 1) ^ 2 + 2 * (splitPsi p) ^ 2 ≤
      (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 := by
    simp only [splitW, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
    have hpsi := splitPsi_nonneg p
    nlinarith [hp.1, hp.2.1]
  by_cases hcase : (1 / 4 : ℝ) * splitRsq p ≤ (p 0) ^ 2 + (p 1) ^ 2
  · linarith [sq_nonneg (splitPsi p)]
  · push Not at hcase
    have hdiff : (1 / 2 : ℝ) * splitRsq p ≤ (p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 := by
      unfold splitRsq at hcase ⊢; linarith
    have hq_ge : (1 / 2 : ℝ) * splitRsq p ≤ max ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) 0 :=
      le_trans hdiff (le_max_left _ _)
    have hposSq_ge : (1 / 4 : ℝ) * (splitR p) ^ 4 ≤
        posSq ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) := by
      unfold posSq
      have h1 : (1 / 2 : ℝ) * (splitR p) ^ 2 ≤ max ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) 0 := by
        rwa [hR_sq]
      nlinarith [sq_nonneg (splitR p)]
    have hpsi_ge : (1 / 4 : ℝ) * splitR p ≤ splitPsi p := by
      unfold splitPsi
      rw [le_div_iff₀ (pow_pos hR_pos 3)]
      calc (1 / 4 : ℝ) * splitR p * (splitR p) ^ 3
          = (1 / 4 : ℝ) * (splitR p) ^ 4 := by ring
        _ ≤ posSq ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) := hposSq_ge
    have h2psi : (1 / 8 : ℝ) * splitRsq p ≤ 2 * (splitPsi p) ^ 2 := by
      rw [← hR_sq]
      nlinarith [hR_pos, splitPsi_nonneg p]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]

lemma splitWnorm_pos {p : Fin 3 → ℝ} (hp : IsPos3 p) : 0 < splitWnorm p := by
  unfold splitWnorm
  refine Real.sqrt_pos.mpr ?_
  have := splitW_norm_sq_ge hp.1
  linarith [hp.2]

lemma splitV_sq_sum {p : Fin 3 → ℝ} (hp : IsNonneg3 p) :
    (splitV 0 p) ^ 2 + (splitV 1 p) ^ 2 = (p 2) ^ 2 := by
  by_cases h0 : splitRsq p = 0
  · have hp0 : p 0 = 0 := by unfold splitRsq at h0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have hp1 : p 1 = 0 := by unfold splitRsq at h0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
    have hp2 : p 2 = 0 := by unfold splitRsq at h0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    simp [splitV, hp2]
  · have hpos : IsPos3 p := ⟨hp, lt_of_le_of_ne (splitRsq_nonneg p) (Ne.symm h0)⟩
    have hN : 0 < splitWnorm p := splitWnorm_pos hpos
    have hNsq : (splitWnorm p) ^ 2 = (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 :=
      Real.sq_sqrt (by positivity)
    unfold splitV
    have hNne : splitWnorm p ≠ 0 := hN.ne'
    calc (p 2 * (splitW 0 p / splitWnorm p)) ^ 2 + (p 2 * (splitW 1 p / splitWnorm p)) ^ 2
        = (p 2) ^ 2 * (((splitW 0 p) ^ 2 + (splitW 1 p) ^ 2) / (splitWnorm p) ^ 2) := by
          field_simp
      _ = (p 2) ^ 2 * 1 := by rw [← hNsq, div_self (pow_ne_zero 2 hNne)]
      _ = (p 2) ^ 2 := mul_one _

lemma splitV_eq_self {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    splitV 0 ![a, b, Real.sqrt (a ^ 2 + b ^ 2)] = a ∧
    splitV 1 ![a, b, Real.sqrt (a ^ 2 + b ^ 2)] = b := by
  let p : Fin 3 → ℝ := ![a, b, Real.sqrt (a ^ 2 + b ^ 2)]
  have hpsi : splitPsi p = 0 := by
    unfold splitPsi posSq
    have hdiff : (p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 = 0 := by
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Real.sq_sqrt (by positivity)]; ring
    simp [hdiff]
  have hw0 : splitW 0 p = a := by simp [splitW, p, hpsi]
  have hw1 : splitW 1 p = b := by simp [splitW, p, hpsi]
  have hN : splitWnorm p = Real.sqrt (a ^ 2 + b ^ 2) := by simp [splitWnorm, hw0, hw1]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a]
    simp [splitV, ha0, hb0]
  · have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    constructor
    · simp only [splitV, p, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hw0, hN]
      exact mul_div_cancel₀ a hpos.ne'
    · simp only [splitV, p, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hw1, hN]
      exact mul_div_cancel₀ b hpos.ne'

lemma splitV_zero_zero (r : Fin 2) {c : ℝ} (hc : 0 ≤ c) :
    splitV r ![0, 0, c] = c / Real.sqrt 2 := by
  by_cases hc0 : c = 0
  · subst hc0; simp [splitV]
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  let p : Fin 3 → ℝ := ![0, 0, c]
  have hR : splitR p = c := by
    simp [splitR, splitRsq, p, Real.sqrt_sq hc]
  have hpsi : splitPsi p = c := by
    unfold splitPsi posSq
    have hdiff : (p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2 = c ^ 2 := by simp [p]
    rw [hdiff, max_eq_left (sq_nonneg c), hR]
    field_simp
  have hw0 : splitW 0 p = c := by simp [splitW, p, hpsi]
  have hw1 : splitW 1 p = c := by simp [splitW, p, hpsi]
  have hN : splitWnorm p = c * Real.sqrt 2 := by
    rw [splitWnorm, hw0, hw1, show c ^ 2 + c ^ 2 = c ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hwr : splitW r p = c := by fin_cases r <;> assumption
  simp only [splitV, p, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hwr, hN]
  have hne : c ≠ 0 := hcpos.ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp

lemma contDiffAt_splitV (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsPos3 p) :
    ContDiffAt ℝ 1 (splitV r) p := by
  have hRsq : ContDiffAt ℝ 1 splitRsq p := by
    unfold splitRsq
    exact (((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add
      ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add
      ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2) |>.contDiffAt
  have hR : ContDiffAt ℝ 1 splitR p := hRsq.sqrt hp.2.ne'
  have hRpos : splitR p ≠ 0 := (Real.sqrt_pos.mpr hp.2).ne'
  have hPsi : ContDiffAt ℝ 1 splitPsi p := by
    unfold splitPsi
    have hdiff : ContDiffAt ℝ 1 (fun q : Fin 3 → ℝ => (q 2) ^ 2 - (q 0) ^ 2 - (q 1) ^ 2) p :=
      ((((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2).sub
        ((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2)).sub
        ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).contDiffAt
    exact (contDiff_posSq.contDiffAt.comp p hdiff).div (hR.pow 3) (pow_ne_zero 3 hRpos)
  have hW : ∀ j : Fin 2, ContDiffAt ℝ 1 (splitW j) p := fun j => by
    unfold splitW
    split_ifs
    · exact (contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffAt.add hPsi
    · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffAt.add hPsi
  have hWsq_pos : (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 ≠ 0 := by
    have := splitW_norm_sq_ge hp.1
    linarith [hp.2]
  have hN : ContDiffAt ℝ 1 splitWnorm p :=
    (((hW 0).pow 2).add ((hW 1).pow 2)).sqrt hWsq_pos
  have hNpos : splitWnorm p ≠ 0 := (splitWnorm_pos hp).ne'
  exact (contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.mul ((hW r).div hN hNpos)

/-- Explicit uniform partial derivative bound `|∂_m v_r(p)| ≤ 49` on `[0, ∞)³ \ {0}`. -/
lemma abs_partial_splitV_le (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsPos3 p) (m : Fin 3) :
    |fderiv ℝ (splitV r) p (Pi.single m 1)| ≤ 49 := by
  have hR_pos : 0 < splitR p := Real.sqrt_pos.mpr hp.2
  have hR_sq : (splitR p) ^ 2 = splitRsq p := Real.sq_sqrt hp.2.le
  have hN_pos : 0 < splitWnorm p := splitWnorm_pos hp
  have hN_sq : (splitWnorm p) ^ 2 = (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 :=
    Real.sq_sqrt (by positivity)
  let e : Fin 3 → ℝ := Pi.single (M := fun _ : Fin 3 => ℝ) m (1 : ℝ)
  have hcoord : ∀ (j : Fin 3) (t : ℝ), (p + t • e) j = p j + if j = m then t else 0 := by
    intro j t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    split_ifs <;> ring
  have hd_coord : ∀ j : Fin 3,
      HasDerivAt (fun t : ℝ => (p + t • e) j) (if j = m then (1 : ℝ) else 0) 0 := by
    intro j
    have heq : (fun t : ℝ => (p + t • e) j) = fun t => p j + if j = m then t else 0 :=
      funext (hcoord j)
    rw [heq]
    split_ifs
    · simpa using (hasDerivAt_id (0 : ℝ)).const_add (p j)
    · simpa using hasDerivAt_const (0 : ℝ) (p j + 0)
  have hd_sq : ∀ j : Fin 3,
      HasDerivAt (fun t : ℝ => ((p + t • e) j) ^ 2) (2 * p j * (if j = m then 1 else 0)) 0 := by
    intro j
    have := (hd_coord j).fun_pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  have hd_Rsq : HasDerivAt (fun t : ℝ => splitRsq (p + t • e)) (2 * p m) 0 := by
    unfold splitRsq
    have hsum := ((hd_sq 0).add (hd_sq 1)).add (hd_sq 2)
    have hval : 2 * p 0 * (if (0 : Fin 3) = m then 1 else 0) +
        2 * p 1 * (if (1 : Fin 3) = m then 1 else 0) +
        2 * p 2 * (if (2 : Fin 3) = m then 1 else 0) = 2 * p m := by
      match m with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    rwa [hval] at hsum
  have hd_R : HasDerivAt (fun t : ℝ => splitR (p + t • e)) (p m / splitR p) 0 := by
    have h0 : splitRsq (p + (0 : ℝ) • e) ≠ 0 := by simpa using hp.2.ne'
    have h1 := hd_Rsq.sqrt h0
    have hval : 2 * p m / (2 * Real.sqrt (splitRsq (p + (0 : ℝ) • e))) = p m / splitR p := by
      simp only [zero_smul, add_zero, splitR]
      have hne : Real.sqrt (splitRsq p) ≠ 0 := hR_pos.ne'
      field_simp
    rwa [hval] at h1
  have hd_R3 : HasDerivAt (fun t : ℝ => (splitR (p + t • e)) ^ 3)
      (3 * (splitR p) ^ 2 * (p m / splitR p)) 0 := by
    have h1 := hd_R.fun_pow 3
    simpa [Nat.cast_ofNat] using h1
  let s : ℝ := if m = 2 then 1 else -1
  have hs_abs : |s| = 1 := by simp only [s]; split_ifs <;> norm_num
  have hd_diff : HasDerivAt (fun t : ℝ => ((p + t • e) 2) ^ 2 - ((p + t • e) 0) ^ 2 -
      ((p + t • e) 1) ^ 2) (2 * s * p m) 0 := by
    have h1 := ((hd_sq 2).sub (hd_sq 0)).sub (hd_sq 1)
    have hval : 2 * p 2 * (if (2 : Fin 3) = m then 1 else 0) -
        2 * p 0 * (if (0 : Fin 3) = m then 1 else 0) -
        2 * p 1 * (if (1 : Fin 3) = m then 1 else 0) = 2 * s * p m := by
      simp only [s]
      match m with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    rwa [hval] at h1
  let q : ℝ := max ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) 0
  have hd_posSq : HasDerivAt (fun t : ℝ =>
      posSq (((p + t • e) 2) ^ 2 - ((p + t • e) 0) ^ 2 - ((p + t • e) 1) ^ 2))
      (4 * s * q * p m) 0 := by
    have h1 := (hasDerivAt_posSq _).comp 0 hd_diff
    simp only [zero_smul, add_zero] at h1
    have hval : 2 * q * (2 * s * p m) = 4 * s * q * p m := by ring
    rwa [hval] at h1
  let dPsi : ℝ := (4 * s * q * p m * (splitR p) ^ 2 - 3 * q ^ 2 * p m) / (splitR p) ^ 5
  have hd_Psi : HasDerivAt (fun t : ℝ => splitPsi (p + t • e)) dPsi 0 := by
    unfold splitPsi
    have hR3_ne : (splitR (p + (0 : ℝ) • e)) ^ 3 ≠ 0 := by
      simp only [zero_smul, add_zero]; exact pow_ne_zero 3 hR_pos.ne'
    have h1 := hd_posSq.div hd_R3 hR3_ne
    simp only [zero_smul, add_zero] at h1
    have hval : (4 * s * q * p m * (splitR p) ^ 3 -
        posSq ((p 2) ^ 2 - (p 0) ^ 2 - (p 1) ^ 2) * (3 * (splitR p) ^ 2 * (p m / splitR p))) /
        ((splitR p) ^ 3) ^ 2 = dPsi := by
      simp only [dPsi, posSq, q]
      have hne : splitR p ≠ 0 := hR_pos.ne'
      field_simp
    rwa [hval] at h1
  -- Bound |dPsi| ≤ 7
  have hpm_le : |p m| ≤ splitR p := by
    have h1 : (p m) ^ 2 ≤ splitRsq p := by
      unfold splitRsq
      match m with
      | 0 => linarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      | 1 => linarith [sq_nonneg (p 0), sq_nonneg (p 2)]
      | 2 => linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    calc |p m| = Real.sqrt ((p m) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (splitRsq p) := Real.sqrt_le_sqrt h1
  have hq_nonneg : 0 ≤ q := le_max_right _ _
  have hq_le : q ≤ (splitR p) ^ 2 := by
    rw [hR_sq]
    refine max_le ?_ (splitRsq_nonneg p)
    unfold splitRsq; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hdPsi_le : |dPsi| ≤ 7 := by
    simp only [dPsi, abs_div, abs_of_pos (pow_pos hR_pos 5)]
    rw [div_le_iff₀ (pow_pos hR_pos 5)]
    have htri : |4 * s * q * p m * (splitR p) ^ 2 - 3 * q ^ 2 * p m| ≤
        |4 * s * q * p m * (splitR p) ^ 2| + |3 * q ^ 2 * p m| := abs_sub _ _
    have ht1 : |4 * s * q * p m * (splitR p) ^ 2| ≤ 4 * (splitR p) ^ 5 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        hs_abs, mul_one, abs_of_nonneg hq_nonneg, abs_of_nonneg (sq_nonneg (splitR p))]
      have : 4 * q * |p m| * (splitR p) ^ 2 ≤ 4 * (splitR p) ^ 2 * (splitR p) * (splitR p) ^ 2 := by
        have h1 : q * |p m| ≤ (splitR p) ^ 2 * splitR p :=
          mul_le_mul hq_le hpm_le (abs_nonneg _) (sq_nonneg _)
        nlinarith [sq_nonneg (splitR p)]
      linarith [show 4 * (splitR p) ^ 2 * splitR p * (splitR p) ^ 2 = 4 * (splitR p) ^ 5 by ring]
    have ht2 : |3 * q ^ 2 * p m| ≤ 3 * (splitR p) ^ 5 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_nonneg (sq_nonneg q)]
      have hq2 : q ^ 2 ≤ ((splitR p) ^ 2) ^ 2 := pow_le_pow_left₀ hq_nonneg hq_le 2
      have h1 : q ^ 2 * |p m| ≤ ((splitR p) ^ 2) ^ 2 * splitR p :=
        mul_le_mul hq2 hpm_le (abs_nonneg _) (sq_nonneg _)
      linarith [show 3 * (((splitR p) ^ 2) ^ 2 * splitR p) = 3 * (splitR p) ^ 5 by ring]
    linarith
  let dW0 : ℝ := (if (0 : Fin 3) = m then 1 else 0) + dPsi
  let dW1 : ℝ := (if (1 : Fin 3) = m then 1 else 0) + dPsi
  have hdW0 : HasDerivAt (fun t : ℝ => splitW 0 (p + t • e)) dW0 0 := by
    simpa [splitW] using (hd_coord 0).fun_add hd_Psi
  have hdW1 : HasDerivAt (fun t : ℝ => splitW 1 (p + t • e)) dW1 0 := by
    simpa [splitW] using (hd_coord 1).fun_add hd_Psi
  have hdW0_le : |dW0| ≤ 8 := by
    have h1 : |(if (0 : Fin 3) = m then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    linarith [abs_add_le (if (0 : Fin 3) = m then (1 : ℝ) else 0) dPsi]
  have hdW1_le : |dW1| ≤ 8 := by
    have h1 : |(if (1 : Fin 3) = m then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    linarith [abs_add_le (if (1 : Fin 3) = m then (1 : ℝ) else 0) dPsi]
  have hdN : HasDerivAt (fun t : ℝ => splitWnorm (p + t • e))
      ((splitW 0 p * dW0 + splitW 1 p * dW1) / splitWnorm p) 0 := by
    unfold splitWnorm
    have hsum := (hdW0.fun_pow 2).fun_add (hdW1.fun_pow 2)
    have hpos_sum : (splitW 0 (p + (0 : ℝ) • e)) ^ 2 + (splitW 1 (p + (0 : ℝ) • e)) ^ 2 ≠ 0 := by
      simp only [zero_smul, add_zero]
      rw [← hN_sq]; exact pow_ne_zero 2 hN_pos.ne'
    have h1 := hsum.sqrt hpos_sum
    simp only [zero_smul, add_zero, Nat.cast_ofNat] at h1
    have hval : (2 * splitW 0 p ^ (2 - 1) * dW0 + 2 * splitW 1 p ^ (2 - 1) * dW1) /
        (2 * Real.sqrt ((splitW 0 p) ^ 2 + (splitW 1 p) ^ 2)) =
        (splitW 0 p * dW0 + splitW 1 p * dW1) / splitWnorm p := by
      have hne : splitWnorm p ≠ 0 := hN_pos.ne'
      change (2 * splitW 0 p ^ (2 - 1) * dW0 + 2 * splitW 1 p ^ (2 - 1) * dW1) /
          (2 * splitWnorm p) = (splitW 0 p * dW0 + splitW 1 p * dW1) / splitWnorm p
      field_simp; ring
    rwa [hval] at h1
  -- Compute derivative of splitV r along e and connect to fderiv
  have hline : HasDerivAt (fun t : ℝ => splitV r (p + t • e))
      (fderiv ℝ (splitV r) p e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    have h2 := ((contDiffAt_splitV r hp).differentiableAt (by simp)).hasFDerivAt
    exact h2.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hW0_le : |splitW 0 p| ≤ splitWnorm p := by
    calc |splitW 0 p| = Real.sqrt ((splitW 0 p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ splitWnorm p := Real.sqrt_le_sqrt (by linarith [sq_nonneg (splitW 1 p)])
  have hW1_le : |splitW 1 p| ≤ splitWnorm p := by
    calc |splitW 1 p| = Real.sqrt ((splitW 1 p) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ splitWnorm p := Real.sqrt_le_sqrt (by linarith [sq_nonneg (splitW 0 p)])
  have hp2_le_3N : p 2 ≤ 3 * splitWnorm p := by
    have h1 : (p 2) ^ 2 ≤ (3 * splitWnorm p) ^ 2 := by
      have hge := splitW_norm_sq_ge hp.1
      rw [← hN_sq] at hge
      have hle : (p 2) ^ 2 ≤ splitRsq p := by
        unfold splitRsq; linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have h8 : (p 2) ^ 2 ≤ 8 * (splitWnorm p) ^ 2 := by linarith
      have h9 : 8 * (splitWnorm p) ^ 2 ≤ 9 * (splitWnorm p) ^ 2 := by linarith [sq_nonneg (splitWnorm p)]
      linarith [show (3 * splitWnorm p) ^ 2 = 9 * (splitWnorm p) ^ 2 by ring]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hp.1.2.2, Real.sqrt_sq (by linarith : 0 ≤ 3 * splitWnorm p)] at h2
  have hNne : splitWnorm p ≠ 0 := hN_pos.ne'
  match r with
  | 0 =>
    have hdiv := hdW0.fun_div hdN (by simpa using hNne)
    have hprod := (hd_coord 2).fun_mul hdiv
    simp only [zero_smul, add_zero] at hprod
    have hfd_eq : fderiv ℝ (splitV 0) p e =
        (if (2 : Fin 3) = m then 1 else 0) * (splitW 0 p / splitWnorm p) +
        p 2 * (splitW 1 p * (splitW 1 p * dW0 - splitW 0 p * dW1) / (splitWnorm p) ^ 3) := by
      have hu := hline.unique hprod
      rw [hu]
      congr 1
      congr 1
      have hsq : (splitWnorm p) ^ 2 = (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 := hN_sq
      field_simp
      rw [hsq]
      ring
    rw [hfd_eq]
    have ht1 : |(if (2 : Fin 3) = m then (1 : ℝ) else 0) * (splitW 0 p / splitWnorm p)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos hN_pos]
      have h1 : |(if (2 : Fin 3) = m then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |splitW 0 p| / splitWnorm p ≤ 1 := (div_le_one hN_pos).mpr hW0_le
      calc |(if (2 : Fin 3) = m then (1 : ℝ) else 0)| * (|splitW 0 p| / splitWnorm p)
          ≤ 1 * 1 := mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) hN_pos.le) zero_le_one
        _ = 1 := mul_one 1
    have ht2 : |p 2 * (splitW 1 p * (splitW 1 p * dW0 - splitW 0 p * dW1) /
        (splitWnorm p) ^ 3)| ≤ 48 := by
      rw [abs_mul, abs_of_nonneg hp.1.2.2, abs_div, abs_mul, abs_of_pos (pow_pos hN_pos 3)]
      have hnum : |splitW 1 p * dW0 - splitW 0 p * dW1| ≤ 16 * splitWnorm p := by
        have htri := abs_sub (splitW 1 p * dW0) (splitW 0 p * dW1)
        rw [abs_mul, abs_mul] at htri
        have a1 : |splitW 1 p| * |dW0| ≤ splitWnorm p * 8 :=
          mul_le_mul hW1_le hdW0_le (abs_nonneg _) hN_pos.le
        have a2 : |splitW 0 p| * |dW1| ≤ splitWnorm p * 8 :=
          mul_le_mul hW0_le hdW1_le (abs_nonneg _) hN_pos.le
        linarith
      have hfrac : |splitW 1 p| * |splitW 1 p * dW0 - splitW 0 p * dW1| / (splitWnorm p) ^ 3 ≤
          16 / splitWnorm p := by
        rw [div_le_div_iff₀ (pow_pos hN_pos 3) hN_pos]
        have h1 : |splitW 1 p| * |splitW 1 p * dW0 - splitW 0 p * dW1| ≤
            splitWnorm p * (16 * splitWnorm p) :=
          mul_le_mul hW1_le hnum (abs_nonneg _) hN_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
        linarith [show splitWnorm p * (16 * splitWnorm p) * splitWnorm p = 16 * (splitWnorm p) ^ 3 by ring]
      calc p 2 * (|splitW 1 p| * |splitW 1 p * dW0 - splitW 0 p * dW1| / (splitWnorm p) ^ 3)
          ≤ (3 * splitWnorm p) * (16 / splitWnorm p) :=
            mul_le_mul hp2_le_3N hfrac (by positivity) (by positivity)
        _ = 48 := by field_simp; ring
    linarith [abs_add_le ((if (2 : Fin 3) = m then (1 : ℝ) else 0) * (splitW 0 p / splitWnorm p))
      (p 2 * (splitW 1 p * (splitW 1 p * dW0 - splitW 0 p * dW1) / (splitWnorm p) ^ 3))]
  | 1 =>
    have hdiv := hdW1.fun_div hdN (by simpa using hNne)
    have hprod := (hd_coord 2).fun_mul hdiv
    simp only [zero_smul, add_zero] at hprod
    have hfd_eq : fderiv ℝ (splitV 1) p e =
        (if (2 : Fin 3) = m then 1 else 0) * (splitW 1 p / splitWnorm p) +
        p 2 * (splitW 0 p * (splitW 0 p * dW1 - splitW 1 p * dW0) / (splitWnorm p) ^ 3) := by
      have hu := hline.unique hprod
      rw [hu]
      congr 1
      congr 1
      have hsq : (splitWnorm p) ^ 2 = (splitW 0 p) ^ 2 + (splitW 1 p) ^ 2 := hN_sq
      field_simp
      rw [hsq]
      ring
    rw [hfd_eq]
    have ht1 : |(if (2 : Fin 3) = m then (1 : ℝ) else 0) * (splitW 1 p / splitWnorm p)| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos hN_pos]
      have h1 : |(if (2 : Fin 3) = m then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      have h2 : |splitW 1 p| / splitWnorm p ≤ 1 := (div_le_one hN_pos).mpr hW1_le
      calc |(if (2 : Fin 3) = m then (1 : ℝ) else 0)| * (|splitW 1 p| / splitWnorm p)
          ≤ 1 * 1 := mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) hN_pos.le) zero_le_one
        _ = 1 := mul_one 1
    have ht2 : |p 2 * (splitW 0 p * (splitW 0 p * dW1 - splitW 1 p * dW0) /
        (splitWnorm p) ^ 3)| ≤ 48 := by
      rw [abs_mul, abs_of_nonneg hp.1.2.2, abs_div, abs_mul, abs_of_pos (pow_pos hN_pos 3)]
      have hnum : |splitW 0 p * dW1 - splitW 1 p * dW0| ≤ 16 * splitWnorm p := by
        have htri := abs_sub (splitW 0 p * dW1) (splitW 1 p * dW0)
        rw [abs_mul, abs_mul] at htri
        have a1 : |splitW 0 p| * |dW1| ≤ splitWnorm p * 8 :=
          mul_le_mul hW0_le hdW1_le (abs_nonneg _) hN_pos.le
        have a2 : |splitW 1 p| * |dW0| ≤ splitWnorm p * 8 :=
          mul_le_mul hW1_le hdW0_le (abs_nonneg _) hN_pos.le
        linarith
      have hfrac : |splitW 0 p| * |splitW 0 p * dW1 - splitW 1 p * dW0| / (splitWnorm p) ^ 3 ≤
          16 / splitWnorm p := by
        rw [div_le_div_iff₀ (pow_pos hN_pos 3) hN_pos]
        have h1 : |splitW 0 p| * |splitW 0 p * dW1 - splitW 1 p * dW0| ≤
            splitWnorm p * (16 * splitWnorm p) :=
          mul_le_mul hW0_le hnum (abs_nonneg _) hN_pos.le
        have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
        linarith [show splitWnorm p * (16 * splitWnorm p) * splitWnorm p = 16 * (splitWnorm p) ^ 3 by ring]
      calc p 2 * (|splitW 0 p| * |splitW 0 p * dW1 - splitW 1 p * dW0| / (splitWnorm p) ^ 3)
          ≤ (3 * splitWnorm p) * (16 / splitWnorm p) :=
            mul_le_mul hp2_le_3N hfrac (by positivity) (by positivity)
        _ = 48 := by field_simp; ring
    linarith [abs_add_le ((if (2 : Fin 3) = m then (1 : ℝ) else 0) * (splitW 1 p / splitWnorm p))
      (p 2 * (splitW 0 p * (splitW 0 p * dW1 - splitW 1 p * dW0) / (splitWnorm p) ^ 3))]

/-- Pointwise 49-Lipschitz estimate in the third variable of `splitV` on `[0, ∞)³`. -/
lemma splitV_lipschitz_third (r : Fin 2) {a b c₁ c₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    |splitV r ![a, b, c₁] - splitV r ![a, b, c₂]| ≤ 49 * |c₁ - c₂| := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a]
    subst ha0; subst hb0
    rw [splitV_zero_zero r hc₁, splitV_zero_zero r hc₂, ← sub_div, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc |c₁ - c₂| / Real.sqrt 2 ≤ |c₁ - c₂| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hsqrt2
      _ = |c₁ - c₂| := div_one _
      _ ≤ 49 * |c₁ - c₂| := by linarith [abs_nonneg (c₁ - c₂)]
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    let g : ℝ → ℝ := fun t => splitV r ![a, b, t]
    have hg_pos : ∀ t : ℝ, 0 ≤ t → IsPos3 ![a, b, t] := fun t ht =>
      ⟨⟨ha, hb, ht⟩, by unfold splitRsq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith [sq_nonneg t]⟩
    have hg_deriv : ∀ t ∈ Icc (min c₁ c₂) (max c₁ c₂),
        HasDerivAt g (fderiv ℝ (splitV r) ![a, b, t] (Pi.single 2 1)) t := by
      intro t ht
      have ht_nn : 0 ≤ t := le_trans (le_min hc₁ hc₂) ht.1
      have hline : HasDerivAt (fun s : ℝ => (![a, b, s] : Fin 3 → ℝ))
          (Pi.single (M := fun _ : Fin 3 => ℝ) 2 (1 : ℝ)) t := by
        have heq : (fun s : ℝ => (![a, b, s] : Fin 3 → ℝ)) =
            fun s => ![a, b, 0] + s • Pi.single (M := fun _ : Fin 3 => ℝ) 2 (1 : ℝ) := by
          ext s j; fin_cases j <;> simp
        rw [heq]
        simpa using ((hasDerivAt_id t).smul_const
          (Pi.single (M := fun _ : Fin 3 => ℝ) 2 (1 : ℝ))).const_add ![a, b, 0]
      exact ((contDiffAt_splitV r (hg_pos t ht_nn)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t hline
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun t => fderiv ℝ (splitV r) ![a, b, t] (Pi.single 2 1))
      (s := Icc (min c₁ c₂) (max c₁ c₂)) (C := 49)
      (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
      (fun t ht => by
        simpa [Real.norm_eq_abs] using abs_partial_splitV_le r (hg_pos t (le_trans (le_min hc₁ hc₂) ht.1)) 2)
      (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simpa [g, Real.norm_eq_abs] using hmv

/-- Regularized strictly positive argument `regArg δ p m = √(p_m² + δ²)`. -/
noncomputable def regArg (δ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun m => Real.sqrt ((p m) ^ 2 + δ ^ 2)

/-- Globally `C¹` regularization `splitVReg r δ p = v_r(√(p² + δ²)) - v_r(δ, δ, δ)`. -/
noncomputable def splitVReg (r : Fin 2) (δ : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  splitV r (regArg δ p) - splitV r (fun _ => δ)

lemma regArg_isPos3 {δ : ℝ} (hδ : 0 < δ) (p : Fin 3 → ℝ) : IsPos3 (regArg δ p) := by
  refine ⟨⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sqrt_nonneg _⟩, ?_⟩
  unfold splitRsq regArg
  have h1 : 0 < Real.sqrt ((p 0) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

lemma contDiff_regArg {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (regArg δ) := by
  rw [contDiff_pi]
  intro m
  have hpos : ∀ p : Fin 3 → ℝ, (p m) ^ 2 + δ ^ 2 ≠ 0 := fun p => by positivity
  exact (((contDiff_apply ℝ ℝ m).pow 2).add contDiff_const).sqrt hpos

lemma contDiff_splitVReg (r : Fin 2) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (splitVReg r δ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ((contDiffAt_splitV r (regArg_isPos3 hδ p)).comp p (contDiff_regArg hδ).contDiffAt).sub
    contDiffAt_const

lemma splitVReg_zero (r : Fin 2) {δ : ℝ} (hδ : 0 < δ) : splitVReg r δ 0 = 0 := by
  unfold splitVReg regArg
  have h : (fun m : Fin 3 => Real.sqrt (((0 : Fin 3 → ℝ) m) ^ 2 + δ ^ 2)) = fun _ => δ := by
    ext m; simp [Real.sqrt_sq hδ.le]
  rw [h, sub_self]

lemma partial_splitVReg (r : Fin 2) {δ : ℝ} (hδ : 0 < δ) (p : Fin 3 → ℝ) (m : Fin 3) :
    fderiv ℝ (splitVReg r δ) p (Pi.single m 1) =
      fderiv ℝ (splitV r) (regArg δ p) (Pi.single m 1) *
        (p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) := by
  let e : Fin 3 → ℝ := Pi.single (M := fun _ : Fin 3 => ℝ) m (1 : ℝ)
  have hline : HasDerivAt (fun t : ℝ => splitVReg r δ (p + t • e))
      (fderiv ℝ (splitVReg r δ) p e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
    exact ((contDiff_splitVReg r hδ).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
      0 h1 (by simp)
  have hreg_deriv : HasDerivAt (fun t : ℝ => regArg δ (p + t • e))
      ((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun t : ℝ => fun j : Fin 3 => regArg δ (p + t • e) j)
        (ContinuousLinearMap.pi fun j =>
          ContinuousLinearMap.toSpanSingleton ℝ (((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e) j)) 0 := by
      rw [hasFDerivAt_pi]
      intro j
      by_cases hj : j = m
      · subst hj
        have heq : (fun t : ℝ => regArg δ (p + t • e) j) =
            fun t => Real.sqrt ((p j + t) ^ 2 + δ ^ 2) := by
          ext t; simp [regArg, e]
        rw [heq]
        have hd1 : HasDerivAt (fun t : ℝ => (p j + t) ^ 2 + δ ^ 2) (2 * p j) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_add (p j)).fun_pow 2).add_const (δ ^ 2)
        have hpos : (p j + 0) ^ 2 + δ ^ 2 ≠ 0 := by positivity
        have hd2 := hd1.sqrt hpos
        have hval : 2 * p j / (2 * Real.sqrt ((p j + 0) ^ 2 + δ ^ 2)) =
            ((p j / Real.sqrt ((p j) ^ 2 + δ ^ 2)) • e) j := by
          simp only [add_zero, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same, mul_one]
          have hne : Real.sqrt ((p j) ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp
        rw [hval] at hd2
        exact hd2.hasFDerivAt
      · have h0 : e j = 0 := by simp [e, hj]
        have heq : (fun t : ℝ => regArg δ (p + t • e) j) = fun _ => regArg δ p j := by
          ext t; simp [regArg, h0]
        rw [heq]
        have hval : ((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e) j = 0 := by simp [h0]
        rw [hval]
        exact (hasDerivAt_const (0 : ℝ) (regArg δ p j)).hasFDerivAt
    have hclm : ContinuousLinearMap.pi (fun j =>
        ContinuousLinearMap.toSpanSingleton ℝ (((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e) j)) =
        ContinuousLinearMap.toSpanSingleton ℝ ((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e) := by
      ext t; simp
    rw [hclm] at hpi
    exact hpi
  have hv_comp : HasDerivAt (fun t : ℝ => splitVReg r δ (p + t • e))
      (fderiv ℝ (splitV r) (regArg δ p) ((p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)) • e)) 0 := by
    have h1 := ((contDiffAt_splitV r (regArg_isPos3 hδ p)).differentiableAt (by simp)).hasFDerivAt
    exact (h1.comp_hasDerivAt_of_eq 0 hreg_deriv (by simp)).sub_const _
  have hu := hline.unique hv_comp
  rw [hu, map_smul, smul_eq_mul, mul_comm]

lemma abs_partial_splitVReg_le (r : Fin 2) {δ : ℝ} (hδ : 0 < δ) (p : Fin 3 → ℝ) (m : Fin 3) :
    |fderiv ℝ (splitVReg r δ) p (Pi.single m 1)| ≤ 49 := by
  rw [partial_splitVReg r hδ p m, abs_mul]
  have h1 := abs_partial_splitV_le r (regArg_isPos3 hδ p) m
  have hpos : 0 < Real.sqrt ((p m) ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : |p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc |p m| = Real.sqrt ((p m) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((p m) ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  calc |fderiv ℝ (splitV r) (regArg δ p) (Pi.single m 1)| * |p m / Real.sqrt ((p m) ^ 2 + δ ^ 2)|
      ≤ 49 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 49 := mul_one _

lemma splitV_const_diag (r : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    splitV r (fun _ : Fin 3 => δ) = δ / Real.sqrt 2 := by
  have hpsi : splitPsi (fun _ : Fin 3 => δ) = 0 := by
    unfold splitPsi posSq
    have heq : δ ^ 2 - δ ^ 2 - δ ^ 2 = -(δ ^ 2) := by ring
    rw [heq, max_eq_right (by linarith [sq_nonneg δ] : -(δ ^ 2) ≤ 0)]
    simp
  have hw0 : splitW 0 (fun _ : Fin 3 => δ) = δ := by simp [splitW, hpsi]
  have hw1 : splitW 1 (fun _ : Fin 3 => δ) = δ := by simp [splitW, hpsi]
  have hN : splitWnorm (fun _ : Fin 3 => δ) = δ * Real.sqrt 2 := by
    rw [splitWnorm, hw0, hw1, show δ ^ 2 + δ ^ 2 = δ ^ 2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hwr : splitW r (fun _ : Fin 3 => δ) = δ := by fin_cases r <;> assumption
  simp only [splitV, hwr, hN]
  have hne : δ ≠ 0 := hδ.ne'
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp

lemma tendsto_regArg {p : Fin 3 → ℝ} (hp : IsNonneg3 p) :
    Tendsto (fun k : ℕ => regArg (1 / (k + 1 : ℝ)) p) atTop (𝓝 p) := by
  rw [tendsto_pi_nhds]
  intro m
  have hη0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpm : 0 ≤ p m := by fin_cases m; exact hp.1; exact hp.2.1; exact hp.2.2
  have h1 : Tendsto (fun k : ℕ => (p m) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) atTop (𝓝 ((p m) ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hη0.pow 2)
  simpa [regArg, Real.sqrt_sq hpm] using h1.sqrt

lemma tendsto_splitVReg (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsNonneg3 p) :
    Tendsto (fun k : ℕ => splitVReg r (1 / (k + 1 : ℝ)) p) atTop (𝓝 (splitV r p)) := by
  by_cases h0 : splitRsq p = 0
  · have hp0 : p = 0 := by
      ext m
      match m with
      | 0 => change p 0 = 0; unfold splitRsq at h0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
      | 1 => change p 1 = 0; unfold splitRsq at h0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2)]
      | 2 => change p 2 = 0; unfold splitRsq at h0; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    subst hp0
    have hval : (fun k : ℕ => splitVReg r (1 / (k + 1 : ℝ)) 0) = fun _ => 0 :=
      funext fun k => splitVReg_zero r (by positivity)
    rw [hval]
    simp [splitV]
  · have hpos : IsPos3 p := ⟨hp, lt_of_le_of_ne (splitRsq_nonneg p) (Ne.symm h0)⟩
    have h1 : Tendsto (fun k : ℕ => splitV r (regArg (1 / (k + 1 : ℝ)) p)) atTop (𝓝 (splitV r p)) :=
      ((contDiffAt_splitV r hpos).continuousAt).tendsto.comp (tendsto_regArg hp)
    have h2 : Tendsto (fun k : ℕ => splitV r (fun _ : Fin 3 => 1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
      have heq : (fun k : ℕ => splitV r (fun _ : Fin 3 => 1 / (k + 1 : ℝ))) =
          fun k : ℕ => (1 / (k + 1 : ℝ)) / Real.sqrt 2 :=
        funext fun k => splitV_const_diag r (by positivity)
      rw [heq]
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (Real.sqrt 2)
    simpa [splitVReg] using h1.sub h2

lemma tendsto_partial_splitVReg (r : Fin 2) {p : Fin 3 → ℝ} (hp : IsNonneg3 p) (m : Fin 3)
    (hm : 0 < p m) :
    Tendsto (fun k : ℕ => fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) p (Pi.single m 1))
      atTop (𝓝 (fderiv ℝ (splitV r) p (Pi.single m 1))) := by
  have hpos : IsPos3 p := by
    refine ⟨hp, ?_⟩
    unfold splitRsq
    fin_cases m <;> positivity
  have hfd_cont : ContinuousAt (fun q : Fin 3 → ℝ => fderiv ℝ (splitV r) q (Pi.single m 1)) p :=
    ((contDiffAt_splitV r hpos).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h1 : Tendsto (fun k : ℕ => fderiv ℝ (splitV r) (regArg (1 / (k + 1 : ℝ)) p) (Pi.single m 1))
      atTop (𝓝 (fderiv ℝ (splitV r) p (Pi.single m 1))) :=
    hfd_cont.tendsto.comp (tendsto_regArg hp)
  have h2 : Tendsto (fun k : ℕ => p m / Real.sqrt ((p m) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
      atTop (𝓝 1) := by
    have hη0 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hden : Tendsto (fun k : ℕ => Real.sqrt ((p m) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2))
        atTop (𝓝 (p m)) := by
      have ha : Tendsto (fun k : ℕ => (p m) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2) atTop
          (𝓝 ((p m) ^ 2 + 0 ^ 2)) := tendsto_const_nhds.add (hη0.pow 2)
      simpa [Real.sqrt_sq hm.le] using ha.sqrt
    have hdiv := (tendsto_const_nhds (x := p m)).div hden hm.ne'
    simpa [Pi.div_def, div_self hm.ne'] using hdiv
  have heq : (fun k : ℕ => fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) p (Pi.single m 1)) =
      fun k : ℕ => fderiv ℝ (splitV r) (regArg (1 / (k + 1 : ℝ)) p) (Pi.single m 1) *
        (p m / Real.sqrt ((p m) ^ 2 + (1 / (k + 1 : ℝ)) ^ 2)) :=
    funext fun k => partial_splitVReg r (by positivity) p m
  rw [heq]
  simpa using h1.mul h2

/-! ### Section 5: Weak derivative of `splitV`, strong `H¹` convergence, and `OMA.solution` -/

/-- Explicit weak derivative candidate for `x ↦ splitV r ![g x, h x, f x]`. -/
noncomputable def splitVDeriv {n : ℕ} (r : Fin 2)
    (g h f Dg Dh Df : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  if splitRsq ![g x, h x, f x] = 0 then 0
  else fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x +
       fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x +
       fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x

lemma isWeakDeriv_splitV {n : ℕ} (hn : 1 ≤ n) (r : Fin 2) {i : Fin n}
    {g h f Dg Dh Df : (Fin n → ℝ) → ℝ}
    (hg : MemLp g 2 (volume : Measure (Fin n → ℝ)))
    (hh : MemLp h 2 (volume : Measure (Fin n → ℝ)))
    (hf : MemLp f 2 (volume : Measure (Fin n → ℝ)))
    (hDg : IsWeakDeriv g i Dg) (hDh : IsWeakDeriv h i Dh) (hDf : IsWeakDeriv f i Df)
    (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x) (hf_nn : ∀ x, 0 ≤ f x) :
    MemLp (fun x => splitV r ![g x, h x, f x]) 2 volume ∧
    IsWeakDeriv (fun x => splitV r ![g x, h x, f x]) i (splitVDeriv r g h f Dg Dh Df) := by
  let u : Fin 3 → (Fin n → ℝ) → ℝ := ![g, h, f]
  let v : Fin 3 → (Fin n → ℝ) → ℝ := ![Dg, Dh, Df]
  have hu : ∀ m : Fin 3, MemLp (u m) 2 volume := fun m => by
    fin_cases m; exact hg; exact hh; exact hf
  have hv : ∀ m : Fin 3, IsWeakDeriv (u m) i (v m) := fun m => by
    fin_cases m; exact hDg; exact hDh; exact hDf
  have hp_eq : ∀ x : Fin n → ℝ, (fun m : Fin 3 => u m x) = ![g x, h x, f x] := by
    intro x; ext m; fin_cases m <;> rfl
  have hp_nn : ∀ x : Fin n → ℝ, IsNonneg3 ![g x, h x, f x] := fun x => ⟨hg_nn x, hh_nn x, hf_nn x⟩
  have hst_g := stampacchia_zero_of_nonneg hn hg hDg hg_nn
  have hst_h := stampacchia_zero_of_nonneg hn hh hDh hh_nn
  have hst_f := stampacchia_zero_of_nonneg hn hf hDf hf_nn
  -- Approximating weak derivative sequence from splitVReg r (1/(k+1))
  let Wk : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    ∑ m : Fin 3, fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x] (Pi.single m 1) * v m x
  have hFactA : ∀ k : ℕ,
      MemLp (fun x => splitVReg r (1 / (k + 1 : ℝ)) ![g x, h x, f x]) 2 volume ∧
      IsWeakDeriv (fun x => splitVReg r (1 / (k + 1 : ℝ)) ![g x, h x, f x]) i (Wk k) := by
    intro k
    have hA := isWeakDeriv_comp_contDiff hn
      (contDiff_splitVReg r (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
      (splitVReg_zero r (by positivity)) (by norm_num : (0 : ℝ) ≤ 49)
      (abs_partial_splitVReg_le r (by positivity)) hu hv
    simpa only [hp_eq, Wk] using hA
  have hWk_tend_ae : ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ => Wk k x) atTop (𝓝 (splitVDeriv r g h f Dg Dh Df x)) := by
    filter_upwards [hst_g, hst_h, hst_f] with x hxg hxh hxf
    have hterm : ∀ m : Fin 3,
        Tendsto (fun k : ℕ =>
          fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x] (Pi.single m 1) * v m x)
          atTop (𝓝 (if splitRsq ![g x, h x, f x] = 0 then 0
            else fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single m 1) * v m x)) := by
      intro m
      by_cases hzm : u m x = 0
      · have hvm : v m x = 0 := by
          fin_cases m
          · exact hxg hzm
          · exact hxh hzm
          · exact hxf hzm
        simp [hvm]
      · have hpos_m : 0 < (![g x, h x, f x] : Fin 3 → ℝ) m := by
          fin_cases m
          · exact lt_of_le_of_ne (hg_nn x) (Ne.symm hzm)
          · exact lt_of_le_of_ne (hh_nn x) (Ne.symm hzm)
          · exact lt_of_le_of_ne (hf_nn x) (Ne.symm hzm)
        have hRne : splitRsq ![g x, h x, f x] ≠ 0 := by
          unfold splitRsq
          fin_cases m
          · simp only [Matrix.cons_val_zero] at hpos_m ⊢; positivity
          · simp only [Matrix.cons_val_one] at hpos_m ⊢; positivity
          · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hpos_m ⊢; positivity
        rw [if_neg hRne]
        exact (tendsto_partial_splitVReg r (hp_nn x) m hpos_m).mul_const (v m x)
    have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
    have hWk_eq : (fun k : ℕ => Wk k x) = fun k : ℕ =>
        (fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x] (Pi.single 0 1) * v 0 x +
         fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x] (Pi.single 1 1) * v 1 x) +
        fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x] (Pi.single 2 1) * v 2 x := by
      ext k; simp only [Wk, Fin.sum_univ_three]
    rw [hWk_eq]
    have hlim_eq :
        ((if splitRsq ![g x, h x, f x] = 0 then 0
          else fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * v 0 x) +
         (if splitRsq ![g x, h x, f x] = 0 then 0
          else fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * v 1 x)) +
        (if splitRsq ![g x, h x, f x] = 0 then 0
          else fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * v 2 x) =
        splitVDeriv r g h f Dg Dh Df x := by
      unfold splitVDeriv
      split_ifs <;> simp [v]
    rwa [hlim_eq] at hsum
  have hV_memLp : MemLp (fun x => splitV r ![g x, h x, f x]) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => splitV r ![g x, h x, f x]) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hFactA k).1.aestronglyMeasurable)
        (Eventually.of_forall fun x => tendsto_splitVReg r (hp_nn x))
    have hdom : MemLp (fun x => |f x|) 2 volume := hf.norm
    refine hdom.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (splitV_nonneg r (hp_nn x)), abs_of_nonneg (hf_nn x)]
    have hsq := splitV_sq_sum (hp_nn x)
    have h1 : (splitV r ![g x, h x, f x]) ^ 2 ≤ (f x) ^ 2 := by
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hsq
      match r with
      | 0 => linarith [sq_nonneg (splitV 1 ![g x, h x, f x])]
      | 1 => linarith [sq_nonneg (splitV 0 ![g x, h x, f x])]
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (splitV_nonneg r (hp_nn x)), Real.sqrt_sq (hf_nn x)] at h2
  have hW_memLp : MemLp (splitVDeriv r g h f Dg Dh Df) 2 volume := by
    have hm : AEStronglyMeasurable (splitVDeriv r g h f Dg Dh Df) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hFactA k).2.1.aestronglyMeasurable) hWk_tend_ae
    have hdom : MemLp (fun x => 49 * (|Dg x| + |Dh x| + |Df x|)) 2 volume :=
      ((hDg.1.norm.add hDh.1.norm).add hDf.1.norm).const_mul 49
    refine hdom.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    unfold splitVDeriv
    split_ifs with h0
    · rw [abs_zero]; positivity
    · have hpos : IsPos3 ![g x, h x, f x] :=
        ⟨hp_nn x, lt_of_le_of_ne (splitRsq_nonneg _) (Ne.symm h0)⟩
      have b0 := abs_partial_splitV_le r hpos 0
      have b1 := abs_partial_splitV_le r hpos 1
      have b2 := abs_partial_splitV_le r hpos 2
      have t0 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x| ≤ 49 * |Dg x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right b0 (abs_nonneg _)
      have t1 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x| ≤ 49 * |Dh x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
      have t2 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x| ≤ 49 * |Df x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right b2 (abs_nonneg _)
      have htri1 := abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x +
         fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x)
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x)
      have htri2 := abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x)
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x)
      linarith
  refine ⟨hV_memLp, hW_memLp, fun φ hφ_sm hφ_supp => ?_⟩
  let dφ : (Fin n → ℝ) → ℝ := fun x => fderiv ℝ φ x (Pi.single i 1)
  have hdφ_cont : Continuous dφ := (hφ_sm.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφ_supp : HasCompactSupport dφ := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_supp.isCompact ?_
    intro x hx
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne; exact hy (subset_closure hne)
    have hfd : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    exact hx (by simp [dφ, hfd])
  have hφ_memLp : MemLp φ 2 volume := hφ_sm.continuous.memLp_of_hasCompactSupport hφ_supp
  have hdφ_memLp : MemLp dφ 2 volume := hdφ_cont.memLp_of_hasCompactSupport hdφ_supp
  -- LHS convergence by DCT
  have hLHS : Tendsto (fun k : ℕ =>
      ∫ x, splitVReg r (1 / (k + 1 : ℝ)) ![g x, h x, f x] * dφ x)
      atTop (𝓝 (∫ x, splitV r ![g x, h x, f x] * dφ x)) := by
    let bound : (Fin n → ℝ) → ℝ := fun x => 49 * (|g x| + |h x| + |f x|) * |dφ x|
    have hbound_int : Integrable bound volume :=
      (((hg.norm.add hh.norm).add hf.norm).const_mul 49).integrable_mul hdφ_memLp.norm
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k; exact (hFactA k).1.aestronglyMeasurable.mul hdφ_cont.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hlin := abs_sub_le_of_partial_le
        (contDiff_splitVReg r (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
        (abs_partial_splitVReg_le r (by positivity)) ![g x, h x, f x] 0
      rw [splitVReg_zero r (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)), sub_zero] at hlin
      simpa using hlin
    · refine Eventually.of_forall fun x => (tendsto_splitVReg r (hp_nn x)).mul_const (dφ x)
  -- RHS convergence by DCT
  have hRHS : Tendsto (fun k : ℕ => ∫ x, Wk k x * φ x)
      atTop (𝓝 (∫ x, splitVDeriv r g h f Dg Dh Df x * φ x)) := by
    let bound : (Fin n → ℝ) → ℝ := fun x => 49 * (|Dg x| + |Dh x| + |Df x|) * |φ x|
    have hbound_int : Integrable bound volume :=
      (((hDg.1.norm.add hDh.1.norm).add hDf.1.norm).const_mul 49).integrable_mul hφ_memLp.norm
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro k; exact (hFactA k).2.1.aestronglyMeasurable.mul hφ_sm.continuous.aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |Wk k x|
          ≤ ∑ m : Fin 3, |fderiv ℝ (splitVReg r (1 / (k + 1 : ℝ))) ![g x, h x, f x]
              (Pi.single m 1) * v m x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m : Fin 3, 49 * |v m x| := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_partial_splitVReg_le r (by positivity) _ m)
              (abs_nonneg _)
        _ = 49 * (|Dg x| + |Dh x| + |Df x|) := by simp [Fin.sum_univ_three, v]; ring
    · filter_upwards [hWk_tend_ae] with x hx
      exact hx.mul_const (φ x)
  have hEq : ∀ k : ℕ,
      ∫ x, splitVReg r (1 / (k + 1 : ℝ)) ![g x, h x, f x] * dφ x = - ∫ x, Wk k x * φ x :=
    fun k => (hFactA k).2.2 φ hφ_sm hφ_supp
  exact tendsto_nhds_unique hLHS (by simpa only [hEq] using hRHS.neg)

/-- Strong `L²` convergence of weak derivatives `D_i(v_r(g, h, f_k)) → D_i(v_r(g, h, f))`. -/
lemma tendsto_eLpNorm_splitVDeriv {n : ℕ} (hn : 1 ≤ n) (r : Fin 2) {i : Fin n}
    {g h f Dg Dh Df : (Fin n → ℝ) → ℝ}
    {fSeq DfSeq : ℕ → (Fin n → ℝ) → ℝ}
    (hg : MemLp g 2 (volume : Measure (Fin n → ℝ)))
    (hh : MemLp h 2 (volume : Measure (Fin n → ℝ)))
    (hf : MemLp f 2 (volume : Measure (Fin n → ℝ)))
    (hfSeq : ∀ k, MemLp (fSeq k) 2 volume)
    (hDg : IsWeakDeriv g i Dg) (hDh : IsWeakDeriv h i Dh) (hDf : IsWeakDeriv f i Df)
    (hDfSeq : ∀ k, IsWeakDeriv (fSeq k) i (DfSeq k))
    (hg_nn : ∀ x, 0 ≤ g x) (hh_nn : ∀ x, 0 ≤ h x) (hf_nn : ∀ x, 0 ≤ f x)
    (hfSeq_nn : ∀ k x, 0 ≤ fSeq k x)
    (hsq_eq : ∀ x, (f x) ^ 2 = (g x) ^ 2 + (h x) ^ 2)
    (hf_tend : Tendsto (fun k => eLpNorm (fun x => fSeq k x - f x) 2 volume) atTop (𝓝 0))
    (hDf_tend : Tendsto (fun k => eLpNorm (fun x => DfSeq k x - Df x) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k =>
      eLpNorm (fun x =>
        splitVDeriv r g h (fSeq k) Dg Dh (DfSeq k) x - splitVDeriv r g h f Dg Dh Df x) 2 volume)
      atTop (𝓝 0) := by
  let W : ℕ → (Fin n → ℝ) → ℝ := fun k => splitVDeriv r g h (fSeq k) Dg Dh (DfSeq k)
  let W₀ : (Fin n → ℝ) → ℝ := splitVDeriv r g h f Dg Dh Df
  have hW_memLp : ∀ k, MemLp (W k) 2 volume := fun k =>
    (isWeakDeriv_splitV hn r hg hh (hfSeq k) hDg hDh (hDfSeq k) hg_nn hh_nn (hfSeq_nn k)).2.1
  have hW₀_memLp : MemLp W₀ 2 volume :=
    (isWeakDeriv_splitV hn r hg hh hf hDg hDh hDf hg_nn hh_nn hf_nn).2.1
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  -- Apply fast-subsequence majorant lemma to the 2-element family (fSeq ∘ ns, DfSeq ∘ ns)
  let fam : Bool → ℕ → (Fin n → ℝ) → ℝ := fun b k => if b then DfSeq (ns k) else fSeq (ns k)
  let fam₀ : Bool → (Fin n → ℝ) → ℝ := fun b => if b then Df else f
  have hfam_memLp : ∀ b k, MemLp (fam b k) 2 volume := fun b k => by
    cases b
    · exact hfSeq (ns k)
    · exact (hDfSeq (ns k)).1
  have hfam₀_memLp : ∀ b, MemLp (fam₀ b) 2 volume := fun b => by
    cases b
    · exact hf
    · exact hDf.1
  have hfam_tend : ∀ b, Tendsto (fun k => eLpNorm (fun x => fam b k x - fam₀ b x) 2 volume)
      atTop (𝓝 0) := fun b => by
    cases b
    · exact hf_tend.comp hns
    · exact hDf_tend.comp hns
  obtain ⟨ms, M, _, hM_memLp, hM_tend, hM_dom⟩ :=
    exists_subseq_ae_tendsto_dom fam fam₀ hfam_memLp hfam₀_memLp hfam_tend
  refine ⟨ms, ?_⟩
  have hst_g := stampacchia_zero_of_nonneg hn hg hDg hg_nn
  have hst_h := stampacchia_zero_of_nonneg hn hh hDh hh_nn
  have hst_f := stampacchia_zero_of_nonneg hn hf hDf hf_nn
  -- Prove ∫ (W (ns (ms j)) x - W₀ x)² → 0 by DCT
  let D : (Fin n → ℝ) → ℝ := fun x =>
    49 * (|Dg x| + |Dh x| + M true x) + 49 * (|Dg x| + |Dh x| + |Df x|)
  have hD_memLp : MemLp D 2 volume :=
    (((hDg.1.norm.add hDh.1.norm).add (hM_memLp true)).const_mul 49).add
      (((hDg.1.norm.add hDh.1.norm).add hDf.1.norm).const_mul 49)
  have hD2_int : Integrable (fun x => (D x) ^ 2) volume := by
    simpa [sq, Pi.mul_def] using hD_memLp.integrable_mul hD_memLp
  have hW_bound : ∀ k x, |W k x| ≤ 49 * (|Dg x| + |Dh x| + |DfSeq k x|) := by
    intro k x
    unfold W splitVDeriv
    split_ifs with h0
    · rw [abs_zero]; positivity
    · have hpos : IsPos3 ![g x, h x, fSeq k x] :=
        ⟨⟨hg_nn x, hh_nn x, hfSeq_nn k x⟩, lt_of_le_of_ne (splitRsq_nonneg _) (Ne.symm h0)⟩
      have t0 : |fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 0 1) * Dg x| ≤ 49 * |Dg x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 0) (abs_nonneg _)
      have t1 : |fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 1 1) * Dh x| ≤ 49 * |Dh x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 1) (abs_nonneg _)
      have t2 : |fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 2 1) * DfSeq k x| ≤ 49 * |DfSeq k x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 2) (abs_nonneg _)
      linarith [abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 0 1) * Dg x +
         fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 1 1) * Dh x)
        (fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 2 1) * DfSeq k x),
        abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 0 1) * Dg x)
        (fderiv ℝ (splitV r) ![g x, h x, fSeq k x] (Pi.single 1 1) * Dh x)]
  have hW₀_bound : ∀ x, |W₀ x| ≤ 49 * (|Dg x| + |Dh x| + |Df x|) := by
    intro x
    unfold W₀ splitVDeriv
    split_ifs with h0
    · rw [abs_zero]; positivity
    · have hpos : IsPos3 ![g x, h x, f x] :=
        ⟨⟨hg_nn x, hh_nn x, hf_nn x⟩, lt_of_le_of_ne (splitRsq_nonneg _) (Ne.symm h0)⟩
      have t0 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x| ≤ 49 * |Dg x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 0) (abs_nonneg _)
      have t1 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x| ≤ 49 * |Dh x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 1) (abs_nonneg _)
      have t2 : |fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x| ≤ 49 * |Df x| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_partial_splitV_le r hpos 2) (abs_nonneg _)
      linarith [abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x +
         fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x)
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x),
        abs_add_le
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x)
        (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x)]
  have hint_tend : Tendsto (fun j : ℕ => ∫ x, (W (ns (ms j)) x - W₀ x) ^ 2) atTop (𝓝 0) := by
    have h0_int : ∫ _ : Fin n → ℝ, (0 : ℝ) = 0 := by simp
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence (fun x => (D x) ^ 2) ?_ hD2_int ?_ ?_
    · intro j
      exact ((hW_memLp (ns (ms j))).aestronglyMeasurable.sub hW₀_memLp.aestronglyMeasurable).pow 2
    · intro j
      filter_upwards [hM_dom true] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |W (ns (ms j)) x - W₀ x| ≤ D x := by
        have hdom_j : |DfSeq (ns (ms j)) x| ≤ M true x := hx j
        have h2 := hW_bound (ns (ms j)) x
        have h3 := hW₀_bound x
        have h4 : |W (ns (ms j)) x - W₀ x| ≤ |W (ns (ms j)) x| + |W₀ x| := abs_sub _ _
        simp only [D]; linarith
      calc (W (ns (ms j)) x - W₀ x) ^ 2 = |W (ns (ms j)) x - W₀ x| ^ 2 := (sq_abs _).symm
        _ ≤ (D x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    · filter_upwards [hM_tend false, hM_tend true, hst_g, hst_h, hst_f] with x hfx hDfx hxg hxh hxf
      have hW_pt : Tendsto (fun j : ℕ => W (ns (ms j)) x) atTop (𝓝 (W₀ x)) := by
        by_cases hfz : f x = 0
        · have hsq0 : (g x) ^ 2 + (h x) ^ 2 = 0 := by
            have := hsq_eq x; rw [hfz] at this; linarith
          have hgz : g x = 0 := by nlinarith [sq_nonneg (h x)]
          have hhz : h x = 0 := by nlinarith [sq_nonneg (g x)]
          have hDgz : Dg x = 0 := hxg hgz
          have hDhz : Dh x = 0 := hxh hhz
          have hDfz : Df x = 0 := hxf hfz
          have hW0_zero : W₀ x = 0 := by
            unfold W₀ splitVDeriv; simp [hDgz, hDhz, hDfz]
          rw [hW0_zero]
          refine squeeze_zero_norm (a := fun j => 49 * |DfSeq (ns (ms j)) x|) ?_ ?_
          · intro j
            rw [Real.norm_eq_abs]
            simpa [hDgz, hDhz] using hW_bound (ns (ms j)) x
          · have hDf0 : Tendsto (fun j => |DfSeq (ns (ms j)) x|) atTop (𝓝 0) := by
              have h1 := (continuous_abs.continuousAt.tendsto).comp hDfx
              simpa [Function.comp_def, fam, fam₀, hDfz] using h1
            simpa using hDf0.const_mul 49
        · have hfpos : 0 < f x := lt_of_le_of_ne (hf_nn x) (Ne.symm hfz)
          have hpos : IsPos3 ![g x, h x, f x] := by
            refine ⟨⟨hg_nn x, hh_nn x, hf_nn x⟩, ?_⟩
            unfold splitRsq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; positivity
          have hp_tend : Tendsto (fun j : ℕ => (![g x, h x, fSeq (ns (ms j)) x] : Fin 3 → ℝ))
              atTop (𝓝 ![g x, h x, f x]) := by
            rw [tendsto_pi_nhds]
            intro m
            fin_cases m
            · exact tendsto_const_nhds
            · exact tendsto_const_nhds
            · simpa [fam, fam₀] using hfx
          have hfd_tend : ∀ m : Fin 3,
              Tendsto (fun j : ℕ =>
                fderiv ℝ (splitV r) ![g x, h x, fSeq (ns (ms j)) x] (Pi.single m 1))
                atTop (𝓝 (fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single m 1))) := fun m =>
            (((contDiffAt_splitV r hpos).continuousAt_fderiv (by simp)).clm_apply
              continuousAt_const).tendsto.comp hp_tend
          have hsum_tend : Tendsto (fun j : ℕ =>
              fderiv ℝ (splitV r) ![g x, h x, fSeq (ns (ms j)) x] (Pi.single 0 1) * Dg x +
              fderiv ℝ (splitV r) ![g x, h x, fSeq (ns (ms j)) x] (Pi.single 1 1) * Dh x +
              fderiv ℝ (splitV r) ![g x, h x, fSeq (ns (ms j)) x] (Pi.single 2 1) * DfSeq (ns (ms j)) x)
              atTop (𝓝 (W₀ x)) := by
            have hW0_eq : W₀ x =
                fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 0 1) * Dg x +
                fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 1 1) * Dh x +
                fderiv ℝ (splitV r) ![g x, h x, f x] (Pi.single 2 1) * Df x := by
              unfold W₀ splitVDeriv
              rw [if_neg hpos.2.ne']
            rw [hW0_eq]
            exact (((hfd_tend 0).mul_const (Dg x)).add ((hfd_tend 1).mul_const (Dh x))).add
              ((hfd_tend 2).mul (by simpa [fam, fam₀] using hDfx))
          refine hsum_tend.congr' ?_
          have hev_pos : ∀ᶠ j in atTop, 0 < fSeq (ns (ms j)) x :=
            (by simpa [fam, fam₀] using hfx : Tendsto (fun j => fSeq (ns (ms j)) x) atTop (𝓝 (f x))).eventually
              (Ioi_mem_nhds hfpos)
          filter_upwards [hev_pos] with j hj
          have hne : splitRsq ![g x, h x, fSeq (ns (ms j)) x] ≠ 0 := by
            unfold splitRsq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; positivity
          unfold W splitVDeriv
          rw [if_neg hne]
      have hsub := hW_pt.sub_const (W₀ x)
      simpa using hsub.pow 2
  -- Convert ∫ (W_j - W₀)² → 0 into eLpNorm (W_j - W₀) 2 volume → 0
  have heLp_eq : ∀ j : ℕ,
      eLpNorm (fun x => W (ns (ms j)) x - W₀ x) 2 volume =
        (ENNReal.ofReal (∫ x, (W (ns (ms j)) x - W₀ x) ^ 2)) ^ (1 / 2 : ℝ) := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat]
    congr 1
    have hint : Integrable (fun x => (W (ns (ms j)) x - W₀ x) ^ 2) volume := by
      have hm := (hW_memLp (ns (ms j))).sub hW₀_memLp
      simpa [sq, Pi.mul_def] using hm.integrable_mul hm
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ) = (2 : ℕ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have heLp_tend : Tendsto (fun j =>
      (ENNReal.ofReal (∫ x, (W (ns (ms j)) x - W₀ x) ^ 2)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_tend)
    simpa [Function.comp_def, ENNReal.ofReal_zero] using h1
  refine heLp_tend.congr fun j => (heLp_eq j).symm

/-- Invariance of `IsWeakDeriv` under a.e. equality of `u`. -/
lemma isWeakDeriv_congr_left {n : ℕ} {u₁ u₂ v : (Fin n → ℝ) → ℝ} {i : Fin n}
    (h : u₁ =ᵐ[volume] u₂) (hv : IsWeakDeriv u₁ i v) : IsWeakDeriv u₂ i v := by
  refine ⟨hv.1, fun φ hφ_sm hφ_supp => ?_⟩
  rw [← hv.2 φ hφ_sm hφ_supp]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

end MO311481

theorem OMA.solution : type_of% @OMA.S_mo_311481.main := by
  intro n hn f g h hf_H1 hg_H1 hh_H1 hf_nn hg_nn hh_nn hsq_ae fSeq hfSeq_nn hfSeq_tend
  -- Replace f, g, h, fSeq by pointwise non-negative a.e.-equal representatives
  let g' : (Fin n → ℝ) → ℝ := fun x => max (g x) 0
  let h' : (Fin n → ℝ) → ℝ := fun x => max (h x) 0
  let f' : (Fin n → ℝ) → ℝ := fun x => Real.sqrt ((g' x) ^ 2 + (h' x) ^ 2)
  let fSeq' : ℕ → (Fin n → ℝ) → ℝ := fun k x => |fSeq k x|
  have hg'_nn : ∀ x, 0 ≤ g' x := fun x => le_max_right _ _
  have hh'_nn : ∀ x, 0 ≤ h' x := fun x => le_max_right _ _
  have hf'_nn : ∀ x, 0 ≤ f' x := fun x => Real.sqrt_nonneg _
  have hfSeq'_nn : ∀ k x, 0 ≤ fSeq' k x := fun k x => abs_nonneg _
  have hsq' : ∀ x, (f' x) ^ 2 = (g' x) ^ 2 + (h' x) ^ 2 := fun x =>
    Real.sq_sqrt (by positivity)
  have hg_eq : g =ᵐ[volume] g' := by
    filter_upwards [hg_nn] with x hx; exact (max_eq_left hx).symm
  have hh_eq : h =ᵐ[volume] h' := by
    filter_upwards [hh_nn] with x hx; exact (max_eq_left hx).symm
  have hf_eq : f =ᵐ[volume] f' := by
    filter_upwards [hf_nn, hg_nn, hh_nn, hsq_ae] with x hfx hgx hhx hsq
    simp only [f', g', h', max_eq_left hgx, max_eq_left hhx]
    rw [← hsq, Real.sqrt_sq hfx]
  have hfSeq_eq : ∀ k, fSeq k =ᵐ[volume] fSeq' k := fun k => by
    filter_upwards [hfSeq_nn k] with x hx; exact (abs_of_nonneg hx).symm
  have hg'_memLp : MemLp g' 2 volume := hg_H1.1.ae_eq hg_eq
  have hh'_memLp : MemLp h' 2 volume := hh_H1.1.ae_eq hh_eq
  have hf'_memLp : MemLp f' 2 volume := hf_H1.1.ae_eq hf_eq
  have hfSeq'_memLp : ∀ k, MemLp (fSeq' k) 2 volume := fun k =>
    (hfSeq_tend.1 k).ae_eq (hfSeq_eq k)
  have hfSeq'_L2 : Tendsto (fun k => eLpNorm (fun x => fSeq' k x - f' x) 2 volume) atTop (𝓝 0) := by
    refine hfSeq_tend.2.2.1.congr fun k => eLpNorm_congr_ae ?_
    filter_upwards [hfSeq_eq k, hf_eq] with x h1 h2
    rw [h1, h2]
  -- Define gSeq and hSeq via the explicit C¹ splitting map splitV
  let gSeq : ℕ → (Fin n → ℝ) → ℝ := fun k x => MO311481.splitV 0 ![g' x, h' x, fSeq' k x]
  let hSeq : ℕ → (Fin n → ℝ) → ℝ := fun k x => MO311481.splitV 1 ![g' x, h' x, fSeq' k x]
  refine ⟨gSeq, hSeq, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Eventually.of_forall fun x =>
      MO311481.splitV_nonneg 0 ⟨hg'_nn x, hh'_nn x, hfSeq'_nn k x⟩
  · intro k
    refine Eventually.of_forall fun x =>
      MO311481.splitV_nonneg 1 ⟨hg'_nn x, hh'_nn x, hfSeq'_nn k x⟩
  · intro k
    refine Eventually.of_forall fun x => ?_
    have hsum := MO311481.splitV_sq_sum (p := ![g' x, h' x, fSeq' k x])
      ⟨hg'_nn x, hh'_nn x, hfSeq'_nn k x⟩
    simpa [gSeq, hSeq, fSeq', sq_abs] using hsum.symm
  · -- TendstoH1 gSeq g
    have hg_split : ∀ x, MO311481.splitV 0 ![g' x, h' x, f' x] = g' x := fun x =>
      (MO311481.splitV_eq_self (hg'_nn x) (hh'_nn x)).1
    have hgSeq_memLp : ∀ k, MemLp (gSeq k) 2 volume := by
      intro k
      let i0 : Fin n := ⟨0, hn⟩
      obtain ⟨Dg, hDg⟩ := hg_H1.2 i0
      obtain ⟨Dh, hDh⟩ := hh_H1.2 i0
      obtain ⟨DfSeq, _, hDfSeq, _, _⟩ := hfSeq_tend.2.2.2 i0
      exact (MO311481.isWeakDeriv_splitV hn 0 hg'_memLp hh'_memLp (hfSeq'_memLp k)
        (MO311481.isWeakDeriv_congr_left hg_eq hDg)
        (MO311481.isWeakDeriv_congr_left hh_eq hDh)
        (MO311481.isWeakDeriv_congr_left (hfSeq_eq k) (hDfSeq k))
        hg'_nn hh'_nn (hfSeq'_nn k)).1
    refine ⟨hgSeq_memLp, hg_H1.1, ?_, ?_⟩
    · -- L² convergence gSeq k → g via 49-Lipschitz in 3rd variable
      have hle : ∀ k, eLpNorm (fun x => gSeq k x - g x) 2 volume ≤
          (49 : ℝ≥0∞) * eLpNorm (fun x => fSeq' k x - f' x) 2 volume := by
        intro k
        have hcongr : (fun x => gSeq k x - g x) =ᵐ[volume]
            fun x => MO311481.splitV 0 ![g' x, h' x, fSeq' k x] -
              MO311481.splitV 0 ![g' x, h' x, f' x] := by
          filter_upwards [hg_eq] with x hx
          simp [gSeq, hx, hg_split x]
        rw [eLpNorm_congr_ae hcongr]
        have hpw : ∀ x, ‖MO311481.splitV 0 ![g' x, h' x, fSeq' k x] -
            MO311481.splitV 0 ![g' x, h' x, f' x]‖ ≤ 49 * |fSeq' k x - f' x| := fun x => by
          simpa [Real.norm_eq_abs] using MO311481.splitV_lipschitz_third 0
            (hg'_nn x) (hh'_nn x) (hfSeq'_nn k x) (hf'_nn x)
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun x => (49 : ℝ) * |fSeq' k x - f' x|) 2 volume := eLpNorm_mono_real hpw
          _ = ‖(49 : ℝ)‖ₑ * eLpNorm (fun x => |fSeq' k x - f' x|) 2 volume := by
              simpa [Pi.smul_def, smul_eq_mul] using
                eLpNorm_const_smul (49 : ℝ) (fun x => |fSeq' k x - f' x|) 2 volume
          _ = (49 : ℝ≥0∞) * eLpNorm (fun x => fSeq' k x - f' x) 2 volume := by
              rw [show ‖(49 : ℝ)‖ₑ = 49 by rw [Real.enorm_eq_ofReal (by norm_num)]; norm_num]
              congr 1
              exact eLpNorm_norm (fun x => fSeq' k x - f' x)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul hfSeq'_L2 (Or.inr (by norm_num : (49 : ℝ≥0∞) ≠ ⊤)))
        (fun _ => zero_le) hle
    · -- Weak derivative L² convergence for each coordinate i
      intro i
      obtain ⟨Dg, hDg⟩ := hg_H1.2 i
      obtain ⟨Dh, hDh⟩ := hh_H1.2 i
      obtain ⟨DfSeq, Df, hDfSeq, hDf, hDf_tend⟩ := hfSeq_tend.2.2.2 i
      have hDg' := MO311481.isWeakDeriv_congr_left hg_eq hDg
      have hDh' := MO311481.isWeakDeriv_congr_left hh_eq hDh
      have hDf' := MO311481.isWeakDeriv_congr_left hf_eq hDf
      have hDfSeq' : ∀ k, IsWeakDeriv (fSeq' k) i (DfSeq k) := fun k =>
        MO311481.isWeakDeriv_congr_left (hfSeq_eq k) (hDfSeq k)
      refine ⟨fun k => MO311481.splitVDeriv 0 g' h' (fSeq' k) Dg Dh (DfSeq k),
        MO311481.splitVDeriv 0 g' h' f' Dg Dh Df, ?_, ?_, ?_⟩
      · intro k
        exact (MO311481.isWeakDeriv_splitV hn 0 hg'_memLp hh'_memLp (hfSeq'_memLp k)
          hDg' hDh' (hDfSeq' k) hg'_nn hh'_nn (hfSeq'_nn k)).2
      · have hw' := (MO311481.isWeakDeriv_splitV hn 0 hg'_memLp hh'_memLp hf'_memLp
          hDg' hDh' hDf' hg'_nn hh'_nn hf'_nn).2
        have hcomp_eq : (fun x => MO311481.splitV 0 ![g' x, h' x, f' x]) =ᵐ[volume] g := by
          filter_upwards [hg_eq] with x hx; rw [hg_split x, hx]
        exact MO311481.isWeakDeriv_congr_left hcomp_eq hw'
      · exact MO311481.tendsto_eLpNorm_splitVDeriv hn 0 hg'_memLp hh'_memLp hf'_memLp hfSeq'_memLp
          hDg' hDh' hDf' hDfSeq' hg'_nn hh'_nn hf'_nn hfSeq'_nn hsq' hfSeq'_L2 hDf_tend
  · -- TendstoH1 hSeq h
    have hh_split : ∀ x, MO311481.splitV 1 ![g' x, h' x, f' x] = h' x := fun x =>
      (MO311481.splitV_eq_self (hg'_nn x) (hh'_nn x)).2
    have hhSeq_memLp : ∀ k, MemLp (hSeq k) 2 volume := by
      intro k
      let i0 : Fin n := ⟨0, hn⟩
      obtain ⟨Dg, hDg⟩ := hg_H1.2 i0
      obtain ⟨Dh, hDh⟩ := hh_H1.2 i0
      obtain ⟨DfSeq, _, hDfSeq, _, _⟩ := hfSeq_tend.2.2.2 i0
      exact (MO311481.isWeakDeriv_splitV hn 1 hg'_memLp hh'_memLp (hfSeq'_memLp k)
        (MO311481.isWeakDeriv_congr_left hg_eq hDg)
        (MO311481.isWeakDeriv_congr_left hh_eq hDh)
        (MO311481.isWeakDeriv_congr_left (hfSeq_eq k) (hDfSeq k))
        hg'_nn hh'_nn (hfSeq'_nn k)).1
    refine ⟨hhSeq_memLp, hh_H1.1, ?_, ?_⟩
    · have hle : ∀ k, eLpNorm (fun x => hSeq k x - h x) 2 volume ≤
          (49 : ℝ≥0∞) * eLpNorm (fun x => fSeq' k x - f' x) 2 volume := by
        intro k
        have hcongr : (fun x => hSeq k x - h x) =ᵐ[volume]
            fun x => MO311481.splitV 1 ![g' x, h' x, fSeq' k x] -
              MO311481.splitV 1 ![g' x, h' x, f' x] := by
          filter_upwards [hh_eq] with x hx
          simp [hSeq, hx, hh_split x]
        rw [eLpNorm_congr_ae hcongr]
        have hpw : ∀ x, ‖MO311481.splitV 1 ![g' x, h' x, fSeq' k x] -
            MO311481.splitV 1 ![g' x, h' x, f' x]‖ ≤ 49 * |fSeq' k x - f' x| := fun x => by
          simpa [Real.norm_eq_abs] using MO311481.splitV_lipschitz_third 1
            (hg'_nn x) (hh'_nn x) (hfSeq'_nn k x) (hf'_nn x)
        calc eLpNorm _ 2 volume
            ≤ eLpNorm (fun x => (49 : ℝ) * |fSeq' k x - f' x|) 2 volume := eLpNorm_mono_real hpw
          _ = ‖(49 : ℝ)‖ₑ * eLpNorm (fun x => |fSeq' k x - f' x|) 2 volume := by
              simpa [Pi.smul_def, smul_eq_mul] using
                eLpNorm_const_smul (49 : ℝ) (fun x => |fSeq' k x - f' x|) 2 volume
          _ = (49 : ℝ≥0∞) * eLpNorm (fun x => fSeq' k x - f' x) 2 volume := by
              rw [show ‖(49 : ℝ)‖ₑ = 49 by rw [Real.enorm_eq_ofReal (by norm_num)]; norm_num]
              congr 1
              exact eLpNorm_norm (fun x => fSeq' k x - f' x)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using ENNReal.Tendsto.const_mul hfSeq'_L2 (Or.inr (by norm_num : (49 : ℝ≥0∞) ≠ ⊤)))
        (fun _ => zero_le) hle
    · intro i
      obtain ⟨Dg, hDg⟩ := hg_H1.2 i
      obtain ⟨Dh, hDh⟩ := hh_H1.2 i
      obtain ⟨DfSeq, Df, hDfSeq, hDf, hDf_tend⟩ := hfSeq_tend.2.2.2 i
      have hDg' := MO311481.isWeakDeriv_congr_left hg_eq hDg
      have hDh' := MO311481.isWeakDeriv_congr_left hh_eq hDh
      have hDf' := MO311481.isWeakDeriv_congr_left hf_eq hDf
      have hDfSeq' : ∀ k, IsWeakDeriv (fSeq' k) i (DfSeq k) := fun k =>
        MO311481.isWeakDeriv_congr_left (hfSeq_eq k) (hDfSeq k)
      refine ⟨fun k => MO311481.splitVDeriv 1 g' h' (fSeq' k) Dg Dh (DfSeq k),
        MO311481.splitVDeriv 1 g' h' f' Dg Dh Df, ?_, ?_, ?_⟩
      · intro k
        exact (MO311481.isWeakDeriv_splitV hn 1 hg'_memLp hh'_memLp (hfSeq'_memLp k)
          hDg' hDh' (hDfSeq' k) hg'_nn hh'_nn (hfSeq'_nn k)).2
      · have hw' := (MO311481.isWeakDeriv_splitV hn 1 hg'_memLp hh'_memLp hf'_memLp
          hDg' hDh' hDf' hg'_nn hh'_nn hf'_nn).2
        have hcomp_eq : (fun x => MO311481.splitV 1 ![g' x, h' x, f' x]) =ᵐ[volume] h := by
          filter_upwards [hh_eq] with x hx; rw [hh_split x, hx]
        exact MO311481.isWeakDeriv_congr_left hcomp_eq hw'
      · exact MO311481.tendsto_eLpNorm_splitVDeriv hn 1 hg'_memLp hh'_memLp hf'_memLp hfSeq'_memLp
          hDg' hDh' hDf' hDfSeq' hg'_nn hh'_nn hf'_nn hfSeq'_nn hsq' hfSeq'_L2 hDf_tend

