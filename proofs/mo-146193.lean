import OMAStatements.S_mo_146193
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace OMA.S_mo_146193

private theorem abs_orthogonal_entry_le_one {n : ℕ} (q : Orthogonal n) (i j : Fin n) :
    |q.val i j| ≤ 1 := by
  have hc := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A j j) q.property.1
  have hsum : ∑ a, (q.val a j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, pow_two] using hc
  have hle : (q.val i j) ^ 2 ≤ ∑ a, (q.val a j) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (q.val a j)) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (by simpa only [hsum, one_pow] using hle) zero_le_one

private noncomputable def entryDistance {n : ℕ} (x y : Entry n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |x (j, i) - y (j, i)|

private theorem tracePairing_sub_le {n : ℕ} (q : Orthogonal n) (x y : Entry n → ℝ) :
    tracePairing q x - tracePairing q y ≤ entryDistance x y := by
  simp only [tracePairing, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_apply, star_trivial, asMatrix, Matrix.of_apply, ← Finset.sum_sub_distrib, ← mul_sub,
    entryDistance]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_orthogonal_entry_le_one q j i)

private theorem bddAbove_tracePairing {n : ℕ} (x : Entry n → ℝ) :
    BddAbove (range (fun q : Orthogonal n => tracePairing q x)) := by
  refine ⟨entryDistance x 0, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hzero : asMatrix (0 : Entry n → ℝ) = 0 := by
    ext i j
    rfl
  have hz : tracePairing q 0 = 0 := by simp [tracePairing, hzero]
  simpa only [hz, sub_zero] using tracePairing_sub_le q x 0

private theorem singularSum_sub_le {n : ℕ} (x y : Entry n → ℝ) :
    singularSum x - singularSum y ≤ entryDistance x y := by
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro q
  have hq : tracePairing q y ≤ singularSum y := le_ciSup (bddAbove_tracePairing y) q
  exact ((sub_le_iff_le_add).mp (tracePairing_sub_le q x y)).trans (add_le_add_right hq _)

private theorem abs_singularSum_sub_le {n : ℕ} (x y : Entry n → ℝ) :
    |singularSum x - singularSum y| ≤ entryDistance x y := by
  apply abs_le.2
  refine ⟨?_, singularSum_sub_le x y⟩
  have h := singularSum_sub_le y x
  have hd : entryDistance y x = entryDistance x y := by
    simp only [entryDistance, abs_sub_comm]
  rw [hd] at h
  linarith

private theorem continuous_singularSum (n : ℕ) : Continuous (singularSum (n := n)) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun y => entryDistance y x) ?_ ?_
  · intro y
    rw [Real.dist_eq]
    exact abs_singularSum_sub_le y x
  · have hc : Continuous (fun y => entryDistance y x) := by
      unfold entryDistance
      fun_prop
    have hx : entryDistance x x = 0 := by simp [entryDistance]
    exact hx ▸ hc.continuousAt

private theorem tracePairing_of_svd {n : ℕ} (x : Entry n → ℝ) (q u v : Orthogonal n)
    (s : Fin n → ℝ) (hx : asMatrix x = u.val * Matrix.diagonal s * star v.val) :
    tracePairing q x = ∑ i, (star v * star q * u).val i i * s i := by
  rw [tracePairing, hx, ← mul_assoc, ← mul_assoc, Matrix.trace_mul_comm]
  simp [← mul_assoc, Matrix.trace, Matrix.mul_diagonal, Unitary.coe_star]

/-- The variational trace norm equals the sum of the diagonal entries in any SVD. -/
theorem singularSum_eq_of_svd {n : ℕ} (x : Entry n → ℝ) (u v : Orthogonal n)
    (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hx : asMatrix x = u.val * Matrix.diagonal s * star v.val) :
    singularSum x = ∑ i, s i := by
  apply le_antisymm
  · apply ciSup_le
    intro q
    rw [tracePairing_of_svd x q u v s hx]
    refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hs i) ?_
    exact (le_abs_self _).trans (abs_orthogonal_entry_le_one (star v * star q * u) i i)
  · have h := le_ciSup (bddAbove_tracePairing x) (u * star v)
    have hq : star v * star (u * star v) * u = 1 := by
      simp only [star_mul, star_star]
      rw [← mul_assoc, Unitary.star_mul_self, one_mul, Unitary.star_mul_self]
    rw [tracePairing_of_svd x (u * star v) u v s hx, hq] at h
    simpa [singularSum] using h

private theorem scale_tendsto : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private noncomputable def roundDown {n : ℕ} (k : ℕ) (x : Entry n → ℝ) : Entry n → ℤ :=
  fun i => ⌊((k : ℝ) + 1) * x i⌋

private noncomputable def cell {n : ℕ} (k : ℕ) (z : Entry n → ℤ) : Set (Entry n → ℝ) :=
  Set.pi univ fun i => interval k (z i)

private theorem measurableSet_cell {n : ℕ} (k : ℕ) (z : Entry n → ℤ) :
    MeasurableSet (cell k z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem mem_cell_iff {n k : ℕ} {z : Entry n → ℤ} {x : Entry n → ℝ} :
    x ∈ cell k z ↔ roundDown k x = z := by
  have hd : 0 < (k : ℝ) + 1 := by positivity
  rw [funext_iff]
  simp only [cell, Set.mem_pi, mem_univ, forall_true_left, interval, mem_Ico, roundDown]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, div_le_iff₀ hd, lt_div_iff₀ hd, mul_comm (x i)]

private theorem eventually_roundDown_mem_grid {n : ℕ} (x : Entry n → ℝ) :
    ∀ᶠ k : ℕ in atTop, roundDown k x ∈ grid n k := by
  have he : ∀ᶠ k : ℕ in atTop, ∀ i : Entry n, |x i| ≤ (k : ℝ) + 1 :=
    eventually_all.2 fun i => scale_tendsto.eventually (eventually_ge_atTop |x i|)
  filter_upwards [he] with k hk
  have hd : 0 ≤ (k : ℝ) + 1 := by positivity
  rw [grid, Fintype.mem_piFinset]
  intro i
  have hi := abs_le.mp (hk i)
  have h₁ : -((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) * x i := by
    calc
      -((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) * (-((k : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi.1 hd
  have h₂ : ((k : ℝ) + 1) * x i ≤ ((k : ℝ) + 1) ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hi.2 hd
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    push_cast
    exact h₁
  · apply (Int.cast_le (R := ℝ)).mp
    push_cast
    exact (Int.floor_le _).trans h₂

private theorem roundDown_error {n : ℕ} (k : ℕ) (x : Entry n → ℝ) (i : Entry n) :
    |corner k (roundDown k x) i - x i| ≤ ((k : ℝ) + 1)⁻¹ := by
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hlow : corner k (roundDown k x) i ≤ x i := by
    apply (div_le_iff₀ hd).2
    rw [mul_comm (x i)]
    exact Int.floor_le _
  rw [abs_of_nonpos (sub_nonpos.mpr hlow), neg_sub]
  have hf := Int.lt_floor_add_one (((k : ℝ) + 1) * x i)
  change x i - (↑⌊((k : ℝ) + 1) * x i⌋ : ℝ) / ((k : ℝ) + 1) ≤ _
  rw [← one_div, sub_div' (ne_of_gt hd), div_le_div_iff_of_pos_right hd]
  linarith only [hf, mul_comm (x i) ((k : ℝ) + 1)]

private theorem corner_singularSum_error {n : ℕ} (k : ℕ) (x : Entry n → ℝ) :
    |singularSum (corner k (roundDown k x)) - singularSum x| ≤ slack n k := by
  apply (abs_singularSum_sub_le _ _).trans
  calc
    entryDistance (corner k (roundDown k x)) x ≤
        ∑ _ : Fin n, ∑ _ : Fin n, ((k : ℝ) + 1)⁻¹ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => roundDown_error k x (j, i)
    _ = slack n k := by simp [slack, div_eq_mul_inv, pow_two, mul_assoc]

private noncomputable def cellWeight {n : ℕ} (t : ℝ) (k : ℕ) (z : Entry n → ℤ) :
    (Entry n → ℝ) → ℝ≥0∞ :=
  (cell k z).indicator (fun _ => gridWeight t k z)

private theorem measurable_cellWeight {n : ℕ} (t : ℝ) (k : ℕ) (z : Entry n → ℤ) :
    Measurable (cellWeight t k z) :=
  measurable_const.indicator (measurableSet_cell k z)

private noncomputable def gridFunction (n : ℕ) (t : ℝ) (k : ℕ) (x : Entry n → ℝ) :
    ℝ≥0∞ :=
  ∑ z ∈ grid n k, cellWeight t k z x

private theorem gridFunction_eq {n : ℕ} (t : ℝ) (k : ℕ) (x : Entry n → ℝ) :
    gridFunction n t k x = if roundDown k x ∈ grid n k
      then gridWeight t k (roundDown k x) else 0 := by
  classical
  unfold gridFunction
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (roundDown k x) h]
    · simp [cellWeight, mem_cell_iff]
    · intro z _ hz
      simp [cellWeight, mem_cell_iff, Ne.symm hz]
  · refine Finset.sum_eq_zero fun z hz => ?_
    have hne : roundDown k x ≠ z := fun he => h (he ▸ hz)
    simp [cellWeight, mem_cell_iff, hne]

private instance {μ : ℝ} {v : ℝ≥0} : IsProbabilityMeasure (gaussianLaw μ v) where
  measure_univ := by
    by_cases hv : v = 0
    · simp [gaussianLaw, hv]
    rw [gaussianLaw, if_neg hv, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ENNReal.toReal_eq_one_iff]
    have hfm : AEStronglyMeasurable (gaussianDensity μ v) volume := by
      unfold gaussianDensity
      fun_prop
    have hf : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ gaussianDensity μ v x := ae_of_all _ fun x => by
      unfold gaussianDensity
      positivity
    rw [← integral_eq_lintegral_of_nonneg_ae hf hfm]
    simp only [gaussianDensity, integral_const_mul]
    rw [integral_sub_right_eq_self (μ := volume) (fun a => Real.exp (-a ^ 2 / ((2 : ℝ) * v))) μ]
    simp only [div_eq_inv_mul, mul_inv_rev, mul_neg]
    simp_rw [← neg_mul]
    rw [neg_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul]
    · simp [field]
    · positivity

private theorem gridSum_eq_lintegral (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) (k : ℕ) :
    gridSum n μ v t k = ∫⁻ x, gridFunction n t k x ∂entryLaw n μ v := by
  unfold gridFunction gridSum
  rw [lintegral_finsetSum _ fun z _ => measurable_cellWeight t k z]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [cellWeight, lintegral_indicator_const (measurableSet_cell k z), entryLaw, cell, Measure.pi_pi]

private instance {n : ℕ} {μ : ℝ} {v : ℝ≥0} : IsProbabilityMeasure (entryLaw n μ v) := by
  unfold entryLaw
  infer_instance

private theorem eventually_gridFunction {n : ℕ} (t : ℝ) (x : Entry n → ℝ) :
    ∀ᶠ k : ℕ in atTop, gridFunction n t k x =
      (singularSum ⁻¹' Iic t).indicator (1 : (Entry n → ℝ) → ℝ≥0∞) x := by
  by_cases hx : singularSum x ≤ t
  · filter_upwards [eventually_roundDown_mem_grid x] with k hk
    have he := (abs_le.mp (corner_singularSum_error k x)).2
    have hw : singularSum (corner k (roundDown k x)) ≤ t + slack n k := by linarith
    simp [gridFunction_eq, hk, gridWeight, hw, hx]
  · have hslack : Tendsto (fun k => 2 * slack n k) atTop (𝓝 (0 : ℝ)) := by
      simpa only [slack, div_eq_mul_inv, ← mul_assoc, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp scale_tendsto).const_mul (2 * (n : ℝ) ^ 2)
    have hsmall : ∀ᶠ k : ℕ in atTop, 2 * slack n k < singularSum x - t :=
      hslack.eventually (gt_mem_nhds (sub_pos.mpr (lt_of_not_ge hx)))
    filter_upwards [eventually_roundDown_mem_grid x, hsmall] with k hk hsmall
    have he := (abs_le.mp (corner_singularSum_error k x)).1
    have hw : ¬singularSum (corner k (roundDown k x)) ≤ t + slack n k := by linarith
    simp [gridFunction_eq, hk, gridWeight, hw, hx]

private theorem tendsto_gridSum (n : ℕ) (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    Tendsto (gridSum n μ v t) atTop
      (𝓝 (entryLaw n μ v (singularSum ⁻¹' Iic t))) := by
  have hm := (continuous_singularSum n).measurable
  rw [← lintegral_indicator_one (hm measurableSet_Iic)]
  rw [show gridSum n μ v t = _ from funext (gridSum_eq_lintegral n μ v t)]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
    (fun k => Finset.measurable_fun_sum _ fun z _ => measurable_cellWeight t k z)
    (fun k => ae_of_all _ fun x => ?_) (by simp) (ae_of_all _ fun x => ?_)
  · rw [gridFunction_eq]
    by_cases hk : roundDown k x ∈ grid n k
    · rw [if_pos hk, gridWeight]
      split_ifs <;> simp
    · simp [hk]
  · apply tendsto_const_nhds.congr'
    exact Filter.Eventually.mono (eventually_gridFunction t x) fun _ h => h.symm

end OMA.S_mo_146193

open OMA.S_mo_146193 in
theorem OMA.solution : type_of% @OMA.S_mo_146193.main := by
  intro n μ v t
  have hm := (continuous_singularSum n).measurable
  rw [(tendsto_gridSum n μ v t).liminf_eq, measureReal_def, Measure.map_apply hm measurableSet_Iic]
