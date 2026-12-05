import OMAStatements.S_mo_289174
import Mathlib

open MeasureTheory Set
open scoped BigOperators

namespace Mo289174Proof

theorem main :
    (∀ (μ : Measure (Icc (0 : ℝ) 1)) [IsProbabilityMeasure μ]
      (S : Set (Icc (0 : ℝ) 1)), MeasurableSet S →
        (∫ x in S, (x : ℝ) ∂μ) ^ 2 / (μ S).toReal ≤ ∫ x, (x : ℝ) ^ 2 ∂μ) ∧
    (∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (w x : ℕ → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
        (∑ i ∈ Finset.range n, w i) = 1 ∧
        0 < (∑ i ∈ Finset.range n, w i * x i ^ 2) ∧
        ∀ S : Finset ℕ, S ⊆ Finset.range n →
          (∑ i ∈ S, w i * x i) ^ 2 / (∑ i ∈ S, w i) <
            c * (∑ i ∈ Finset.range n, w i * x i ^ 2)) := by
  constructor
  · intro μ _ S _
    let I := Icc (0 : ℝ) 1
    let v : I → ℝ := Subtype.val
    have hv : Continuous v := continuous_subtype_val
    have hv0 (x : I) : 0 ≤ v x := x.property.1
    have hv1 (x : I) : v x ≤ 1 := x.property.2
    have hLp : MemLp v (ENNReal.ofReal 2) (μ.restrict S) :=
      MemLp.of_bound hv.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_of_nonneg (hv0 z)] using hv1 z)
    have hInt : Integrable (fun x => v x ^ 2) μ := by
      apply memLp_one_iff_integrable.mp
      exact MemLp.of_bound (hv.pow 2).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (hv0 z) (hv1 z))
    have hConj : Real.HolderConjugate 2 2 := by
      rw [Real.holderConjugate_iff]
      norm_num
    have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hConj
      (Filter.Eventually.of_forall hv0) (Filter.Eventually.of_forall fun _ => zero_le_one)
      hLp (memLp_const (1 : ℝ))
    have hSqrt :
        (∫ x in S, v x ∂μ) ≤
          Real.sqrt (∫ x in S, v x ^ 2 ∂μ) * Real.sqrt (μ S).toReal := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hHolder
      simpa [Real.rpow_two, Measure.restrict_apply_univ, measureReal_def] using hHolder
    have hSq : (∫ x in S, v x ∂μ) ^ 2 ≤
        (∫ x in S, v x ^ 2 ∂μ) * (μ S).toReal := by
      have h := pow_le_pow_left₀ (integral_nonneg hv0) hSqrt 2
      rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt ENNReal.toReal_nonneg] at h
    have hRestrict : (∫ x in S, v x ^ 2 ∂μ) ≤ ∫ x, v x ^ 2 ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => sq_nonneg _) hInt
    change (∫ x in S, v x ∂μ) ^ 2 / (μ S).toReal ≤ ∫ x, v x ^ 2 ∂μ
    by_cases hZero : (μ S).toReal = 0
    · rw [hZero, div_zero]
      exact integral_nonneg (fun _ => sq_nonneg _)
    · have hPos : 0 < (μ S).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hZero)
      exact ((div_le_iff₀ hPos).2 hSq).trans hRestrict
  · intro c hc
    obtain ⟨k, hk⟩ := exists_nat_gt (4 / c)
    let n : ℕ := k + 1
    have hn : 0 < n := Nat.succ_pos k
    let Z : ℝ := ∑ i ∈ Finset.range n, ((2 : ℝ) ^ i) ^ 2
    have hZ : 0 < Z := by
      have h := Finset.single_le_sum (f := fun i : ℕ => ((2 : ℝ) ^ i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_range.mpr hn)
      norm_num at h
      exact zero_lt_one.trans_le h
    let w (i : ℕ) : ℝ := ((2 : ℝ) ^ i) ^ 2 / Z
    let x (i : ℕ) : ℝ := ((2 : ℝ) ^ i)⁻¹
    have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; positivity
    have hx (i : ℕ) : x i ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ x i ∧ x i ≤ 1
      refine ⟨by dsimp [x]; positivity, ?_⟩
      dsimp [x]
      rw [← one_div]
      exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have hwx (i : ℕ) : w i * x i = (2 : ℝ) ^ i / Z := by
      dsimp [w, x]
      field_simp [hZ.ne', show (2 : ℝ) ^ i ≠ 0 by positivity]
    have hwx2 (i : ℕ) : w i * x i ^ 2 = 1 / Z := by
      dsimp [w, x]
      field_simp [hZ.ne', show (2 : ℝ) ^ i ≠ 0 by positivity]
    have hNorm : (∑ i ∈ Finset.range n, w i) = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self hZ.ne'
    have hMoment : (∑ i ∈ Finset.range n, w i * x i ^ 2) = (n : ℝ) / Z := by
      simp [hwx2, div_eq_mul_inv]
    have hRatio :
        (4 : ℝ) / Z < c * ((n : ℝ) / Z) := by
      rw [← mul_div_assoc]
      apply div_lt_div_of_pos_right _ hZ
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_succ k
      have h := (div_lt_iff₀ hc).mp (hk.trans_le hkn)
      simpa [mul_comm] using h
    refine ⟨n, w, x, hw, hx, hNorm, hMoment.symm ▸ div_pos (by exact_mod_cast hn) hZ, ?_⟩
    intro S _
    rw [hMoment]
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm : m ∈ S := Finset.max'_mem _ _
      have hDen : ((2 : ℝ) ^ m) ^ 2 / Z ≤ ∑ i ∈ S, w i :=
        Finset.single_le_sum (fun i _ => hw i) hm
      have hDenPos : 0 < ∑ i ∈ S, w i := lt_of_lt_of_le (by positivity) hDen
      have hNum : (∑ i ∈ S, w i * x i) ≤ ((2 : ℝ) ^ m * 2) / Z := by
        simp only [hwx, ← Finset.sum_div]
        apply div_le_div_of_nonneg_right _ hZ.le
        have hSub : S ⊆ Finset.range (m + 1) := fun i hi =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S i hi))
        calc
          _ ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _ => by positivity)
          _ ≤ _ := by
            rw [geom_sum_eq (x := (2 : ℝ)) (by norm_num), pow_succ]
            linarith
      have hNumPos : 0 ≤ ∑ i ∈ S, w i * x i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hx i).1
      have hLE : (∑ i ∈ S, w i * x i) ^ 2 / (∑ i ∈ S, w i) ≤ 4 / Z := by
        apply (div_le_iff₀ hDenPos).2
        calc
          _ ≤ (((2 : ℝ) ^ m * 2) / Z) ^ 2 := pow_le_pow_left₀ hNumPos hNum 2
          _ = (4 / Z) * (((2 : ℝ) ^ m) ^ 2 / Z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)
      exact hLE.trans_lt hRatio
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using (show 0 < (4 : ℝ) / Z by positivity).trans hRatio

end Mo289174Proof

theorem OMA.solution : type_of% @OMA.S_mo_289174.main := Mo289174Proof.main
