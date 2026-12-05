import OMAStatements.S_mo_343927
import Mathlib

open scoped BigOperators
open OMA.S_mo_343927

private lemma sbd {n : ℕ} (s : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i ∈ s, |v i| ≤ Real.sqrt s.card * ‖v‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => 1) fun i => |v i|
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_343927.main := by
  classical
  refine ⟨3, by norm_num, fun n x x₀ hx h₀ hne hrat => ?_⟩
  have hx0 := norm_pos_iff.mpr hx
  have h00 := norm_pos_iff.mpr h₀
  have hd0 := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let r := oneNorm x₀ / ‖x₀‖
  let s := support x₀
  have hr0 : 0 ≤ r := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg _)
  have hr : r ≤ Real.sqrt s.card := (div_le_iff₀ h00).mpr <| by
    have hss : (∑ i ∈ s, |x₀ i|) = oneNorm x₀ := by
      unfold s support oneNorm; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : x₀ i = 0 <;> simp [h]
    exact hss ▸ sbd s x₀
  have htri : oneNorm (x - x₀) ≤ oneNorm x - oneNorm x₀ + 2 * ∑ i ∈ s, |(x - x₀) i| := by
    unfold oneNorm s support
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    change |x i - x₀ i| ≤ |x i| - |x₀ i| + 2 * if x₀ i ≠ 0 then |x i - x₀ i| else 0
    by_cases h : x₀ i = 0; · simp [h]
    simp only [h, ne_eq, not_false_eq_true, ite_true]
    have ht := abs_sub_le (x₀ i) (x i) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at ht; linarith
  have hdiff : oneNorm x - oneNorm x₀ ≤ r * ‖x - x₀‖ :=
    calc oneNorm x - oneNorm x₀ ≤ r * ‖x‖ - r * ‖x₀‖ :=
          sub_le_sub ((div_le_iff₀ hx0).mp hrat) (div_mul_cancel₀ _ h00.ne').le
      _ = r * (‖x‖ - ‖x₀‖) := (mul_sub ..).symm
      _ ≤ r * ‖x - x₀‖ := mul_le_mul_of_nonneg_left (norm_sub_norm_le x x₀) hr0
  refine (div_le_iff₀ hd0).mpr (htri.trans ?_)
  linarith [hdiff.trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)), sbd s (x - x₀)]
