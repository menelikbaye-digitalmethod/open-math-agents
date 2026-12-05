import OMAStatements.S_mo_369291
import Mathlib
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_369291.main := by
  intro X _ A ε hε hA f hf m
  let g (i : ℕ) : EuclideanSpace ℝ X := (A ^ i) f
  let tail : ℝ := ∏ i ∈ range m, ε ^ (2 + i)
  have hnorm (i : ℕ) : ‖g i‖ ≤ ε ^ i := by
    induction i with
    | zero => simp [g, hf]
    | succ i ih =>
      simp only [g, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact (A.le_opNorm (g i)).trans (mul_le_mul hA ih (norm_nonneg _) hε)
  have hcoord (i : ℕ) (x : X) : |g i x| ≤ ε ^ i := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (g i) x).trans (hnorm i)
  have hsqrt (i : ℕ) : Real.sqrt (∑ x, |g i x| ^ 2) = ‖g i‖ := by
    simp only [sq_abs, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq_eq_abs, abs_norm]
  have hcs : (∑ x, |g 0 x| * |g 1 x|) ≤ ε := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ
      (fun x => |g 0 x|) (fun x => |g 1 x|)
    rw [hsqrt 0, hsqrt 1] at h
    refine h.trans ?_
    simpa using mul_le_mul (hnorm 0) (hnorm 1) (norm_nonneg (g 1)) (by positivity : 0 ≤ ε ^ 0)
  have htail : 0 ≤ tail :=
    prod_nonneg fun _ _ => pow_nonneg hε _
  have hsplit (x : X) :
      (∏ i ∈ range (m + 2), |g i x|) =
        |g 0 x| * |g 1 x| * ∏ i ∈ range m, |g (2 + i) x| := by
    rw [Nat.add_comm m 2, prod_range_add]
    simp [prod_range_succ]
  have hexp : (∏ i ∈ range (m + 2), ε ^ i) = ε * tail := by
    rw [Nat.add_comm m 2, prod_range_add]
    simp [tail, prod_range_succ]
  calc
    |(∑ x, ∏ i ∈ range (m + 2), g i x)| ≤
        ∑ x, |(∏ i ∈ range (m + 2), g i x)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ (∑ x, |g 0 x| * |g 1 x|) * tail := by
      rw [sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [abs_prod, hsplit]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hcoord (2 + i) x
    _ ≤ ε * tail := mul_le_mul_of_nonneg_right hcs htail
    _ = ε ^ ((m + 2) * (m + 1) / 2) := by
      rw [← hexp, prod_pow_eq_pow_sum, sum_range_id]
      rw [show m + 2 - 1 = m + 1 by omega]
