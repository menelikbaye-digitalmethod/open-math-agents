import OMAStatements.S_mo_255857
import Mathlib
open OMA.S_mo_255857
private theorem vanish {d} (a u : Sym d) (r n : ℕ) (h : n < r) :
    (stepOp a u)^[r] (seed u) n = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change -(times u (∑ j ∈ Finset.range n, moyal (j+1) a (((stepOp a u)^[r] (seed u)) (n-1-j)))) = 0
    have H : (∑ j ∈ Finset.range n, moyal (j+1) a (((stepOp a u)^[r] (seed u)) (n-1-j))) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih _ (by omega), map_zero]
    rw [H, map_zero, neg_zero]
private theorem distribute {d} (a u : Sym d) (N n : ℕ) :
    stepOp a u (coeffs a u N) n = ∑ r ∈ Finset.range (N+1), (stepOp a u)^[r+1] (seed u) n := by
  simp only [Function.iterate_succ_apply', stepOp, coeffs, Finset.sum_apply, map_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
private theorem fixedPt {d} (a u : Sym d) (N n : ℕ) (hn : n ≤ N) :
    coeffs a u N n = seed u n + stepOp a u (coeffs a u N) n := by
  rw [distribute, Finset.sum_range_succ, vanish a u (N+1) n (by omega), add_zero]
  simp only [coeffs, Finset.sum_apply, Finset.sum_range_succ', Function.iterate_zero_apply]; abel
theorem OMA.solution : type_of% @OMA.S_mo_255857.main := by
  intro d hd a ha N n hn
  let u := recip a ha
  change (∑ k ∈ Finset.range (n+1), moyal k a (coeffs a u N (n-k))) = _
  rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
  rw [fixedPt a u N n hn]
  apply Subtype.ext; funext z
  change (∑ j ∈ Finset.range n, moyal (j+1) a (coeffs a u N (n-(j+1)))).val z + a.val z * ((seed u n).val z + -(u.val z * (∑ j ∈ Finset.range n, moyal (j+1) a (coeffs a u N (n-1-j))).val z)) = (seed (constSym 1) n).val z
  simp only [Nat.sub_sub, Nat.add_comm 1] at *
  have hu : a.val z * u.val z = 1 := mul_inv_cancel₀ (ha z)
  by_cases h : n = 0
  · simp only [seed, if_pos h]; change _ = (1:ℂ); linear_combination (1 - (∑ j ∈ Finset.range n, moyal (j+1) a (coeffs a u N (n-(j+1)))).val z) * hu
  · simp only [seed, if_neg h]; change _ + _ * (0 + -(_ * _)) = (0:ℂ); rw [zero_add, mul_neg, ← mul_assoc, hu, one_mul, add_neg_cancel]
