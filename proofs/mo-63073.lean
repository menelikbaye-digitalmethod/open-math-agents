import OMAStatements.S_mo_63073

/-!
# Proof of MO 63073

Proves `OMA.S_mo_63073.main`: entrywise domination `P i j ≤ Q i j` implies `value n P ≤ value n Q`
by monotonicity of `iSup`, `iInf`, `EReal` coercion, and finite sums with nonnegative simplex weights.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63073.main := by
  intro n P Q hPQ
  refine iSup_mono fun x => iInf_mono fun y => ?_
  rw [EReal.coe_le_coe_iff]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hPQ i j) (x.2.1 i)) (y.2.1 j)
