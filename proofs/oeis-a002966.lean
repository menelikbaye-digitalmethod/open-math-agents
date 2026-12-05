import OMAStatements.S_oeis_a002966

-- The two sets coincide: over ℚ each product over univ.erase i is P * (1 / x i) with P the full product, and P > 0.
theorem OMA.solution : type_of% @OMA.S_oeis_a002966.main := fun _ _ =>
  congrArg Set.ncard <| Set.ext fun x => and_congr_right fun _ => and_congr_right fun hp => by
  have : 0 < (∏ i, x i : ℚ) := Finset.prod_pos fun _ _ => by simp [hp]
  have h (i) : (∏ j ∈ Finset.univ.erase i, x j : ℚ) = (∏ i, x i : ℚ) * (1 / x i : ℚ) := by
    field_simp [(hp i).ne']; simp [Finset.prod_erase_mul]
  qify [h, ← Finset.mul_sum]
  constructor <;> intro <;> nlinarith
