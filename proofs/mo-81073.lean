import OMAStatements.S_mo_81073

/-!
Proof of `mo-81073`: rounding the coordinates `t i` to `round (t i)` gives a
vector difference bounded in norm by `(∑ i, ‖b i‖) / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81073.main := by
  intro V _ _ n b t
  refine ⟨fun i => round (t i), ?_⟩
  calc
    ‖∑ i : Fin n, (t i - (round (t i) : ℝ)) • b i‖
        ≤ ∑ i : Fin n, ‖(t i - (round (t i) : ℝ)) • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |t i - (round (t i) : ℝ)| * ‖b i‖ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, (1 / 2 : ℝ) * ‖b i‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (abs_sub_round (t i)) (norm_nonneg (b i))
    _ = (∑ i : Fin n, ‖b i‖) / 2 := by
      rw [← Finset.mul_sum]
      ring
