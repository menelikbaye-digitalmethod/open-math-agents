import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1

-- Reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H3.R1 of step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R1.H3
-- Credit: @Alewawa

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1

open scoped BigOperators InnerProductSpace

private noncomputable def quartic (t : ℝ) : ℝ :=
  t ^ 2 * (t ^ 2 - 1 / 4)

private noncomputable def negativeWeight (t : ℝ) : ℝ :=
  if t < -(1 / 2) then quartic t else 0

/-- Lower bound for the quartic moment of unit vectors in dimension seven. -/
def H1 : Prop :=
  ∀ (m : ℕ) (x : Fin m → EuclideanSpace ℝ (Fin 7)),
    (∀ i, ‖x i‖ = 1) →
    (m : ℝ) ^ 2 / 84 ≤ ∑ i, ∑ j, quartic ⟪x i, x j⟫_ℝ

/-- Upper bound for the contribution of ordered pairs with inner product below `-1/2`. -/
def H2 : Prop :=
  ∀ x : Fin 127 → EuclideanSpace ℝ (Fin 7),
    (∀ i, ‖x i‖ = 1) →
    (∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1 / 2) →
    (∑ i, ∑ j, negativeWeight ⟪x i, x j⟫_ℝ) ≤ 387 / 4

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1.H3 := by
  intro h1 h2
  rintro ⟨c, hc⟩
  let x : Fin 127 → EuclideanSpace ℝ (Fin 7) := fun i => (1 / 2 : ℝ) • c i
  have hx : ∀ i, ‖x i‖ = 1 := by
    intro i
    change ‖(1 / 2 : ℝ) • c i‖ = 1
    rw [norm_smul, hc.1 i, Real.norm_eq_abs]
    norm_num
  have hsep : ∀ i j, i ≠ j → ⟪x i, x j⟫_ℝ ≤ 1 / 2 := by
    intro i j hij
    have hd : 2 ≤ ‖c i - c j‖ := by
      rw [← dist_eq_norm]
      exact hc.2 i j hij
    have hs : 1 ≤ ‖x i - x j‖ := by
      change 1 ≤ ‖(1 / 2 : ℝ) • c i - (1 / 2 : ℝ) • c j‖
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have he := norm_sub_sq_real (x i) (x j)
    rw [hx i, hx j] at he
    nlinarith [sq_nonneg (‖x i - x j‖ - 1)]
  have hpoint : ∀ i j, quartic ⟪x i, x j⟫_ℝ ≤
      (if i = j then (3 / 4 : ℝ) else 0) + negativeWeight ⟪x i, x j⟫_ℝ := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [real_inner_self_eq_norm_sq, hx i]
      norm_num [quartic, negativeWeight]
    · simp only [if_neg hij, zero_add, negativeWeight]
      split_ifs with ht
      · exact le_rfl
      · have hlo := le_of_not_gt ht
        have hhi := hsep i j hij
        have hsq : ⟪x i, x j⟫_ℝ ^ 2 ≤ 1 / 4 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hsq)
  have hsum :
      (∑ i, ∑ j, quartic ⟪x i, x j⟫_ℝ) ≤
        (127 : ℝ) * (3 / 4) + ∑ i, ∑ j, negativeWeight ⟪x i, x j⟫_ℝ := by
    calc
      _ ≤ ∑ i : Fin 127, ∑ j : Fin 127,
          ((if i = j then (3 / 4 : ℝ) else 0) + negativeWeight ⟪x i, x j⟫_ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
      _ = _ := by
        simp [Finset.sum_add_distrib]
  have hlower := h1 127 x hx
  have hupper := h2 x hx hsep
  norm_num at hlower hsum hupper
  linarith

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1_H3_R1
