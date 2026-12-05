import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3

-- Step Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R3
-- Use exp(-2t) <= 1/(1+2t) <= 1-t on [0,1/2], then exp(-2 Σ x_j) = Π exp(-2 x_j) <= Π (1 - x_j).

open SimpleGraph Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3.H1 := by
  intro K I Γ p x hΓ hx hp i hi
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-2 * t) ≤ 1 - t := by
    intro t ht0 ht1
    have h1 : 2 * t + 1 ≤ Real.exp (2 * t) := Real.add_one_le_exp (2 * t)
    have h2 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-2 * t) := Real.exp_pos _
    nlinarith
  calc p i ≤ x i * Real.exp (-2 * ∑ j ∈ Γ i, x j) := hp i hi
    _ ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
      apply mul_le_mul_of_nonneg_left _ (hx i hi).1
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le)
      intro j hj
      have hjI := hΓ i hi hj
      exact key (x j) (hx j hjI).1 (hx j hjI).2
