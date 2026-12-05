import OMAStatements.S_mo_496319
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_496319.main := by
  intro I instF instD S hS x hx
  have hc : (0:ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hne : (S.card : ℝ) ≠ 0 := ne_of_gt hc
  have hsum : (∑ i, (if i ∈ S then 1/(S.card:ℝ) else 0)) = 1 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  refine ⟨fun i => if i ∈ S then 1/(S.card:ℝ) else 0, ?_, hsum, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ S
    · simp only [h, if_true]; positivity
    · simp [h]
  · intro i hi; simp [hi]
  · intro i hi; simp [hi]
  · calc (1:ℝ) = ∑ i, (if i ∈ S then 1/(S.card:ℝ) else 0) := hsum.symm
      _ ≤ ∑ i, (if i ∈ S then 1/(S.card:ℝ) else 0) * OMA.S_mo_496319.score S x i := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : i ∈ S
        · simp only [h, if_true, OMA.S_mo_496319.score]
          have h1 : (1:ℝ) ≤ ∏ j ∈ S.erase i, x j := by
            calc (1:ℝ) = ∏ j ∈ S.erase i, (1:ℝ) := by simp
              _ ≤ ∏ j ∈ S.erase i, x j :=
                Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j _ => hx j)
          have h2 : (0:ℝ) ≤ 1/(S.card:ℝ) := by positivity
          nlinarith
        · simp [h]
