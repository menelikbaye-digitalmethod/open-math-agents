import OMAStatements.S_mo_397531

-- @AndrewG179 proved the stage expansion. Function extensionality eliminates the auxiliary stage vector.
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_397531.main := by
  intro n a b c t h x v f K X V
  have expand (w : Fin n → ℝ) :
      x + h * (∑ i, w i * (v + h * ∑ j, a i j * K j)) =
      x + h * (∑ i, w i) * v + h^2 * ∑ j, (∑ i, w i * a i j) * K j := by
    simp_rw [mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm (f := fun i j => w i * (h * (a i j * K j)))]
    simp_rw [mul_sum, sq, mul_assoc, mul_left_comm, mul_comm, add_assoc]
    simp only [mul_add, mul_sum]
  simp_rw [← funext_iff]
  simp [expand]
