import OMAStatements.S_mo_251030
import Mathlib
open OMA.S_mo_251030
theorem OMA.solution : type_of% @OMA.S_mo_251030.main := by
  constructor
  · intro A D T c h k x
    unfold average
    linarith [h x, k x]
  · let A : Couple := ⟨2, by decide, ![1,1], ![4,16], by intro i; fin_cases i <;> norm_num, by intro i; fin_cases i <;> norm_num⟩
    refine ⟨A, ?_⟩
    rintro ⟨F,h,k⟩
    let B : V A →ₗ[ℝ] V A →ₗ[ℝ] V A := LinearMap.mk₂ ℝ (fun x y : Fin 2 → ℝ => ![0,x 0 * y 0]) (by intros; ext i; fin_cases i <;> simp [add_mul]) (by intros; ext i; fin_cases i <;> simp [mul_assoc]) (by intros; ext i; fin_cases i <;> simp [mul_add]) (by intros; ext i; fin_cases i <;> simp [mul_left_comm])
    specialize k A A A B 1
    have hw : ∀ x y, wt A.w (B x y) ≤ 1 * wt A.w x * wt A.w y := by
      intro x y
      simp [A,wt,B,Fin.sum_univ_two,abs_mul]
      exact mul_le_mul (by linarith [abs_nonneg (x 1)]) (by linarith [abs_nonneg (y 1)]) (abs_nonneg _) (by positivity)
    have hv : ∀ x y, wt A.v (B x y) ≤ 1 * wt A.v x * wt A.v y := by
      intro x y
      simp [A,wt,B,Fin.sum_univ_two,abs_mul]
      calc
        _ = (4 * |x 0|) * (4 * |y 0|) := by ring
        _ ≤ _ := mul_le_mul (by linarith [abs_nonneg (x 1)]) (by linarith [abs_nonneg (y 1)]) (by positivity) (by positivity)
    have z := k hw hv ![1,0] ![1,0]
    rw [h] at z
    norm_num [average,A,wt,B,Fin.sum_univ_two] at z
    change (∑ i : Fin 2, (![1,1] i : ℝ) * |![0,1] i| + ∑ i : Fin 2, (![4,16] i : ℝ) * |![0,1] i|) / 2 ≤ ((∑ i : Fin 2, (![1,1] i : ℝ) * |![1,0] i| + ∑ i : Fin 2, (![4,16] i : ℝ) * |![1,0] i|) / 2) * ((∑ i : Fin 2, (![1,1] i : ℝ) * |![1,0] i| + ∑ i : Fin 2, (![4,16] i : ℝ) * |![1,0] i|) / 2) at z
    norm_num [Fin.sum_univ_two] at z
