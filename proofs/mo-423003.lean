import OMAStatements.S_mo_423003
import Mathlib
open OMA.S_mo_423003
private noncomputable def D : A →ₗ[K] K := LinearMap.fst K K K - LinearMap.snd K K K
private noncomputable def Q : Seminorm K A := normSeminorm K A ⊔ (2 : NNReal) • (normSeminorm K K).comp D
private lemma form (x : A) : Q x = max (max ‖x.1‖ ‖x.2‖) (2 * ‖x.1-x.2‖) := rfl
private lemma bounds (x : A) : ‖x.1‖ ≤ Q x ∧ ‖x.2‖ ≤ Q x ∧ 2 * ‖x.1-x.2‖ ≤ Q x := by rw [form]; exact ⟨(le_max_left ..).trans (le_max_left ..), (le_max_right ..).trans (le_max_left ..), le_max_right ..⟩
theorem OMA.solution : type_of% @OMA.S_mo_423003.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun _ => ⟨continuous_id, denseRange_id⟩, Q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [show (Q : A → ℝ) = _ from funext form]; fun_prop
  · intro x y
    obtain ⟨a,b,c⟩ := bounds x
    obtain ⟨d,e,f⟩ := bounds y
    rw [form (x+y)]
    simp only [Prod.fst_add, Prod.snd_add]
    apply max_le
    · apply max_le <;> apply (IsUltrametricDist.norm_add_le_max _ _).trans <;> apply max_le_max <;> assumption
    · rw [show x.1+y.1-(x.2+y.2) = (x.1-x.2)+(y.1-y.2) by ring]
      calc
        _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (by norm_num)
        _ ≤ _ := by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]; exact max_le_max c f
  · rw [form]; change max (max ‖(1:K)‖ ‖(1:K)‖) (2 * ‖(1:K)-1‖) = 1; norm_num
  · intro x y
    obtain ⟨a,b,c⟩ := bounds x
    obtain ⟨d,e,f⟩ := bounds y
    have h0 := (norm_nonneg x.1).trans a
    rw [form (x*y)]
    simp only [Prod.fst_mul, Prod.snd_mul, norm_mul]
    apply max_le
    · exact max_le (mul_le_mul a d (norm_nonneg _) h0) (mul_le_mul b e (norm_nonneg _) h0)
    · rw [show x.1*y.1-x.2*y.2 = x.1*(y.1-y.2)+(x.1-x.2)*y.2 by ring]
      calc
        _ ≤ 2 * max _ _ := mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) (by norm_num)
        _ ≤ _ := by
          rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2), norm_mul, norm_mul]
          apply max_le
          · calc
              _ = ‖x.1‖ * (2 * ‖y.1-y.2‖) := by ring
              _ ≤ _ := mul_le_mul a f (by positivity) h0
          · rw [← mul_assoc]; exact mul_le_mul c e (norm_nonneg _) h0
  · intro x
    rw [form, Prod.norm_def]
    refine ⟨le_max_left .., max_le ?_ ?_⟩
    · have h := (norm_nonneg x.1).trans (le_max_left ‖x.1‖ ‖x.2‖); linarith
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x.1 (-x.2)
  · rintro ⟨n,h⟩
    have H := h ((1,0) : A)
    rw [form] at H
    change max (max ‖(1:K)‖ ‖(0:K)‖) (2 * ‖(1:K)-0‖) ≤ max ‖(1:K)‖ ‖(0:K)‖ at H
    norm_num at H
