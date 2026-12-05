import OMAReductions.R_Erdos1086_erdos_1086_variants_raz_sharir_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2.H1 := by
  unfold OMA.R_Erdos1086_erdos_1086_variants_raz_sharir_R2.H1
  rintro ⟨C, hC⟩
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ ((9 : ℝ)⁻¹)) (Filter.Eventually.of_forall fun n => ?_)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hg0 : (0 : ℝ) ≤ (Erdos1086.g n : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
  have h9 : (Erdos1086.g n : ℝ) ^ 9 ≤ (C : ℝ) * (n : ℝ) ^ 20 := by exact_mod_cast hC n
  have key : ((C : ℝ) * (n : ℝ) ^ 20) ^ ((9 : ℝ)⁻¹) = (C : ℝ) ^ ((9 : ℝ)⁻¹) * (n : ℝ) ^ (20 / 9 : ℝ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg _) (pow_nonneg hn0 _), ← Real.rpow_natCast (n : ℝ) 20,
      ← Real.rpow_mul hn0]
    norm_num [div_eq_mul_inv]
  calc (Erdos1086.g n : ℝ) = ((Erdos1086.g n : ℝ) ^ 9) ^ ((9 : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hg0]; norm_num
    _ ≤ ((C : ℝ) * (n : ℝ) ^ 20) ^ ((9 : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h9 (by norm_num)
    _ = _ := key
