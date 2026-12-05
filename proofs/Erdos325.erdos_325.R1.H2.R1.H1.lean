import OMAReductions.R_Erdos325_erdos_325_R1_H2_R1
import Mathlib

/-!
# Erdos325.erdos_325.R1.H2.R1.H1: an integer moment saving gives a power saving

From f(B)^m ≤ A B^(3m-1) take m-th roots: f(B) ≤ A^(1/m) B^(3 - 1/m). So δ = 1/m and C = A^(1/m).
At B = 0 the hypothesis forces f(0) = 0.
-/

theorem OMA.solution : OMA.R_Erdos325_erdos_325_R1_H2_R1.H1 := by
  rintro f ⟨m, A, hm, hf⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmne : m ≠ 0 := by omega
  refine ⟨(m : ℝ)⁻¹, inv_pos.mpr hm0, (A : ℝ) ^ ((m : ℝ)⁻¹), ?_⟩
  intro B
  have hδ : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    have h0 := hf 0
    rw [zero_pow (by omega), mul_zero] at h0
    have : f 0 = 0 := by
      rcases Nat.eq_zero_or_pos (f 0) with h | h
      · exact h
      · exact absurd h0 (Nat.not_le.mpr (pow_pos h m))
    rw [this]
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by linarith)]
    simp
  have hB' := hf B
  have hR : ((f B : ℝ)) ^ m ≤ (A : ℝ) * (B : ℝ) ^ (3 * m - 1) := by exact_mod_cast hB'
  have hroot := Real.rpow_le_rpow (by positivity) hR (le_of_lt (inv_pos.mpr hm0))
  rw [Real.pow_rpow_inv_natCast (by positivity) hmne] at hroot
  rw [Real.mul_rpow (by positivity) (by positivity)] at hroot
  have hexp : ((B : ℝ) ^ (3 * m - 1)) ^ ((m : ℝ)⁻¹) = (B : ℝ) ^ (3 - (m : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  rw [hexp] at hroot
  exact hroot
