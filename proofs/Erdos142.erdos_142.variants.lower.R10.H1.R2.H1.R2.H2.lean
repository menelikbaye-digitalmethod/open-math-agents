import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2

/-! Proof of Erdos142.erdos_142.variants.lower.R10.H1.R2.H1.R2.H2. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H2

open Real

theorem h2_93181 :
    ∀ x : ℕ, log ((x + 1 : ℕ) : ℝ) ^ 3 - log (x : ℝ) ^ 3 ≤
      10 * ((Nat.log2 x : ℝ) + 1) ^ 2 / 2 ^ Nat.log2 x := by
  intro x
  by_cases hx : x = 0
  · subst hx
    simp
  have hlo : 2 ^ Nat.log2 x ≤ x := Nat.log2_self_le hx
  have hhi : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  have hx1_pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
  have hb_nonneg : 0 ≤ log (x : ℝ) := Real.log_nonneg hx_ge1
  have hba : log (x : ℝ) ≤ log ((x + 1 : ℕ) : ℝ) :=
    Real.log_le_log hx_pos (by push_cast; linarith)
  have hlog2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have ha_le : log ((x + 1 : ℕ) : ℝ) ≤ (Nat.log2 x : ℝ) + 1 := by
    have hx1_le : ((x + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 x + 1) := by
      exact_mod_cast (show x + 1 ≤ 2 ^ (Nat.log2 x + 1) by omega)
    calc log ((x + 1 : ℕ) : ℝ) ≤ log ((2 : ℝ) ^ (Nat.log2 x + 1)) := Real.log_le_log hx1_pos hx1_le
      _ = ((Nat.log2 x + 1 : ℕ) : ℝ) * log 2 := Real.log_pow 2 (Nat.log2 x + 1)
      _ ≤ ((Nat.log2 x : ℝ) + 1) * 1 := by
          push_cast
          exact mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (Nat.log2 x : ℝ) + 1 := mul_one _
  have hdiff : log ((x + 1 : ℕ) : ℝ) - log (x : ℝ) ≤ 1 / (2 : ℝ) ^ Nat.log2 x := by
    have h1 : log ((x + 1 : ℕ) : ℝ) - log (x : ℝ) = log (((x + 1 : ℕ) : ℝ) / (x : ℝ)) :=
      (Real.log_div hx1_pos.ne' hx_pos.ne').symm
    have h2 : log (((x + 1 : ℕ) : ℝ) / (x : ℝ)) ≤ ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : ((x + 1 : ℕ) : ℝ) / (x : ℝ) - 1 = 1 / (x : ℝ) := by
      push_cast; field_simp; ring
    have h4 : (2 : ℝ) ^ Nat.log2 x ≤ (x : ℝ) := by exact_mod_cast hlo
    have h5 : 1 / (x : ℝ) ≤ 1 / (2 : ℝ) ^ Nat.log2 x :=
      one_div_le_one_div_of_le (by positivity) h4
    linarith
  set a : ℝ := log ((x + 1 : ℕ) : ℝ)
  set b : ℝ := log (x : ℝ)
  set m : ℝ := (Nat.log2 x : ℝ) + 1
  have hquad : a ^ 2 + a * b + b ^ 2 ≤ 3 * m ^ 2 := by nlinarith
  have hfact : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hfact]
  calc (a - b) * (a ^ 2 + a * b + b ^ 2)
      ≤ (1 / (2 : ℝ) ^ Nat.log2 x) * (3 * m ^ 2) :=
        mul_le_mul hdiff hquad (by nlinarith) (by positivity)
    _ = 3 * m ^ 2 / (2 : ℝ) ^ Nat.log2 x := by ring
    _ ≤ 10 * m ^ 2 / (2 : ℝ) ^ Nat.log2 x := by
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)


end OMA.P_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R10_H1_R2_H1_R2_H2.h2_93181
