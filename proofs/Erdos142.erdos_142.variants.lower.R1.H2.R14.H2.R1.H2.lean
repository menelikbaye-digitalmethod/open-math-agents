import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R1
-- Credit: @futurum-dev

/-! Take c = (2m + 1) / (2m) and i >= 2m(m + 1). Then j >= 2m, so j (2m + 1) <= 2 i, i.e. m j c <= i, and
(log N)^c <= (2^(m j))^c = 2^(m j c) <= 2^i. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1.H2 := by
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2m : (0 : ℝ) < 2 * m := by linarith
  have hc : (1 : ℝ) < (2 * m + 1) / (2 * m) := by
    rw [one_lt_div h2m]
    linarith
  refine ⟨(2 * m + 1) / (2 * m), hc, ?_⟩
  refine Filter.eventually_atTop.mpr ⟨2 * m * (m + 1), ?_⟩
  intro i hi j N hN h1 h2 h3
  have hj : 2 * m ≤ j := by
    have h5 : (m + 1) * (2 * m) ≤ (m + 1) * j := by
      calc (m + 1) * (2 * m) = 2 * m * (m + 1) := by ring
        _ ≤ i := hi
        _ ≤ (m + 1) * j := h1
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  have hjN : j * (2 * m + 1) ≤ 2 * i := by nlinarith
  have hexp : ((m * j : ℕ) : ℝ) * ((2 * m + 1) / (2 * m)) ≤ (i : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ h2m]
    have h4 : ((j * (2 * m + 1) : ℕ) : ℝ) ≤ ((2 * i : ℕ) : ℝ) := by exact_mod_cast hjN
    push_cast at h4 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h4 hm'.le]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hL : Real.log (N : ℝ) ≤ (2 : ℝ) ^ (m * j) := (Real.log_le_iff_le_exp hN').mpr h3
  calc Real.log (N : ℝ) ^ ((2 * (m : ℝ) + 1) / (2 * m))
      ≤ ((2 : ℝ) ^ (m * j)) ^ ((2 * (m : ℝ) + 1) / (2 * m)) :=
        Real.rpow_le_rpow hL0 hL (le_of_lt (lt_trans one_pos hc))
    _ = (2 : ℝ) ^ (((m * j : ℕ) : ℝ) * ((2 * m + 1) / (2 * m))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((i : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = (2 : ℝ) ^ i := Real.rpow_natCast 2 i
