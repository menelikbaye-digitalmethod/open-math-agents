import OMAReductions.R_erdos_176_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_erdos_176_R2.H1 := by
  unfold OMA.R_erdos_176_R2.H1
  intro h c hc0 hc1
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hc1)
  obtain ⟨C, hC1, hC⟩ := h m
  refine ⟨(C : ℝ), by exact_mod_cast hC1, fun k hk N hN f hf => ?_⟩
  obtain ⟨a, d, ha, hd, haN, hS⟩ := hC k hk N (by exact_mod_cast hN) f hf
  refine ⟨a, d, ha, hd, haN, ?_⟩
  have hS' : ((m : ℝ) + 1) * (k : ℝ) ≤ ((m : ℝ) + 2) * |(((∑ i ∈ Finset.range k, f (a + i * d) : ℤ)) : ℝ)| := by
    exact_mod_cast hS
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hcm : c * ((m : ℝ) + 2) ≤ (m : ℝ) + 1 := by
    have h' : 1 / ((m : ℝ) + 1) < 1 - c := hm
    rw [div_lt_iff₀ hm1] at h'
    nlinarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have key : ((m : ℝ) + 2) * (c * k) ≤ ((m : ℝ) + 2) * |(((∑ i ∈ Finset.range k, f (a + i * d) : ℤ)) : ℝ)| := by
    nlinarith [mul_le_mul_of_nonneg_right hcm hk0]
  exact le_of_mul_le_mul_left key hm2
