import OMAReductions.R_oeis_a337455_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a337455_R1.H1 := by
  unfold OMA.R_oeis_a337455_R1.H1
  rintro ⟨C, N, hN⟩
  refine ⟨(C : ℝ) + (((Finset.range N).sup OMA.S_oeis_a337455.a : ℕ) : ℝ), fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : (1 : ℝ) ≤ (n : ℝ) := hn'
  have hM0 : (0 : ℝ) ≤ (((Finset.range N).sup OMA.S_oeis_a337455.a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  by_cases h : N ≤ n
  · have h1 : (OMA.S_oeis_a337455.a n : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hN n h
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr ht)]
  · push_neg at h
    have h1 : OMA.S_oeis_a337455.a n ≤ (Finset.range N).sup OMA.S_oeis_a337455.a := Finset.le_sup (Finset.mem_range.mpr h)
    have h1' : (OMA.S_oeis_a337455.a n : ℝ) ≤ (((Finset.range N).sup OMA.S_oeis_a337455.a : ℕ) : ℝ) := by exact_mod_cast h1
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr ht), mul_nonneg hC0 (le_trans zero_le_one ht)]
