import OMAReductions.R_oeis_a087666_R1_H3_R1
import Mathlib
-- Credit: @josephabickel
open OMA.S_oeis_a087666 Real

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  intro hC
  obtain ⟨C, hC⟩ := hC
  refine ⟨sqrt (C : ℝ) + 1, by positivity, ?_⟩
  intro n hn
  have hint :
      ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ) :=
    hC n hn
  have hcast :
      (∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ) =
        ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ) : ℤ) := by
    simp [Int.cast_sum, Int.cast_sub, Int.cast_mul]
  have hsqle :
      |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ^ 2 ≤ (C : ℝ) * n := by
    rw [hcast, ← Int.cast_abs, ← Int.cast_pow, sq_abs]
    exact_mod_cast hint
  have habs :
      |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤
        sqrt ((C : ℝ) * n) := by
    have ha : 0 ≤ |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| := abs_nonneg _
    have hb : 0 ≤ (C : ℝ) * n := by positivity
    have : |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ^ 2 ≤
        (sqrt ((C : ℝ) * n)) ^ 2 := by
      rwa [sq_sqrt hb]
    exact (sq_le_sq₀ ha (sqrt_nonneg _)).mp this
  have hmul : sqrt ((C : ℝ) * n) = sqrt (C : ℝ) * sqrt (n : ℝ) :=
    sqrt_mul (Nat.cast_nonneg C) _
  have hle : sqrt (C : ℝ) * sqrt (n : ℝ) ≤ (sqrt (C : ℝ) + 1) * sqrt (n : ℝ) := by
    nlinarith [sqrt_nonneg (C : ℝ), sqrt_nonneg (n : ℝ)]
  rw [hmul] at habs
  exact habs.trans hle
