import OMAReductions.R_Erdos400_erdos_400_parts_i_R1_H2_R1
import Mathlib

-- Step Erdos400.erdos_400.parts.i.R1.H2.R1.H1: hypothesis H1 of reduction Erdos400.erdos_400.parts.i.R1.H2.R1

/-!
Bridge to little-o. Given `ε > 0`, take `m = ⌈1 / ε⌉ + 1`, so `ε m > 1`. For `x ≥ X ≥ 2` the
hypothesis gives `m S(x) ≤ x log x` with `x log x > 0`, hence `0 ≤ S(x) / (x log x) < ε`.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos400_erdos_400_parts_i_R1_H2_R1.H1
  intro h k hk candidate levels obstructed losses
  have hb : ∀ m : ℕ, 1 ≤ m → ∃ X : ℕ, 2 ≤ X ∧ ∀ x : ℕ, X ≤ x →
      (m : ℝ) * ((∑ n ∈ Finset.Icc 1 x, losses n : ℕ) : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) :=
    h k hk
  clear_value candidate levels obstructed losses
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X, hX2, hX⟩ := hb (⌈1 / ε⌉₊ + 1) (by omega)
  refine ⟨X, fun x hx => ?_⟩
  have hxpos : (2 : ℝ) ≤ x := by exact_mod_cast (le_trans hX2 hx)
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hden : 0 < (x : ℝ) * Real.log x := by positivity
  have hS := hX x hx
  rw [Nat.cast_sum] at hS
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 x, (losses n : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hm : 1 / ε < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hεm : 1 < ε * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hε] at hm; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hden]
  rcases hS0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith [mul_lt_mul_of_pos_right hεm hpos, mul_le_mul_of_nonneg_left hS hε.le]
