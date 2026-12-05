import OMAReductions.R_Erdos147_erdos_147_variants_janzer_conjecture_R3
import Mathlib

open Filter Asymptotics SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos147_erdos_147_variants_janzer_conjecture_R3.H1 := by
  intro hcore r hr ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨q, H, hq, hreg, C, N₀, hb⟩ := hcore r hr (m + 1) (Nat.succ_pos m)
  refine ⟨q, H, hq, hreg, ?_⟩
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hNp : (0 : ℝ) < n := by linarith
  have hF0 : (0 : ℝ) ≤ (extremalNumber n H : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hF0, Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)]
  set a : ℝ := 2 - 2 / (r : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((n : ℝ) ^ a) ^ (r * (m + 1)) * (n : ℝ) ^ (2 * (m + 1)) =
      (n : ℝ) ^ (2 * r * (m + 1) + r) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ a), ← Real.rpow_mul hNp.le,
      ← Real.rpow_natCast (n : ℝ) (2 * (m + 1)), ← Real.rpow_add hNp,
      ← Real.rpow_natCast (n : ℝ) (2 * r * (m + 1) + r)]
    congr 1
    rw [ha]
    push_cast
    field_simp
    ring
  have hb' : (extremalNumber n H : ℝ) ^ (r * (m + 1)) * (n : ℝ) ^ (2 * (m + 1)) ≤
      (C : ℝ) ^ (r * (m + 1)) * (n : ℝ) ^ (2 * r * (m + 1) + r) := by
    exact_mod_cast hb n hN0
  have hpos2 : (0 : ℝ) < (n : ℝ) ^ (2 * (m + 1)) := by positivity
  have hroot : (extremalNumber n H : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ a := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (by positivity) (by positivity : r * (m + 1) ≠ 0)
    have h3 := mul_lt_mul_of_pos_right h2 hpos2
    rw [mul_pow, mul_assoc, e] at h3
    linarith
  have hmono : (n : ℝ) ^ a ≤ (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [ha]; linarith)
  calc (extremalNumber n H : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ a := hroot
    _ ≤ (C : ℝ) * (n : ℝ) ^ (2 - 2 / (r : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
