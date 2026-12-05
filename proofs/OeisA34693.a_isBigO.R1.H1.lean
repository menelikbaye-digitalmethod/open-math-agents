import OMAReductions.R_OeisA34693_a_isBigO_R1
import Mathlib

-- Step OeisA34693.a_isBigO.R1.H1: hypothesis H1 of reduction OeisA34693.a_isBigO.R1
--
-- Proof. For n ≥ 10000 one has log₂ n ≤ 2 log n and log₂(log₂ n) ≤ 3 log log n: each binary
-- logarithm is a real logarithm divided by log 2 > 0.9, and log 2 ≤ log log n. Hence the integer
-- bound a(n) ≤ C.log₂ n.log₂ log₂ n gives a(n) ≤ 6C.log n.log log n, i.e.
-- a = O(log n · log log n) at infinity.

open Filter Asymptotics
open OMA.R_OeisA34693_a_isBigO_R1

theorem OMA.solution : OMA.R_OeisA34693_a_isBigO_R1.H1 := by
  rintro ⟨C, N, hC⟩
  refine Asymptotics.IsBigO.of_bound ((6 : ℝ) * (C : ℝ)) ?_
  filter_upwards [eventually_ge_atTop (max N 10000)] with n hn
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 10000 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn1
  -- (i) log₂ n ≤ 2 log n
  have s1 : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have h := Real.natLog_le_logb n 2
    rw [Real.logb] at h
    calc ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := h
      _ ≤ Real.log (n : ℝ) / (1 / 2) := by gcongr; linarith [Real.log_two_gt_d9]
      _ = 2 * Real.log (n : ℝ) := by ring
  have s1pos : (0 : ℝ) < ((Nat.log 2 n : ℕ) : ℝ) := by
    have h : 2 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega : n ≠ 0)]
      omega
    have h2 : (2 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  -- (ii) log₂(log₂ n) ≤ 2 log(log₂ n) and log(log₂ n) ≤ log 2 + log log n
  have s2 : ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ)
      ≤ 2 * Real.log ((Nat.log 2 n : ℕ) : ℝ) := by
    have h := Real.natLog_le_logb (Nat.log 2 n) 2
    rw [Real.logb] at h
    calc ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ)
        ≤ Real.log ((Nat.log 2 n : ℕ) : ℝ) / Real.log 2 := h
      _ ≤ Real.log ((Nat.log 2 n : ℕ) : ℝ) / (1 / 2) := by
          gcongr; linarith [Real.log_two_gt_d9]
      _ = 2 * Real.log ((Nat.log 2 n : ℕ) : ℝ) := by ring
  have s3 : Real.log ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
    have hmul : Real.log (2 * Real.log (n : ℝ)) = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
      Real.log_mul (by norm_num) (ne_of_gt hlog)
    rw [← hmul]
    exact Real.log_le_log (by linarith) s1
  -- log log n ≥ 2 once n ≥ 10^4 and log 2 ≤ 0.7
  have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    have h8le : Real.log 8 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have hn10 : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h4 : Real.log 10000 = 4 * Real.log 10 := by
    rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have hlog_ge : (8 : ℝ) ≤ Real.log (n : ℝ) := by
    have hmono : Real.log 10000 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn10
    linarith
  have hexp2 : Real.exp 2 ≤ (8 : ℝ) := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hLL : (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    rw [Real.le_log_iff_exp_le hlog]
    linarith
  have s4 : ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) ≤ 3 * Real.log (Real.log (n : ℝ)) := by
    linarith [s2, s3, hLL, Real.log_two_lt_d9]
  -- combine with the integer hypothesis
  have ha : OeisA34693.a n ≤ C * Nat.log 2 n * Nat.log 2 (Nat.log 2 n) := hC n hN
  have ha' : (OeisA34693.a n : ℝ)
      ≤ (C : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) * ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) := by
    have h := ha
    push_cast at h
    exact_mod_cast h
  have hLLpos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (mul_pos hlog hLLpos)]
  calc (OeisA34693.a n : ℝ)
      ≤ (C : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) * ((Nat.log 2 (Nat.log 2 n) : ℕ) : ℝ) := ha'
    _ ≤ (C : ℝ) * (2 * Real.log (n : ℝ)) * (3 * Real.log (Real.log (n : ℝ))) := by gcongr
    _ = ((6 : ℝ) * (C : ℝ)) * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
