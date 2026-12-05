import FormalConjectures.ErdosProblems.«394»
import Mathlib.NumberTheory.Chebyshev

/-!
Chebyshev lower bound for `∑ k ∈ Icc 1 n, Erdos394.t 2 k` via prime summands `t 2 p = p - 1`.
-/

open Finset Filter Asymptotics Nat Chebyshev

theorem OMA.solution : type_of% @Erdos394.erdos_394.variants.lower_bound := by
  have ht2 {p : ℕ} (hp : p.Prime) : Erdos394.t 2 p = p - 1 := by
    have hlt := hp.one_lt
    refine Erdos394.t_eq_of (by omega) ?_ fun m hm hm0 => ?_ <;>
      simp only [prod_range_succ, prod_range_zero, one_mul, add_zero]
    · rw [Nat.sub_add_cancel hlt.le]; exact dvd_mul_left _ _
    · have := mem_range.mp hm
      exact hp.not_dvd_mul (not_dvd_of_pos_of_lt hm0 (by omega))
        (not_dvd_of_pos_of_lt (by omega) (by omega))
  refine IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop (2 ^ 20)] with n hn
  have hfl : ⌊n⌋₊ = n := rfl
  simp only [hfl]
  have hnR : (2 ^ 20 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog2 : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
  set s := Real.sqrt (Real.sqrt (n : ℝ))
  have hs0 : 0 < s := by positivity
  have hss : s ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsn : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  have hs32 : 32 ≤ s := by
    have : (32 : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (n : ℝ), hsn]
    nlinarith [hss]
  have hlog_le : Real.log (n : ℝ) ≤ 4 * s := by
    have h1 : Real.log (n : ℝ) = 4 * Real.log s := by
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)]; ring
    linarith [Real.log_le_sub_one_of_pos hs0]
  have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 4 * s + 1 := by
    have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hgap : (n : ℝ) / 4 ≤ theta (n : ℝ) - theta ((n : ℝ) / 16) := by
    have hge := theta_ge' (x := (n : ℝ)) hn1
    have hup := theta_le_log4_mul_x (x := (n : ℝ) / 16) (by positivity)
    rw [hlog4] at hup
    have h2 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 8 * Real.sqrt (n : ℝ) * s := by
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have h3 : 8 * Real.sqrt (n : ℝ) * s ≤ (n : ℝ) / 4 := by nlinarith [hss, hsn, hs32]
    nlinarith [hss, hsn, hs32]
  let large := (primesLE n).filter fun p => n < p * 16
  have hlogeq : ∑ p ∈ large, Real.log (p : ℝ) = theta (n : ℝ) - theta ((n : ℝ) / 16) := by
    have hadd := sum_filter_add_sum_filter_not (primesLE n) (fun p => n < p * 16)
      (fun p => Real.log (p : ℝ))
    have hsm : (primesLE n).filter (fun p => ¬ n < p * 16) = primesLE (n / 16) := by
      ext p; simp only [mem_filter, mem_primesLE, not_lt, Nat.le_div_iff_mul_le (by norm_num : 0 < 16)]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩
    have h1 : ∑ p ∈ primesLE (n / 16), Real.log (p : ℝ) = theta ((n : ℝ) / 16) := by
      have hf : ⌊(n : ℝ) / 16⌋₊ = n / 16 := Nat.floor_div_eq_div n 16
      simpa [hf] using (theta_eq_sum_primesLE ((n : ℝ) / 16)).symm
    rw [hsm, h1, ← theta_eq_sum_primesLE_log n] at hadd; linarith
  have hmain : (n : ℝ) ^ 2 / (128 * Real.log (n : ℝ)) ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := by
    calc (n : ℝ) ^ 2 / (128 * Real.log (n : ℝ))
        = (n : ℝ) / (32 * Real.log (n : ℝ)) * ((n : ℝ) / 4) := by ring
      _ ≤ (n : ℝ) / (32 * Real.log (n : ℝ)) * ∑ p ∈ large, Real.log (p : ℝ) := by
          rw [hlogeq]; exact mul_le_mul_of_nonneg_left hgap (by positivity)
      _ = ∑ p ∈ large, (n : ℝ) / (32 * Real.log (n : ℝ)) * Real.log (p : ℝ) := mul_sum ..
      _ ≤ ∑ p ∈ large, (Erdos394.t 2 p : ℝ) := sum_le_sum fun p hp => by
          obtain ⟨hpm, hgt⟩ := mem_filter.mp hp
          obtain ⟨hpn, hpr⟩ := mem_primesLE.mp hpm
          rw [ht2 hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
          have hpnR : (n : ℝ) ≤ p * 16 := by exact_mod_cast hgt.le
          have hlp : Real.log (p : ℝ) ≤ Real.log (n : ℝ) :=
            Real.log_le_log (by linarith) (by exact_mod_cast hpn)
          calc (n : ℝ) / (32 * Real.log (n : ℝ)) * Real.log (p : ℝ)
              ≤ (n : ℝ) / (32 * Real.log (n : ℝ)) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_left hlp (by positivity)
            _ = (n : ℝ) / 32 := by field_simp
            _ ≤ (p : ℝ) - 1 := by linarith
      _ ≤ ∑ k ∈ Icc 1 n, (Erdos394.t 2 k : ℝ) := sum_le_sum_of_subset_of_nonneg
          (fun p hp => by
            obtain ⟨hpn, hpr⟩ := mem_primesLE.mp (mem_filter.mp hp).1
            exact mem_Icc.mpr ⟨hpr.pos, hpn⟩) fun _ _ _ => Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  have : (n : ℝ) ^ 2 / Real.log (n : ℝ) = 128 * ((n : ℝ) ^ 2 / (128 * Real.log (n : ℝ))) := by
    field_simp
  linarith
