import OMAReductions.R_Erdos39_erdos_39_R3
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3.H1 := by
  rintro ⟨A, hA, hS, hcore⟩
  refine ⟨A, hA, hS, fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨C, N₀, hN⟩ := hcore (m + 3) (by omega)
  have hkR : ((m + 3 : ℕ) : ℝ) = (m : ℝ) + 3 := by push_cast; ring
  have hm' : 1 < (m : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have hkε : 1 / ((m + 3 : ℕ) : ℝ) ≤ ε := by
    rw [hkR, div_le_iff₀ (by positivity)]
    nlinarith
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun N hN1 => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN1
  have hn0 : (0 : ℝ) ≤ (((Set.Icc 1 N) ∩ A).ncard : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg hn0]
  have step1 : (N : ℝ) ^ ((1 : ℝ) / 2 - ε) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - 1 / ((m + 3 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
  refine le_trans step1 ?_
  by_contra hlt
  push_neg at hlt
  have hCn : (0 : ℝ) ≤ (C : ℝ) * (((Set.Icc 1 N) ∩ A).ncard : ℝ) := by positivity
  have h2k : 2 * (m + 3) ≠ 0 := by omega
  have hpow := pow_lt_pow_left₀ hlt hCn h2k
  have e : ((N : ℝ) ^ ((1 : ℝ) / 2 - 1 / ((m + 3 : ℕ) : ℝ))) ^ (2 * (m + 3)) =
      (N : ℝ) ^ (m + 3 - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    congr 1
    rw [hkR]
    have : ((m + 3 - 2 : ℕ) : ℝ) = (m : ℝ) + 1 := by
      rw [show m + 3 - 2 = m + 1 by omega]; push_cast; ring
    rw [this]
    push_cast
    field_simp
    ring
  rw [e] at hpow
  have hb := hN N hN0
  have hb' : (N : ℝ) ^ (m + 3 - 2) ≤ ((C : ℝ) * (((Set.Icc 1 N) ∩ A).ncard : ℝ)) ^ (2 * (m + 3)) := by
    rw [mul_pow]; exact_mod_cast hb
  linarith
