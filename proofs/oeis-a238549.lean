import OMAStatements.S_oeis_a238549
import Mathlib

open Finset
open PowerSeries (C X coeff_C_mul coeff_X_pow coeff_mk coeff_mul_X_pow' mk)

namespace OMA.P_oeis_a238549

open OMA.S_oeis_a238549

lemma t_even (k : ℕ) : t (2 * k) = 2 ^ k := by
  unfold t
  have h1 : ((-1 : ℤ)) ^ (2 * k) = 1 := by simp
  rw [h1]
  have h2 : (2 * ((2 * k : ℕ) : ℤ) - 1 + 1) / 4 = (k : ℤ) := by push_cast; omega
  rw [h2, Int.toNat_natCast]
  norm_num

lemma t_odd (k : ℕ) : t (2 * k + 1) = 4 * 2 ^ k := by
  unfold t
  have h1 : ((-1 : ℤ)) ^ (2 * k + 1) = -1 := by simp [pow_succ]
  rw [h1]
  have h2 : (2 * ((2 * k + 1 : ℕ) : ℤ) - 1 + -1) / 4 = (k : ℤ) := by push_cast; omega
  rw [h2, Int.toNat_natCast]
  have : (5 - 3 * (-1 : ℤ)) * 2 ^ k = (4 * 2 ^ k) * 2 := by ring
  rw [this, Int.mul_ediv_cancel _ (by norm_num)]

lemma t_step (i : ℕ) : t (i + 2) = 2 * t i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, t_even, t_even]; ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, t_odd, t_odd]; ring

lemma a_succ (n : ℕ) : a (n + 1) = 1 + ∑ i ∈ range n, t i := by
  unfold a
  rcases n with _ | n
  · simp
  · simp

lemma rec (m : ℕ) : a (m + 4) = a (m + 3) + 2 * a (m + 2) - 2 * a (m + 1) := by
  rw [a_succ, a_succ, a_succ, a_succ]
  rw [sum_range_succ _ (m + 2), sum_range_succ _ m, t_step]
  ring

lemma a1 : a 1 = 1 := by simp [a]
lemma a2 : a 2 = 2 := by rw [a_succ]; simp [sum_range_succ, t_even 0]
lemma a3 : a 3 = 6 := by
  rw [a_succ]
  have h0 := t_even 0
  have h1 := t_odd 0
  simp only [Nat.mul_zero, zero_add, pow_zero, mul_one] at h0 h1
  simp [sum_range_succ, h0, h1]

end OMA.P_oeis_a238549

open OMA.S_oeis_a238549 OMA.P_oeis_a238549 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238549.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    exact rec m
  · have e1 : ((X : PowerSeries ℚ) - 1) * (2 * X ^ 2 - 1)
        = 1 - X ^ 1 - C (2 : ℚ) * X ^ 2
          + C (2 : ℚ) * X ^ 3 := by
      have : (C (2 : ℚ)) = 2 := rfl
      rw [this]; ring
    have e2 : (X : PowerSeries ℚ) * (2 * X ^ 2 + X + 1)
        = C (2 : ℚ) * X ^ 3 + X ^ 2 + X ^ 1 := by
      have : (C (2 : ℚ)) = 2 := rfl
      rw [this]; ring
    rw [e1, e2]
    set f : PowerSeries ℚ := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hf
    have e3 : f * (1 - X ^ 1 - C (2 : ℚ) * X ^ 2
          + C (2 : ℚ) * X ^ 3)
        = f - f * X ^ 1 - C (2 : ℚ) * (f * X ^ 2)
          + C (2 : ℚ) * (f * X ^ 3) := by ring
    rw [e3]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow',
      coeff_X_pow, hf, coeff_mk]
    rcases n with _ | _ | _ | _ | m
    · simp
    · simp [a1]
    · simp [a1, a2]; norm_num
    · simp [a1, a2, a3]; norm_num
    · have h := rec m
      have hq : (a (m + 4) : ℚ) = a (m + 3) + 2 * a (m + 2) - 2 * a (m + 1) := by
        exact_mod_cast h
      have e4 : m + 1 + 1 + 1 + 1 - 1 = m + 3 := by omega
      have e5 : m + 1 + 1 + 1 + 1 - 2 = m + 2 := by omega
      have e6 : m + 1 + 1 + 1 + 1 - 3 = m + 1 := by omega
      simp [e4, e5, e6, hq]
      ring
