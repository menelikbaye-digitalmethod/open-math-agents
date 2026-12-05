import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1
import Mathlib

/-!
# Erdos420.erdos_420.parts.i.R1.H1.R1.H1: cofactor certificates give prime products

Take p = (x + j) / s, so s p = x + j. Since 3^(Nat.log 3 x) ≤ x and log 3 > 1, Nat.log 3 x ≤ log x,
so j and s are at most ⌊(log x)^A⌋₊; s^2 < s p gives s < p.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨j, s, hj0, hj, hs0, hs, hdvd, hsq, hp⟩ := hx
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL : ((Nat.log 3 x : ℕ) : ℝ) ≤ Real.log x := by
    have h1 : 3 ^ Nat.log 3 x ≤ x := Nat.pow_log_le_self 3 (by omega)
    have h2 : Real.log ((3 : ℝ) ^ Nat.log 3 x) ≤ Real.log x :=
      Real.log_le_log (by positivity) (by exact_mod_cast h1)
    rw [Real.log_pow] at h2
    have h0 : (0 : ℝ) ≤ (Nat.log 3 x : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hLA : (((Nat.log 3 x) ^ A : ℕ) : ℝ) ≤ Real.log x ^ A := by
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hL A
  have hfloor : (Nat.log 3 x) ^ A ≤ ⌊Real.log x ^ A⌋₊ := Nat.le_floor hLA
  set p := (x + j) / s with hpdef
  have hsp : s * p = x + j := Nat.mul_div_cancel' hdvd
  have hsp' : s < p := by
    by_contra hcon
    push_neg at hcon
    have : s * p ≤ s * s := Nat.mul_le_mul_left s hcon
    nlinarith
  refine ⟨p, s, hp, hs0, hsp', le_trans hs hfloor, by omega, ?_⟩
  rw [hsp]
  have := le_trans hj hfloor
  omega
