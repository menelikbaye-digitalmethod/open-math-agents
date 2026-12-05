import OMAStatements.S_oeis_a380066
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset
open PowerSeries (X coeff coeff_X_pow_mul' coeff_mul coeff_one coeff_zero_eq_constantCoeff)

open OMA.S_oeis_a380066

theorem OMA.solution : type_of% @OMA.S_oeis_a380066.main := by
  intro A hA0 hEq
  have heven : ∀ r : ℕ, 2 ∣ coeff r (A + 1) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      have hr := hEq r
      cases r with
      | zero =>
        rw [coeff_zero_eq_constantCoeff, map_add, hA0, map_one]
        decide
      | succ m =>
        conv_lhs at hr =>
          rw [add_mul, one_mul, map_add, ← pow_one (X : PowerSeries ℤ),
              coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
        rw [if_neg (by omega), zero_add] at hr
        rcases ih m (by omega) with ⟨q, hq⟩
        omega
  have h4sum : ∀ r : ℕ, (4 : ℤ) ∣ 2 * ∑ n ∈ Icc 1 r,
      coeff r
        ((1 + X) * (A + 1) *
          (X ^ n * A ^ n * (A ^ n + X) ^ (n - 1) *
              (A + X ^ n) ^ (n - 1) +
            X ^ (n ^ 2) * A ^ (n ^ 2) *
              (Ring.inverse (1 + X * A ^ n)) ^ (n + 1) *
              (Ring.inverse (1 + X ^ n * A)) ^ (n + 1))) := by
    intro r
    rw [show (4 : ℤ) = 2 * 2 by norm_num]
    refine mul_dvd_mul_left 2 (dvd_sum fun n _ => ?_)
    rw [mul_assoc, mul_comm (1 + X), mul_assoc, coeff_mul]
    exact dvd_sum fun p _ => dvd_mul_of_dvd_left (heven p.1) _
  have hmod4 : ∀ r : ℕ, coeff r (A + 1) % 4 = 2 := by
    intro r
    induction r with
    | zero =>
      rw [coeff_zero_eq_constantCoeff, map_add, hA0, map_one]; decide
    | succ m ih =>
      have hr := hEq (m + 1)
      conv_lhs at hr =>
        rw [add_mul, one_mul, map_add, ← pow_one (X : PowerSeries ℤ),
            coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel]
      rw [if_neg (by omega), zero_add] at hr
      rcases h4sum (m + 1) with ⟨q, hq⟩
      omega
  intro r hr
  have h := hmod4 r
  rw [map_add, coeff_one, if_neg (by omega), add_zero] at h
  exact h
