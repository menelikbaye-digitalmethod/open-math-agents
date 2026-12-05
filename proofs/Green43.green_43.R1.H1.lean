import OMAReductions.R_Green43_green_43_R1
import Mathlib

-- Step Green43.green_43.R1.H1: hypothesis H1 of reduction Green43.green_43.R1
-- Credit: @muhuuh
-- (N^0.51)^100 = N^51, so N^0.51 ≤ p ↔ N^51 ≤ p^100 and p < 2N^0.51 ↔ p^100 < 2^100 N^51: the integer
-- filter is the sieved set. For ε > 0 pick 1/(k+1) < ε; N^k ≤ C^(k+1) gives N^(1 - 1/(k+1)) ≤ C by
-- (k+1)-th roots, and N^(1-ε) ≤ N^(1 - 1/(k+1)) for N ≥ 1.

open Filter

namespace OMA.B1Green43

theorem key_pow (N : ℕ) : ((N : ℝ) ^ (0.51 : ℝ)) ^ (100 : ℕ) = (N : ℝ) ^ (51 : ℕ) := by
  rw [← Real.rpow_natCast ((N : ℝ) ^ (0.51 : ℝ)) 100, ← Real.rpow_mul (Nat.cast_nonneg N),
    ← Real.rpow_natCast (N : ℝ) 51]
  norm_num

theorem E1 (N p : ℕ) : (N : ℝ) ^ (0.51 : ℝ) ≤ (p : ℝ) ↔ N ^ 51 ≤ p ^ 100 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) ^ (0.51 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [← pow_le_pow_iff_left₀ hx (Nat.cast_nonneg p) (by norm_num : (100 : ℕ) ≠ 0), key_pow]
  norm_cast

theorem E2 (N p : ℕ) : (p : ℝ) < 2 * (N : ℝ) ^ (0.51 : ℝ) ↔ p ^ 100 < 2 ^ 100 * N ^ 51 := by
  have hx : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (0.51 : ℝ) := by positivity
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) hx (by norm_num : (100 : ℕ) ≠ 0), mul_pow,
    key_pow]
  norm_cast

theorem root_bound (N C k0 : ℕ) (hN1 : 1 ≤ N) (hb : N ^ (k0 + 1 - 1) ≤ C ^ (k0 + 1)) (ε : ℝ)
    (hk : 1 / ((k0 : ℝ) + 1) < ε) : (N : ℝ) ^ (1 - ε) ≤ (C : ℝ) := by
  rw [Nat.add_sub_cancel] at hb
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hbR : (N : ℝ) ^ k0 ≤ (C : ℝ) ^ (k0 + 1) := by exact_mod_cast hb
  have hinv : 1 / ((k0 : ℝ) + 1) * ((k0 : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
  have hpow : ((N : ℝ) ^ (1 - 1 / ((k0 : ℝ) + 1))) ^ (k0 + 1) = (N : ℝ) ^ k0 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - 1 / ((k0 : ℝ) + 1))) (k0 + 1), ← Real.rpow_mul hN0,
      ← Real.rpow_natCast (N : ℝ) k0]
    congr 1
    push_cast
    linear_combination -hinv
  have h1 : (N : ℝ) ^ (1 - 1 / ((k0 : ℝ) + 1)) ≤ C :=
    le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k0) (Nat.cast_nonneg C) (by rw [hpow]; exact hbR)
  have h2 : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - 1 / ((k0 : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le hNR (by linarith)
  linarith

end OMA.B1Green43

theorem OMA.solution : OMA.R_Green43_green_43_R1.H1 := by
  classical
  intro h
  unfold Green43.SievedLowerBoundExp Green43.SievedLowerBound
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (k0 + 1) (by omega), eventually_ge_atTop 1] with N hN hN1
  intro a
  have hcard : Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) (2 * (N : ℝ) ^ (0.51 : ℝ)) =
      ((Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => ∃ p, Nat.Prime p ∧
        N ^ 51 ≤ p ^ 100 ∧ p ^ 100 < 2 ^ 100 * N ^ 51 ∧ (p : ℤ) ∣ (n - a p)).card := by
    unfold Green43.sievedCard Green43.sievedSet
    congr 1
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨p, hp, h1, h2, h3⟩
      exact ⟨p, hp, (OMA.B1Green43.E1 N p).mp h1, (OMA.B1Green43.E2 N p).mp h2, h3⟩
    · rintro ⟨p, hp, h1, h2, h3⟩
      exact ⟨p, hp, (OMA.B1Green43.E1 N p).mpr h1, (OMA.B1Green43.E2 N p).mpr h2, h3⟩
  show (N : ℝ) ^ (1 - ε) ≤
    (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ)) (2 * (N : ℝ) ^ (0.51 : ℝ)) : ℝ)
  rw [hcard]
  exact OMA.B1Green43.root_bound N _ k0 hN1 (hN a) ε hk0
