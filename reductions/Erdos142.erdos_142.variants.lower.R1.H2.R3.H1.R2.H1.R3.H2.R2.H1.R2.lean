import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

/-!
# Change of base: triadic scales to dyadic scales (`k = 4`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2.H1`
(`r 4 (2 ^ m) ≤ C * 2 ^ m * exp (-c * m ^ ε)` for all large `m`) into:

1. `H1` (triadic scales): `r 4 (3 ^ j) ≤ C * 3 ^ j * exp (-c * j ^ ε)` for all `j ≥ 1`.
2. `H2` (interval subadditivity, every `k`): `N ≤ q * M → r k N ≤ q * r k M`.

`main` takes `j = ⌈log₃ 2 ^ m⌉`, so `2 ^ m ≤ 3 ^ j < 3 * 2 ^ m` and `m ≤ 2 j`, giving the constants `3 * C` and
`c / 2 ^ ε` for every `m ≥ 1`.
-/

-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R2

open Erdos142 Real

/-- Stretched-exponential bound for `r 4` along the scales `3 ^ j`, `j ≥ 1`. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ j : ℕ, 1 ≤ j → (r 4 (3 ^ j) : ℝ) ≤ C * (3 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε)

/-- Interval subadditivity of `r k`, for every `k`. -/
def H2 : Prop :=
  ∀ k q M N : ℕ, N ≤ q * M → r k N ≤ q * r k M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, htri⟩ := h1
  refine ⟨1, 3 * C, c / 2 ^ ε, ε, by positivity, by positivity, hε, ?_⟩
  intro m hm
  set j : ℕ := Nat.clog 3 (2 ^ m) with hj
  have h2m : 1 < 2 ^ m := Nat.one_lt_pow (by omega) (by norm_num)
  have hj1 : 1 ≤ j := Nat.clog_pos (by norm_num) h2m
  have hup : 2 ^ m ≤ 3 ^ j := Nat.le_pow_clog (by norm_num) _
  have hlow : 3 ^ j.pred < 2 ^ m := Nat.pow_pred_clog_lt_self (by norm_num) h2m
  have hlow' : 3 ^ (j - 1) < 2 ^ m := by simpa [Nat.pred_eq_sub_one] using hlow
  have h3j : 3 ^ j < 3 * 2 ^ m := by
    have : 3 ^ j = 3 * 3 ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  have hmj : m ≤ 2 * j := by
    have h4 : 2 ^ m ≤ 2 ^ (2 * j) := by
      calc 2 ^ m ≤ 3 ^ j := hup
        _ ≤ 4 ^ j := Nat.pow_le_pow_left (by norm_num) j
        _ = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  have hr1 : (r 4 (2 ^ m) : ℝ) ≤ (r 4 (3 ^ j) : ℝ) := by
    exact_mod_cast (by simpa using h2 4 1 (3 ^ j) (2 ^ m) (by simpa using hup))
  have h3jr : (3 : ℝ) ^ j ≤ 3 * (2 : ℝ) ^ m := by exact_mod_cast h3j.le
  have hmjr : (m : ℝ) / 2 ≤ (j : ℝ) := by
    have : (m : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast hmj
    linarith
  have hpow : ((m : ℝ) / 2) ^ ε ≤ (j : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hmjr hε.le
  rw [Real.div_rpow (by positivity) (by norm_num) ε] at hpow
  have hexp : Real.exp (-c * (j : ℝ) ^ ε) ≤ Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hpow hc.le
    have heq : c * ((m : ℝ) ^ ε / 2 ^ ε) = (c / 2 ^ ε) * (m : ℝ) ^ ε := by ring
    linarith
  calc (r 4 (2 ^ m) : ℝ) ≤ (r 4 (3 ^ j) : ℝ) := hr1
    _ ≤ C * (3 : ℝ) ^ j * Real.exp (-c * (j : ℝ) ^ ε) := htri j hj1
    _ ≤ C * (3 * (2 : ℝ) ^ m) * Real.exp (-c * (j : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3jr hC.le) (Real.exp_nonneg _)
    _ = (3 * C) * (2 : ℝ) ^ m * Real.exp (-c * (j : ℝ) ^ ε) := by ring
    _ ≤ (3 * C) * (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H1_R2
