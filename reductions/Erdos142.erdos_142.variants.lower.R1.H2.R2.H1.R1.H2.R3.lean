import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1
import Mathlib

/-!
# Dyadic Fifth-Power Logarithmic Saving Reduction for Longer Progressions (`k ≥ 5`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1.H2` (eventual strict bound
`r k N < N / (⌈log N⌉₊ + 1)^4` for `k ≥ 5`) into:

1. `H1` (interval covering submultiplicativity): `5 ≤ k → N ≤ q * M → r k N ≤ q * r k M`.
2. `H2` (dyadic fifth-power logarithmic saving): for all `k ≥ 5`, eventually
   `r k (2 ^ m) ≤ 2 ^ m / m ^ 5`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3

open Erdos142 Filter Real
open scoped Topology

/-- Interval covering submultiplicativity of `r k` for `k ≥ 5`. -/
def H1 : Prop :=
  ∀ k q M N : ℕ, 5 ≤ k → N ≤ q * M → r k N ≤ q * r k M

/-- Fifth-power logarithmic density saving along dyadic scales `2 ^ m` for `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ m : ℕ in atTop, (r k (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m / (m : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h2 k hk)
  let m₀ : ℕ := max M₀ 40
  filter_upwards [eventually_ge_atTop (2 ^ m₀)] with N hN_pow
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_pow
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let m : ℕ := Nat.log 2 N
  have hm_ge_m0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN_pow
  have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ 40).trans hm_ge_m0
  have hm_ge_40 : 40 ≤ m := (le_max_right M₀ 40).trans hm_ge_m0
  have hm_r40 : (40 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_40
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hN_le_2 : N ≤ 2 * 2 ^ m := by
    have heq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hr_sub : (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast h1 k 2 (2 ^ m) N hk hN_le_2
  have hr_dyad : (r k (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m / (m : ℝ) ^ 5 := hM₀ m hm_ge_M0
  have h2m_r : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h2m_le
  have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) := by
    have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hN_lt.le
    have hl := Real.log_le_log hN_rpos hN_le_pow
    rw [Real.log_pow] at hl
    push_cast at hl
    have hl2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith
  have hceil_le : ⌈Real.log (N : ℝ)⌉₊ + 1 ≤ m + 1 :=
    Nat.add_le_add_right (Nat.ceil_le.mpr hlogN_le_m) 1
  have hpal_le : (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 4 := by
    have hpow_nat : (⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 ≤ (m + 1) ^ 4 :=
      Nat.pow_le_pow_left hceil_le 4
    have hcast : (((m + 1) ^ 4 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ 4 := by push_cast; rfl
    rw [← hcast]
    exact_mod_cast hpow_nat
  have hpal_pos : (0 : ℝ) < (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) := by positivity
  have hm5_gt : 2 * ((m : ℝ) + 1) ^ 4 < (m : ℝ) ^ 5 := by
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
    have h4 : ((m : ℝ) + 1) ^ 4 ≤ 4 * (m : ℝ) ^ 4 := by
      calc
        ((m : ℝ) + 1) ^ 4 = (((m : ℝ) + 1) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
        _ = 4 * (m : ℝ) ^ 4 := by ring
    have hm4_pos : 0 < (m : ℝ) ^ 4 := by positivity
    nlinarith
  have hstrict : 2 * (N : ℝ) / (m : ℝ) ^ 5 < (N : ℝ) / ((m : ℝ) + 1) ^ 4 := by
    have hm5_pos : 0 < (m : ℝ) ^ 5 := by positivity
    have hm1_4_pos : 0 < ((m : ℝ) + 1) ^ 4 := by positivity
    rw [div_lt_div_iff₀ hm5_pos hm1_4_pos]
    nlinarith
  calc
    (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := hr_sub
    _ ≤ 2 * ((2 : ℝ) ^ m / (m : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hr_dyad (by norm_num)
    _ ≤ 2 * ((N : ℝ) / (m : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h2m_r (by positivity)) (by norm_num)
    _ = 2 * (N : ℝ) / (m : ℝ) ^ 5 := by ring
    _ < (N : ℝ) / ((m : ℝ) + 1) ^ 4 := hstrict
    _ ≤ (N : ℝ) / (((⌈Real.log (N : ℝ)⌉₊ + 1) ^ 4 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hN_rpos.le hpal_pos hpal_le

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R3
