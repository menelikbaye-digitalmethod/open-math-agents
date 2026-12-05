import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2
import Mathlib

/-!
# Dyadic Interval-Submultiplicative Reduction for Longer Progressions (`k ≥ 5`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H2` (super-polylogarithmic saving
`r k N ≤ N * exp(-c' * (log log N)^A)` for all `k ≥ 5`) to:

1. `H1` (interval partition submultiplicativity): for all `k ≥ 5` and `N ≤ q * M`,
   `r k N ≤ q * r k M`.
2. `H2` (dyadic-scale super-polylogarithmic saving): for all `k ≥ 5`, there exist `A > 1` and
   `c > 0` such that eventually `r k (2 ^ m) ≤ 2 ^ m * exp(-c * (log m) ^ A)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3

open Erdos142 Filter Real
open scoped Topology

/-- Interval covering submultiplicativity of `r k` for `k ≥ 5`. -/
def H1 : Prop :=
  ∀ k q M N : ℕ, 5 ≤ k → N ≤ q * M → r k N ≤ q * r k M

/-- Super-polylogarithmic saving for `k`-AP-free subsets (`k ≥ 5`) at dyadic scales `2 ^ m`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    (r k (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hm_ev⟩ := h2 k hk
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hm_ev
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  have hA0 : 0 < A := by linarith
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA0).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  let m₀ : ℕ := max M₀ 3
  filter_upwards [eventually_ge_atTop (2 ^ m₀),
    htend.eventually_ge_atTop (2 * Real.log 2 / c)] with N hN_pow hN_large
  have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_pow
  let m : ℕ := Nat.log 2 N
  have hm_ge_m0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN_pow
  have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ 3).trans hm_ge_m0
  have hm_ge_3 : 3 ≤ m := (le_max_right M₀ 3).trans hm_ge_m0
  have hm_r3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_3
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hN_le_2 : N ≤ 2 * 2 ^ m := by
    have heq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hr_sub : (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast h1 k 2 (2 ^ m) N hk hN_le_2
  have hr_dyad : (r k (2 ^ m) : ℝ) ≤ (2 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A) :=
    hM₀ m hm_ge_M0
  have h2m_r : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h2m_le
  have hN_ge_8 : (8 : ℝ) ≤ (N : ℝ) := by
    have h8 : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge_3
    exact_mod_cast h8.trans h2m_le
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < (N : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hN_ge_8
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hloglogN_nonneg : 0 ≤ Real.log (Real.log (N : ℝ)) := (Real.log_pos hlogN_gt1).le
  have hlogN_le_m : Real.log (N : ℝ) ≤ (m : ℝ) := by
    have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hN_lt.le
    have hl := Real.log_le_log (by positivity) hN_le_pow
    rw [Real.log_pow] at hl
    push_cast at hl
    have hl2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith
  have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hlogN_pos hlogN_le_m
  have hrpow_le : Real.log (Real.log (N : ℝ)) ^ A ≤ Real.log (m : ℝ) ^ A :=
    Real.rpow_le_rpow hloglogN_nonneg hll_le hA0.le
  have habsorb : 2 * Real.log 2 ≤ Real.log (Real.log (N : ℝ)) ^ A * c :=
    (div_le_iff₀ hc).mp hN_large
  have hexp_bound : 2 * Real.exp (-c * Real.log (m : ℝ) ^ A) ≤
      Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) := by
    have h2eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    calc
      2 * Real.exp (-c * Real.log (m : ℝ) ^ A)
        = Real.exp (Real.log 2) * Real.exp (-c * Real.log (m : ℝ) ^ A) := by rw [← h2eq]
      _ = Real.exp (Real.log 2 + (-c * Real.log (m : ℝ) ^ A)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) :=
          Real.exp_le_exp.mpr (by nlinarith)
  calc
    (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := hr_sub
    _ ≤ 2 * ((2 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A)) :=
        mul_le_mul_of_nonneg_left hr_dyad (by norm_num)
    _ ≤ 2 * ((N : ℝ) * Real.exp (-c * Real.log (m : ℝ) ^ A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2m_r (Real.exp_nonneg _)) (by norm_num)
    _ = (N : ℝ) * (2 * Real.exp (-c * Real.log (m : ℝ) ^ A)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left hexp_bound (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R3
