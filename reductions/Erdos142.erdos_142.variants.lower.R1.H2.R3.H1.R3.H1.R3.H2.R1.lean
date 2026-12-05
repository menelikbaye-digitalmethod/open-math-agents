import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R3.H2
-- Credit: @tsik2011-dev

/-!
# Dyadic-exponent reduction on ternary scales (`k = 4`, stretched-exponential)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3.H2`
(`r 4 (3 ^ m) <= C * 3 ^ m * exp (-c * m^eps)` for `m >= 2`) into:

1. `H1` (ternary block-submultiplicativity): for `1 <= t <= m`,
   `r 4 (3 ^ m) <= 3 ^ (m - t) * r 4 (3 ^ t)`.
2. `H2` (dyadic-exponent ternary bound): stretched-exponential saving along
   doubly-exponential ternary scales `m = 2 ^ j` (`j >= 1`).

For any `m >= 2`, taking `j = Nat.log 2 m >= 1` and `t = 2 ^ j` gives `m <= 2 * t`, so applying
`H1` and `H2` transfers the bound to all `m >= 2` with constant `c / 2 ^ eps`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1

open Erdos142 Real

/-- Ternary block-submultiplicativity: tiling by `3 ^ (m - t)` shifted blocks of length `3 ^ t`. -/
def H1 : Prop :=
  ∀ m t : ℕ, 1 ≤ t → t ≤ m → r 4 (3 ^ m) ≤ 3 ^ (m - t) * r 4 (3 ^ t)

/-- Stretched-exponential upper bound for `r 4 (3 ^ (2 ^ j))` along dyadic exponents `j >= 1`. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ j : ℕ, 1 ≤ j →
      (r 4 (3 ^ (2 ^ j)) : ℝ) ≤ C * (3 : ℝ) ^ (2 ^ j) * Real.exp (-c * ((2 ^ j : ℕ) : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3.H2 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h2
  let c' : ℝ := c / (2 : ℝ) ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨C, c', ε, hC, hc', hε, ?_⟩
  intro m hm
  let j : ℕ := Nat.log 2 m
  let t : ℕ := 2 ^ j
  have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ m)
  have ht1 : 1 ≤ t := Nat.one_le_pow j 2 (by norm_num)
  have htm : t ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hm_lt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
  have hm_le_2t : m ≤ 2 * t := by
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ']
    omega
  have hsub : (r 4 (3 ^ m) : ℝ) ≤ ((3 ^ (m - t) : ℕ) : ℝ) * (r 4 (3 ^ t) : ℝ) := by
    exact_mod_cast h1 m t ht1 htm
  have htdyad : (r 4 (3 ^ t) : ℝ) ≤ C * (3 : ℝ) ^ t * Real.exp (-c * (t : ℝ) ^ ε) :=
    hdyad j hj1
  have hm_eq : m - t + t = m := Nat.sub_add_cancel htm
  have hpow3 : ((3 ^ (m - t) : ℕ) : ℝ) * (3 : ℝ) ^ t = (3 : ℝ) ^ m := by
    push_cast
    rw [← pow_add, hm_eq]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_div : (m : ℝ) / 2 ≤ (t : ℝ) := by
    have hle : (m : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast hm_le_2t
    linarith
  have hrpow : ((m : ℝ) / 2) ^ ε ≤ (t : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) hm_div hε.le
  rw [Real.div_rpow hm_pos.le (by norm_num) ε] at hrpow
  have hexp : Real.exp (-c * (t : ℝ) ^ ε) ≤ Real.exp (-c' * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
    have heq : c * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) = c' * (m : ℝ) ^ ε := by
      dsimp [c']
      ring
    linarith
  calc
    (r 4 (3 ^ m) : ℝ)
        ≤ ((3 ^ (m - t) : ℕ) : ℝ) * (r 4 (3 ^ t) : ℝ) := hsub
    _ ≤ ((3 ^ (m - t) : ℕ) : ℝ) * (C * (3 : ℝ) ^ t * Real.exp (-c * (t : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left htdyad (by positivity)
    _ = C * (((3 ^ (m - t) : ℕ) : ℝ) * (3 : ℝ) ^ t) * Real.exp (-c * (t : ℝ) ^ ε) := by ring
    _ = C * (3 : ℝ) ^ m * Real.exp (-c * (t : ℝ) ^ ε) := by rw [hpow3]
    _ ≤ C * (3 : ℝ) ^ m * Real.exp (-c' * (m : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1
