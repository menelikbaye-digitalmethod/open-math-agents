import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Dyadic-scale reduction with general interval subadditivity (`k ≥ 5`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H2`
(`r k N ≤ C * N * exp (-c * (log N) ^ ε)` for every `k ≥ 5` and `N ≥ 2`) into:

1. `H1` (dyadic scales): for each `k ≥ 5`, `r k (2 ^ m) ≤ C * 2 ^ m * exp (-c * m ^ ε)` for all `m ≥ 1`.
2. `H2` (interval subadditivity, every `k`): `N ≤ q * M → r k N ≤ q * r k M`, since `[1, N]` is covered by
   `q` translates of `[1, M]` and translation preserves `k`-AP-freeness.

`main` takes `m = ⌊log₂ N⌋`, so `N ≤ 2 * 2 ^ m` and `log N ≤ 2 m log 2`, giving the constants
`2 * C` and `c / (2 * log 2) ^ ε`.
-/

-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3

open Erdos142 Real

/-- Stretched-exponential bound along dyadic scales, for every `k ≥ 5`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

/-- Interval subadditivity of `r k`, for every `k`. -/
def H2 : Prop :=
  ∀ k q M N : ℕ, N ≤ q * M → r k N ≤ q * r k M

/-- Interpolation from dyadic scales: if `r k (2 ^ m)` obeys the bound at `m = ⌊log₂ N⌋`, subadditivity
transfers it to `N` with constants `2 * C` and `c / (2 * log 2) ^ ε`. -/
lemma interp {k : ℕ} {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c) (hε : 0 < ε)
    (hsub : ∀ q M N : ℕ, N ≤ q * M → r k N ≤ q * r k M) {N : ℕ} (hN : 2 ≤ N)
    (hd : (r k (2 ^ Nat.log 2 N) : ℝ) ≤
      C * (2 : ℝ) ^ Nat.log 2 N * Real.exp (-c * ((Nat.log 2 N : ℕ) : ℝ) ^ ε)) :
    (r k N : ℝ) ≤ 2 * C * (N : ℝ) * Real.exp (-(c / (2 * Real.log 2) ^ ε) * Real.log (N : ℝ) ^ ε) := by
  set m : ℕ := Nat.log 2 N with hmdef
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ N)
  have h2m_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hM_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  have hM_le_2 : N ≤ 2 * 2 ^ m := by
    have heq : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hr_sub : (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast hsub 2 (2 ^ m) N hM_le_2
  have h2m_r : (2 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h2m_le
  have hM_le_pow : N ≤ 2 ^ (2 * m) :=
    hM_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogM_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogM_le : Real.log (N : ℝ) ≤ (2 * Real.log 2) * (m : ℝ) := by
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
      (by exact_mod_cast hM_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (2 * m))
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hdiv_le : Real.log (N : ℝ) / (2 * Real.log 2) ≤ (m : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hrpow : (Real.log (N : ℝ) / (2 * Real.log 2)) ^ ε ≤ (m : ℝ) ^ ε :=
    Real.rpow_le_rpow (by positivity) hdiv_le hε.le
  rw [Real.div_rpow hlogM_pos.le (by positivity) ε] at hrpow
  have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤
      Real.exp (-(c / (2 * Real.log 2) ^ ε) * Real.log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
    have heq : c * (Real.log (N : ℝ) ^ ε / (2 * Real.log 2) ^ ε) =
        (c / (2 * Real.log 2) ^ ε) * Real.log (N : ℝ) ^ ε := by ring
    linarith
  calc
    (r k N : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := hr_sub
    _ ≤ 2 * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left hd (by norm_num)
    _ ≤ 2 * (C * (N : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2m_r hC.le) (Real.exp_nonneg _))
          (by norm_num)
    _ = (2 * C * (N : ℝ)) * Real.exp (-c * (m : ℝ) ^ ε) := by ring
    _ ≤ (2 * C * (N : ℝ)) * Real.exp (-(c / (2 * Real.log 2) ^ ε) * Real.log (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h1 k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * C, c / (2 * Real.log 2) ^ ε, ε, by positivity, by positivity, hε, ?_⟩
  intro N hN
  have hm1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 1 ≤ N)
  exact interp hC hc hε (h2 k) hN (hdyad _ hm1)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R3
