import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3
import Mathlib

/-!
# Mesoscopic Cyclic Window-Sampling Reduction at Ternary Scales (`k ≥ 4`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2` (the prime-cyclic `k`-AP-free
bound `E.card ≤ C' * p / (log p * (log log p)^2)` for all `k ≥ 4`) into:

1. `H1` (cyclic window-sampling submultiplicativity): for every `k ≥ 4`, prime `p`, and window
   `1 ≤ M ≤ p`, translation-averaging `[1, M]` in `ZMod p` yields `M * E.card ≤ p * r k M`.
2. `H2` (ternary-scale convergent-Bertrand bound): for every `k ≥ 4`, there exists `C > 0`
   such that eventually `r k (3 ^ m) ≤ C * 3 ^ m / (m * (log (m + 3)) ^ 2)`.

Choosing the mesoscopic square-root ternary scale `M = 3 ^ ⌊log_3 ⌊√p⌋⌋` (`m ≥ 3`) yields
`p ≤ 3 ^ (3 * m)`, `log p ≤ 6 * m ≤ (m + 3)^2`, and `log (log p) ≤ 2 * log (m + 3)`, giving
`E.card ≤ (24 * C) * p / (log p * (log log p)^2)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3

open Erdos142 Filter Real
open scoped Topology

/-- Translation-averaging window inequality bounding `E.card` in `ZMod p` by `r k M` for `1 ≤ M ≤ p`. -/
def H1 : Prop :=
  ∀ (k p M : ℕ), 4 ≤ k → p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r k M

/-- Convergent-Bertrand density bound along ternary scales `3 ^ m` for `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hC, hM_ev⟩ := h2 k hk
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hM_ev
  refine ⟨24 * C, by positivity, ?_⟩
  let m₀ : ℕ := max M₀ 3
  let P₀ : ℕ := 3 ^ m₀ * 3 ^ m₀
  filter_upwards [eventually_ge_atTop P₀] with p hpP₀ hp E hno
  let s : ℕ := Nat.sqrt p
  let m : ℕ := Nat.log 3 s
  let M : ℕ := 3 ^ m
  have hs_ge : 3 ^ m₀ ≤ s := Nat.le_sqrt.mpr hpP₀
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_ge
  have hm_ge_m0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) hs_ge
  have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ 3).trans hm_ge_m0
  have hm_ge_3 : 3 ≤ m := (le_max_right M₀ 3).trans hm_ge_m0
  have hm_r3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hM1 : 1 ≤ M := Nat.one_le_pow m 3 (by norm_num)
  have hMs : M ≤ s := Nat.pow_log_le_self 3 hs_pos.ne'
  have hMp : M ≤ p := hMs.trans (Nat.sqrt_le_self p)
  have hwin : (M : ℝ) * (E.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := by
    exact_mod_cast h1 k p M hk hp hM1 hMp E hno
  have hrM : (r k M : ℝ) ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) :=
    hM₀ m hm_ge_M0
  have hM_cast : (M : ℝ) = (3 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogm3_pos : 0 < Real.log ((m : ℝ) + 3) := Real.log_pos (by linarith)
  have hE_C : (E.card : ℝ) ≤ C * (p : ℝ) / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) := by
    rw [hM_cast] at hwin
    have hmul : (3 : ℝ) ^ m * (E.card : ℝ) ≤
        (3 : ℝ) ^ m * (C * (p : ℝ) / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)) := by
      calc
        (3 : ℝ) ^ m * (E.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := hwin
        _ ≤ (p : ℝ) * (C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)) :=
            mul_le_mul_of_nonneg_left hrM hp_pos.le
        _ = (3 : ℝ) ^ m * (C * (p : ℝ) / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)) := by ring
    exact le_of_mul_le_mul_left hmul h3m_pos
  have hs_lt : s < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) s
  have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have hp_le1 : p ≤ 3 ^ (m + 1) * 3 ^ (m + 1) :=
    (Nat.le_of_lt hp_lt).trans (Nat.mul_le_mul hs_lt hs_lt)
  have hpow_eq : 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (2 * m + 2) := by
    rw [← pow_add]; congr 1; omega
  have hp_le_3m : p ≤ 3 ^ (3 * m) :=
    hp_le1.trans (hpow_eq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hlog3_le : Real.log 3 ≤ 2 := by
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.exp_one_gt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp2
  have hlogp_le : Real.log (p : ℝ) ≤ 6 * (m : ℝ) := by
    have hp_le_r : (p : ℝ) ≤ (3 : ℝ) ^ (3 * m) := by exact_mod_cast hp_le_3m
    have hl := Real.log_le_log hp_pos hp_le_r
    rw [Real.log_pow] at hl
    push_cast at hl
    nlinarith
  have hp_ge_9 : (9 : ℝ) ≤ (p : ℝ) := by
    have h3 : 3 ≤ m₀ := le_max_right M₀ 3
    have h27 : 27 ≤ 3 ^ m₀ := by
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ m₀ := Nat.pow_le_pow_right (by norm_num) h3
    have hp9 : 9 ≤ p := by dsimp [P₀] at hpP₀; nlinarith
    exact_mod_cast hp9
  have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
    have hexp1 : Real.exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hp_ge_9
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith
  have hloglogp_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos hlogp_gt1
  have hloglogp_le : Real.log (Real.log (p : ℝ)) ≤ 2 * Real.log ((m : ℝ) + 3) := by
    have h6_le_sq : Real.log (p : ℝ) ≤ ((m : ℝ) + 3) ^ 2 := by nlinarith
    have hl := Real.log_le_log hlogp_pos h6_le_sq
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hden_le : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 ≤
      24 * (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by
    have hsq_le : Real.log (Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.log ((m : ℝ) + 3)) ^ 2 :=
      pow_le_pow_left₀ hloglogp_pos.le hloglogp_le 2
    calc
      Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2
        ≤ (6 * (m : ℝ)) * (2 * Real.log ((m : ℝ) + 3)) ^ 2 :=
          mul_le_mul hlogp_le hsq_le (by positivity) (by positivity)
      _ = 24 * (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2 := by ring
  have hden_pos : 0 < Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2 := by positivity
  calc
    (E.card : ℝ)
      ≤ C * (p : ℝ) / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) := hE_C
    _ = 24 * C * (p : ℝ) / (24 * (m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2) := by
        field_simp [hm_pos.ne', hlogm3_pos.ne']
    _ ≤ 24 * C * (p : ℝ) / (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3
