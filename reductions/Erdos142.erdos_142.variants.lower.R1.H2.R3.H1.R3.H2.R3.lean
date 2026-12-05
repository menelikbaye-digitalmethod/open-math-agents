import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3
import Mathlib

/-!
# Mesoscopic Cyclic Window-Sampling Reduction at Ternary Scales (`k ≥ 5`, Stretched-Exponential)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H2` (stretched-exponential
upper bound `A.card ≤ C' * p * exp(-c' * (log p)^ε)` for `k`-AP-free subsets of `ZMod p`, `k ≥ 5`)
into:

1. `H1` (cyclic window-sampling submultiplicativity): for `k ≥ 4`, prime `p`, and `1 ≤ M ≤ p`,
   `M * E.card ≤ p * r k M`.
2. `H2` (ternary-scale stretched-exponential saving): for all `k ≥ 5`,
   `r k (3 ^ m) ≤ C * 3 ^ m * exp(-c * m^ε)` for all `m ≥ 2`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3

open Erdos142 Real

/-- Translation-averaging window inequality bounding `E.card` in `ZMod p` by `r k M` for `1 ≤ M ≤ p`. -/
def H1 : Prop :=
  ∀ (k p M : ℕ), 4 ≤ k → p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r k M

/-- Stretched-exponential upper bound for `r k (3 ^ m)` (`k ≥ 5`) along ternary scales `m ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m → (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, htern⟩ := h2 k hk
  let c' : ℝ := c / (6 : ℝ) ^ ε
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max C (Real.exp (c' * Real.log 81 ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c', ε, hC', hc', hε, ?_⟩
  intro p hp A hno
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  by_cases hp81 : 81 ≤ p
  · let s : ℕ := Nat.sqrt p
    let m : ℕ := Nat.log 3 s
    let M : ℕ := 3 ^ m
    have hs_ge : 9 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_pos : 0 < s := by omega
    have hm_ge_2 : 2 ≤ m :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 3) (by omega : 3 ^ 2 ≤ s)
    have hM1 : 1 ≤ M := Nat.one_le_pow m 3 (by norm_num)
    have hMs : M ≤ s := Nat.pow_log_le_self 3 hs_pos.ne'
    have hMp : M ≤ p := hMs.trans (Nat.sqrt_le_self p)
    have hwin : (M : ℝ) * (A.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := by
      exact_mod_cast h1 k p M (by omega) hp hM1 hMp A hno
    have hrM : (r k M : ℝ) ≤ C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := htern m hm_ge_2
    have hM_cast : (M : ℝ) = (3 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hA_m : (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := by
      rw [hM_cast] at hwin
      have hmul : (3 : ℝ) ^ m * (A.card : ℝ) ≤
          (3 : ℝ) ^ m * (C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by
        calc
          (3 : ℝ) ^ m * (A.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := hwin
          _ ≤ (p : ℝ) * (C * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) :=
              mul_le_mul_of_nonneg_left hrM hp_pos.le
          _ = (3 : ℝ) ^ m * (C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε)) := by ring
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
    have hdiv_le : Real.log (p : ℝ) / 6 ≤ (m : ℝ) := by linarith
    have hrpow : (Real.log (p : ℝ) / 6) ^ ε ≤ (m : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hdiv_le hε.le
    rw [Real.div_rpow hlogp_pos.le (by norm_num) ε] at hrpow
    have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (p : ℝ) ^ ε) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
      have heq : c * (Real.log (p : ℝ) ^ ε / (6 : ℝ) ^ ε) = c' * Real.log (p : ℝ) ^ ε := by
        dsimp [c']; ring
      linarith
    calc
      (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * (m : ℝ) ^ ε) := hA_m
      _ ≤ C' * (p : ℝ) * Real.exp (-c' * Real.log (p : ℝ) ^ ε) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) hexp_le
            (Real.exp_nonneg _) (by positivity)
  · have : Fact p.Prime := ⟨hp⟩
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have hc1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
      rw [ZMod.card] at hc1
      exact_mod_cast hc1
    have hlogp_le_81 : Real.log (p : ℝ) ≤ Real.log 81 :=
      Real.log_le_log hp_pos (by exact_mod_cast (show p ≤ 81 by omega))
    have hrpow81 : Real.log (p : ℝ) ^ ε ≤ Real.log 81 ^ ε :=
      Real.rpow_le_rpow hlogp_pos.le hlogp_le_81 hε.le
    have hexp_C' : Real.exp (c' * Real.log (p : ℝ) ^ ε) ≤ C' :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow81 hc'.le)).trans (le_max_right _ _)
    calc
      (A.card : ℝ) ≤ (p : ℝ) := hA_le_p
      _ = (Real.exp (c' * Real.log (p : ℝ) ^ ε) * Real.exp (-c' * Real.log (p : ℝ) ^ ε)) *
            (p : ℝ) := by
          rw [← Real.exp_add]; simp
      _ = Real.exp (c' * Real.log (p : ℝ) ^ ε) * (p : ℝ) *
            Real.exp (-c' * Real.log (p : ℝ) ^ ε) := by ring
      _ ≤ C' * (p : ℝ) * Real.exp (-c' * Real.log (p : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_C' hp_pos.le)
            (Real.exp_nonneg _)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3
