import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3
import Mathlib

/-!
# Ternary Mesoscopic Cyclic Window-Sampling Reduction (`k ≥ 4`, Stretched-Exponential)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H1` into:

1. `H1` (cyclic window-sampling submultiplicativity): for `k ≥ 4`, prime `p`, and `1 ≤ M ≤ p`,
   `M * E.card ≤ p * r k M`.
2. `H2` (ternary-scale stretched-exponential bound): for each `k ≥ 4`,
   `r k (3 ^ m) ≤ C * 3 ^ m * exp(-c * m^ε)` for all `m ≥ 2`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2

open Erdos142 Real

/-- Translation-averaging window inequality bounding `E.card` in `ZMod p` by `r k M` for `1 ≤ M ≤ p`. -/
def H1 : Prop :=
  ∀ (k p M : ℕ), 4 ≤ k → p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r k M

/-- Stretched-exponential upper bound for `r k (3 ^ m)` along ternary scales `m ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 2 ≤ m → (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, htern⟩ := h2 k hk
  let c' : ℝ := c / (6 : ℝ) ^ ε
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max C (exp (c' * log 81 ^ ε))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c', ε, hC', hc', hε, ?_⟩
  intro p hp B hB
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hno : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B := by
    rintro ⟨a, d, hd, hmem⟩
    exact hd (hB a d (fun i => hmem i.val i.isLt))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < log (p : ℝ) := log_pos (by exact_mod_cast hp.one_lt)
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
    have hwin : (M : ℝ) * (B.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := by
      exact_mod_cast h1 k p M hk hp hM1 hMp B hno
    have hrM : (r k M : ℝ) ≤ C * (3 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε) := htern m hm_ge_2
    have hM_cast : (M : ℝ) = (3 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hB_m : (B.card : ℝ) ≤ C * (p : ℝ) * exp (-c * (m : ℝ) ^ ε) := by
      rw [hM_cast] at hwin
      have hmul : (3 : ℝ) ^ m * (B.card : ℝ) ≤
          (3 : ℝ) ^ m * (C * (p : ℝ) * exp (-c * (m : ℝ) ^ ε)) := by
        calc
          (3 : ℝ) ^ m * (B.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := hwin
          _ ≤ (p : ℝ) * (C * (3 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε)) :=
              mul_le_mul_of_nonneg_left hrM hp_pos.le
          _ = (3 : ℝ) ^ m * (C * (p : ℝ) * exp (-c * (m : ℝ) ^ ε)) := by ring
      exact le_of_mul_le_mul_left hmul h3m_pos
    have hs_lt : s < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) s
    have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
    have hp_le1 : p ≤ 3 ^ (m + 1) * 3 ^ (m + 1) :=
      (Nat.le_of_lt hp_lt).trans (Nat.mul_le_mul hs_lt hs_lt)
    have hpow_eq : 3 ^ (m + 1) * 3 ^ (m + 1) = 3 ^ (2 * m + 2) := by
      rw [← pow_add]; congr 1; omega
    have hp_le_3m : p ≤ 3 ^ (3 * m) :=
      hp_le1.trans (hpow_eq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hlog3_le : log 3 ≤ 2 := by
      have hexp2 : (3 : ℝ) ≤ exp 2 := by
        have h1 := exp_one_gt_d9
        have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        nlinarith
      simpa [log_exp] using log_le_log (by norm_num) hexp2
    have hlogp_le : log (p : ℝ) ≤ 6 * (m : ℝ) := by
      have hp_le_r : (p : ℝ) ≤ (3 : ℝ) ^ (3 * m) := by exact_mod_cast hp_le_3m
      have hl := log_le_log hp_pos hp_le_r
      rw [log_pow] at hl
      push_cast at hl
      nlinarith
    have hdiv_le : log (p : ℝ) / 6 ≤ (m : ℝ) := by linarith
    have hrpow : (log (p : ℝ) / 6) ^ ε ≤ (m : ℝ) ^ ε :=
      rpow_le_rpow (by positivity) hdiv_le hε.le
    rw [div_rpow hlogp_pos.le (by norm_num) ε] at hrpow
    have hexp_le : exp (-c * (m : ℝ) ^ ε) ≤ exp (-c' * log (p : ℝ) ^ ε) := by
      apply exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
      have heq : c * (log (p : ℝ) ^ ε / (6 : ℝ) ^ ε) = c' * log (p : ℝ) ^ ε := by
        dsimp [c']; ring
      linarith
    calc
      (B.card : ℝ) ≤ C * (p : ℝ) * exp (-c * (m : ℝ) ^ ε) := hB_m
      _ ≤ C' * (p : ℝ) * exp (-c' * log (p : ℝ) ^ ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) hexp_le
            (exp_nonneg _) (by positivity)
  · have : Fact p.Prime := ⟨hp⟩
    have hB_le_p : (B.card : ℝ) ≤ (p : ℝ) := by
      have hc1 : B.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ B
      rw [ZMod.card] at hc1
      exact_mod_cast hc1
    have hlogp_le_81 : log (p : ℝ) ≤ log 81 :=
      log_le_log hp_pos (by exact_mod_cast (show p ≤ 81 by omega))
    have hrpow81 : log (p : ℝ) ^ ε ≤ log 81 ^ ε :=
      rpow_le_rpow hlogp_pos.le hlogp_le_81 hε.le
    have hexp_C' : exp (c' * log (p : ℝ) ^ ε) ≤ C' :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow81 hc'.le)).trans (le_max_right _ _)
    calc
      (B.card : ℝ) ≤ (p : ℝ) := hB_le_p
      _ = (exp (c' * log (p : ℝ) ^ ε) * exp (-c' * log (p : ℝ) ^ ε)) * (p : ℝ) := by
          rw [← exp_add]; simp
      _ = exp (c' * log (p : ℝ) ^ ε) * (p : ℝ) * exp (-c' * log (p : ℝ) ^ ε) := by ring
      _ ≤ C' * (p : ℝ) * exp (-c' * log (p : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_C' hp_pos.le)
            (exp_nonneg _)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2
