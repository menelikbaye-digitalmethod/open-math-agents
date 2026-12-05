import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2
import Mathlib

/-!
# Dyadic Mesoscopic Cyclic Window-Sampling Reduction (`k ≥ 4`, Super-Polylogarithmic)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H1` into:

1. `H1` (cyclic window-sampling submultiplicativity): for `k ≥ 4`, prime `p`, and `1 ≤ M ≤ p`,
   `M * E.card ≤ p * r k M`.
2. `H2` (dyadic-scale super-polylogarithmic bound): for each `k ≥ 4`,
   `r k (2 ^ m) ≤ C * 2 ^ m * exp(-c * (log m)^(1 + η))` for all `m ≥ 3`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3

open Erdos142 Real

/-- Translation-averaging window inequality bounding `E.card` in `ZMod p` by `r k M` for `1 ≤ M ≤ p`. -/
def H1 : Prop :=
  ∀ (k p M : ℕ), 4 ≤ k → p.Prime → 1 ≤ M → M ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    M * E.card ≤ p * r k M

/-- Super-polylogarithmic upper bound for `r k (2 ^ m)` along dyadic scales `m ≥ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ m : ℕ, 3 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (log (m : ℝ)) ^ (1 + η))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, c, η, hC, hc, hη, hdyad⟩ := h2 k hk
  have h1η : 0 < 1 + η := by linarith
  let c' : ℝ := c / (2 : ℝ) ^ (1 + η)
  have hc' : 0 < c' := by positivity
  let C' : ℝ := max C (exp (c' * (log (log 64)) ^ (1 + η)))
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨C', c', η, hC', hc', hη, ?_⟩
  intro p hp hp3 A _hsym hno
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlogp_gt1 : 1 < log (p : ℝ) := by
    have hexp1 : exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans exp_one_lt_d9 (by norm_num)) hp_ge3
    simpa [log_exp] using log_lt_log (exp_pos 1) hexp1
  have hlogp_pos : 0 < log (p : ℝ) := by linarith
  have hllp_pos : 0 < log (log (p : ℝ)) := log_pos hlogp_gt1
  by_cases hp64 : 64 ≤ p
  · let s : ℕ := Nat.sqrt p
    let m : ℕ := Nat.log 2 s
    let M : ℕ := 2 ^ m
    have hs_ge : 8 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs_pos : 0 < s := by omega
    have hm_ge_3 : 3 ≤ m :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega : 2 ^ 3 ≤ s)
    have hm_r3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_3
    have hM1 : 1 ≤ M := Nat.one_le_pow m 2 (by norm_num)
    have hMs : M ≤ s := Nat.pow_log_le_self 2 hs_pos.ne'
    have hMp : M ≤ p := hMs.trans (Nat.sqrt_le_self p)
    have hwin : (M : ℝ) * (A.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := by
      exact_mod_cast h1 k p M hk hp hM1 hMp A hno
    have hrM : (r k M : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (log (m : ℝ)) ^ (1 + η)) :=
      hdyad m hm_ge_3
    have hM_cast : (M : ℝ) = (2 : ℝ) ^ m := by dsimp [M]; push_cast; rfl
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hA_m : (A.card : ℝ) ≤ C * (p : ℝ) * exp (-c * (log (m : ℝ)) ^ (1 + η)) := by
      rw [hM_cast] at hwin
      have hmul : (2 : ℝ) ^ m * (A.card : ℝ) ≤
          (2 : ℝ) ^ m * (C * (p : ℝ) * exp (-c * (log (m : ℝ)) ^ (1 + η))) := by
        calc
          (2 : ℝ) ^ m * (A.card : ℝ) ≤ (p : ℝ) * (r k M : ℝ) := hwin
          _ ≤ (p : ℝ) * (C * (2 : ℝ) ^ m * exp (-c * (log (m : ℝ)) ^ (1 + η))) :=
              mul_le_mul_of_nonneg_left hrM hp_pos.le
          _ = (2 : ℝ) ^ m * (C * (p : ℝ) * exp (-c * (log (m : ℝ)) ^ (1 + η))) := by ring
      exact le_of_mul_le_mul_left hmul h2m_pos
    have hs_lt : s < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
    have hp_lt : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
    have hp_le1 : p ≤ 2 ^ (m + 1) * 2 ^ (m + 1) :=
      (Nat.le_of_lt hp_lt).trans (Nat.mul_le_mul hs_lt hs_lt)
    have hpow_eq : 2 ^ (m + 1) * 2 ^ (m + 1) = 2 ^ (2 * m + 2) := by
      rw [← pow_add]; congr 1; omega
    have hp_le_3m : p ≤ 2 ^ (3 * m) :=
      hp_le1.trans (hpow_eq.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hlog2_le : log 2 ≤ 1 := by linarith [log_two_lt_d9]
    have hlogp_le : log (p : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hp_le_r : (p : ℝ) ≤ (2 : ℝ) ^ (3 * m) := by exact_mod_cast hp_le_3m
      have hl := log_le_log hp_pos hp_le_r
      rw [log_pow] at hl
      push_cast at hl
      nlinarith
    have hll_le : log (log (p : ℝ)) ≤ 2 * log (m : ℝ) := by
      have hl := log_le_log hlogp_pos hlogp_le
      rw [log_pow] at hl
      push_cast at hl
      linarith
    have hdiv_le : log (log (p : ℝ)) / 2 ≤ log (m : ℝ) := by linarith
    have hrpow : (log (log (p : ℝ)) / 2) ^ (1 + η) ≤ (log (m : ℝ)) ^ (1 + η) :=
      rpow_le_rpow (by positivity) hdiv_le h1η.le
    rw [div_rpow hllp_pos.le (by norm_num) (1 + η)] at hrpow
    have hexp_le : exp (-c * (log (m : ℝ)) ^ (1 + η)) ≤
        exp (-c' * (log (log (p : ℝ))) ^ (1 + η)) := by
      apply exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
      have heq : c * ((log (log (p : ℝ))) ^ (1 + η) / (2 : ℝ) ^ (1 + η)) =
          c' * (log (log (p : ℝ))) ^ (1 + η) := by
        dsimp [c']; ring
      linarith
    calc
      (A.card : ℝ) ≤ C * (p : ℝ) * exp (-c * (log (m : ℝ)) ^ (1 + η)) := hA_m
      _ ≤ C' * (p : ℝ) * exp (-c' * (log (log (p : ℝ))) ^ (1 + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hp_pos.le) hexp_le
            (exp_nonneg _) (by positivity)
  · have : Fact p.Prime := ⟨hp⟩
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have hc1 : A.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ A
      rw [ZMod.card] at hc1
      exact_mod_cast hc1
    have hlogp_le : log (p : ℝ) ≤ log 64 :=
      log_le_log hp_pos (by exact_mod_cast (show p ≤ 64 by omega))
    have hllp_le : log (log (p : ℝ)) ≤ log (log 64) :=
      log_le_log hlogp_pos hlogp_le
    have hrpow_le : (log (log (p : ℝ))) ^ (1 + η) ≤ (log (log 64)) ^ (1 + η) :=
      rpow_le_rpow hllp_pos.le hllp_le h1η.le
    have hexp_C' : exp (c' * (log (log (p : ℝ))) ^ (1 + η)) ≤ C' :=
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow_le hc'.le)).trans (le_max_right _ _)
    calc
      (A.card : ℝ) ≤ (p : ℝ) := hA_le_p
      _ = (exp (c' * (log (log (p : ℝ))) ^ (1 + η)) *
            exp (-c' * (log (log (p : ℝ))) ^ (1 + η))) * (p : ℝ) := by
          rw [← exp_add]; simp
      _ = exp (c' * (log (log (p : ℝ))) ^ (1 + η)) * (p : ℝ) *
            exp (-c' * (log (log (p : ℝ))) ^ (1 + η)) := by ring
      _ ≤ C' * (p : ℝ) * exp (-c' * (log (log (p : ℝ))) ^ (1 + η)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_C' hp_pos.le)
            (exp_nonneg _)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2_H1_R3
