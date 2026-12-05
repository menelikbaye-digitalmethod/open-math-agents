import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R2.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H2

open Filter

private lemma poly_log_eventually_le_pow2 (a b C : ℕ) :
    ∃ T0 : ℕ, ∀ t ≥ T0, (a * (t + 1) + b) ^ C ≤ 2 ^ t := by
  have htend : Tendsto (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (t + 1)) atTop (nhds 0) :=
    (tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hKpos : (0 : ℝ) < (2 : ℝ) * ((a + b : ℕ) + 1 : ℝ) ^ C := by positivity
  have hev := htend.eventually (gt_mem_nhds (inv_pos.mpr hKpos))
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hev
  refine ⟨T0, fun t ht => ?_⟩
  have hlt := hT0 t ht
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (t + 1) := by positivity
  have hmul : ((t + 1 : ℕ) : ℝ) ^ C * ((2 : ℝ) * ((a + b : ℕ) + 1 : ℝ) ^ C) ≤
      (2 : ℝ) ^ (t + 1) := by
    have h1 := (div_lt_iff₀ h2pos).mp hlt
    have h2 := mul_lt_mul_of_pos_left h1 hKpos
    rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul, mul_comm] at h2
    exact h2.le
  have hle_base : (a * (t + 1) + b : ℝ) ≤ ((a + b : ℕ) + 1 : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hpow_le : (a * (t + 1) + b : ℝ) ^ C ≤
      ((a + b : ℕ) + 1 : ℝ) ^ C * ((t + 1 : ℕ) : ℝ) ^ C := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle_base C
  have hreal : ((a * (t + 1) + b : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ t := by
    have h2eq : (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ t * 2 := pow_succ 2 t
    push_cast at hmul hpow_le ⊢
    linarith
  exact_mod_cast hreal

private theorem main_proof :
    ∀ C M : ℕ, ∀ᶠ j : ℕ in atTop, ∃ m : ℕ,
      M ≤ m ∧ j ^ 3 + 1 ≤ 2 ^ m ∧ m ^ C ≤ j := by
  intro C M
  obtain ⟨T0, hT0⟩ := poly_log_eventually_le_pow2 3 1 C
  rw [eventually_atTop]
  refine ⟨2 ^ max T0 M, fun j hj => ?_⟩
  let t := Nat.log 2 j
  have ht_ge : max T0 M ≤ t := Nat.le_log_of_pow_le (by decide) hj
  let m := 3 * (t + 1) + 1
  refine ⟨m, by omega, ?_, ?_⟩
  · have hlt : j < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) j
    have h3 : j ^ 3 ≤ 2 ^ (3 * (t + 1)) := by
      calc j ^ 3 ≤ (2 ^ (t + 1)) ^ 3 := Nat.pow_le_pow_left hlt.le 3
        _ = 2 ^ (3 * (t + 1)) := by rw [← pow_mul, mul_comm]
    have hpos : 1 ≤ 2 ^ (3 * (t + 1)) := Nat.one_le_two_pow
    rw [show 2 ^ m = 2 ^ (3 * (t + 1)) * 2 by exact pow_succ 2 _]
    omega
  · calc m ^ C = (3 * (t + 1) + 1) ^ C := rfl
      _ ≤ 2 ^ t := hT0 t (le_trans (le_max_left _ _) ht_ge)
      _ ≤ j := Nat.pow_log_le_self 2 (by
          have : 0 < 2 ^ max T0 M := pow_pos (by decide) _
          omega)

end OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H2.main_proof
