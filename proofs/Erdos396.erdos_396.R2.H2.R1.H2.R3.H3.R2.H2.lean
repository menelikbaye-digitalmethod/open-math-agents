import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H2
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2.H2 := by
  have G : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom := by
    intro n p j hp hj h
    haveI := Fact.mk hp
    rw [Nat.centralBinom_eq_two_mul_choose]
    apply dvd_of_one_le_padicValNat
    rw [padicValNat_choose (b := max (Nat.log p (2 * n)) j + 1) (by omega)
      (Nat.lt_succ_of_le (le_max_left _ _)), show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, Nat.lt_succ_of_le (le_max_right _ _)⟩,
      by omega⟩⟩
  intro n p r hp h
  apply G n p (r + 1) hp (by omega)
  have hm : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  have h2 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ h
  rw [mul_left_comm] at h2
  rw [hm, pow_succ]
  exact h2.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))

