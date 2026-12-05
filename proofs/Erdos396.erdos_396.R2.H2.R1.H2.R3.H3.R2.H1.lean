import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R2.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2.H1 := by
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
  exact G

