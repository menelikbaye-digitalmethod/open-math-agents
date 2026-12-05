import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1
import Mathlib

/-! Mathlib's digit identity converts the digit bound directly to a Kummer carry. -/

-- First proof: @DPS0340 (#44974).
open Finset in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1.H1 := by
  intro n p r hp hd
  have he : n % p ^ (r + 1) / p ^ r = n / p ^ r % p := by
    rw [pow_succ, Nat.mod_mul_right_div_self]
  have hmul := Nat.mul_le_mul_left (p ^ r) hd
  rw [← he, ← pow_succ] at hmul
  have hc : p ^ (r + 1) ≤ n % p ^ (r + 1) + n % p ^ (r + 1) := by
    nlinarith [Nat.mul_div_le (n % p ^ (r + 1)) (p ^ r)]
  apply Nat.dvd_of_factorization_pos
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (by omega : Nat.log p (n + n) < r + 2 + Nat.log p (n + n))]
  exact (card_pos.mpr ⟨r + 1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩⟩).ne'
