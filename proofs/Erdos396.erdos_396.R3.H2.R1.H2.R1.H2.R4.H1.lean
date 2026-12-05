import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  have hterm : ∀ j : ℕ, (2 * n) / p ^ j - 2 * (n / p ^ j) =
      if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
    intro j
    have hq : 0 < p ^ j := Nat.pow_pos (Nat.Prime.pos hp)
    set q := p ^ j
    have hmod : n % q < q := Nat.mod_lt n hq
    have h2 : 2 * (n % q) < 2 * q := Nat.mul_lt_mul_of_pos_left hmod (by decide : 0 < 2)
    have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
      calc
        2 * n = 2 * (q * (n / q) + n % q) := by rw [Nat.div_add_mod n q]
        _ = 2 * (q * (n / q)) + 2 * (n % q) := Nat.mul_add _ _ _
        _ = 2 * q * (n / q) + 2 * (n % q) := by rw [Nat.mul_assoc]
        _ = q * 2 * (n / q) + 2 * (n % q) := by rw [Nat.mul_comm 2 q]
        _ = q * (2 * (n / q)) + 2 * (n % q) := by rw [Nat.mul_assoc]
    have hdiv : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
      rw [hsum]
      exact Nat.mul_add_div hq (2 * (n / q)) (2 * (n % q))
    rw [hdiv, Nat.add_sub_cancel_left]
    by_cases hle : q ≤ 2 * (n % q)
    · rw [if_pos hle]
      have hge : 1 ≤ (2 * (n % q)) / q :=
        (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.one_mul] using hle)
      have hlt2 : (2 * (n % q)) / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr h2
      omega
    · rw [if_neg hle]
      rw [Nat.not_le] at hle
      exact Nat.div_eq_of_lt hle
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  exact (Finset.sum_boole (fun j => p ^ j ≤ 2 * (n % p ^ j)) (Finset.Ico 1 (2 * n + 1))).symm
