import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1

-- Credit: @eltociear
-- With q = p^j > 0, 2n = 2(n mod q) + q·2(n/q), so (2n)/q - 2(n/q) = (2(n mod q))/q, which is 1 if q ≤ 2(n mod q) (< 2q) and 0 otherwise.

namespace EltQ_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1

theorem keyB : ∀ p n j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) =
    if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  intro p n j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); linarith
  rw [h2n, Nat.add_mul_div_left _ _ hq, Nat.add_sub_cancel]
  split_ifs with h
  · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · exact Nat.div_eq_of_lt (by omega)
end EltQ_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H1 := EltQ_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.keyB
