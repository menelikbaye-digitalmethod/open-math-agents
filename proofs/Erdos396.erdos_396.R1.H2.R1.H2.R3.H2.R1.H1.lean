import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H1`

By Kummer's theorem (`Nat.factorization_choose'`), `n.centralBinom.factorization p` equals
the number of `j ∈ Ico 1 (Nat.log p (2 * n) + 1)` with `p ^ j ≤ 2 * (n % p ^ j)`. Hence
any witness `j` forces `1 ≤ n.centralBinom.factorization p`, so `p ∣ n.centralBinom`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro p n hp ⟨j, hj1, hjlog, hjcarry⟩
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    refine Finset.card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩⟩
    · rw [← two_mul]; omega
    · rw [← two_mul]; exact hjcarry
  exact (hp.dvd_iff_one_le_factorization (ne_of_gt (Nat.centralBinom_pos n))).mpr hpos
