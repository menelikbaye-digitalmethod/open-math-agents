import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R4.H1`

By Kummer's theorem (`Nat.factorization_choose'`), `p ∣ q.centralBinom` forces
`0 < q.centralBinom.factorization p`, yielding an index `j ∈ Ico 1 (Nat.log p (q + q) + 1)`
with `p ^ j ≤ 2 * (q % p ^ j)`.
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4.H1 := by
  intro p q hp hcb
  have hpos : 0 < q.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero q) hcb
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [mem_filter, mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩

