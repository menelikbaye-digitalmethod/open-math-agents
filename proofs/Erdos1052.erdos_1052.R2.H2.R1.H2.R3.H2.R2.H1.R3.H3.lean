import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R3

/-! Each odd prime factor of n contributes at least one factor of 2 on the left of the unitary equation. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R2_H1_R3.H3 := by
  intro n hn hprod
  let S := n.primeFactors.erase 2
  have hpos : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0 := by
    intro _ _
    omega
  have hsum :
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
        (2 * n).factorization 2 := by
    rw [← hprod]
    exact (Nat.factorization_prod_apply hpos).symm
  have h2n : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (Nat.ne_of_gt hn)]
    rw [Finsupp.add_apply, Nat.Prime.factorization_self (by decide : Nat.Prime 2), add_comm]
  have hone : ∀ p ∈ S, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hne2 : p ≠ 2 := (mem_erase.mp hp).1
    have hmem : p ∈ n.primeFactors := (mem_erase.mp hp).2
    have hprime : p.Prime := (Nat.mem_primeFactors.mp hmem).1
    have hodd : Odd p := (hprime.eq_two_or_odd').resolve_left hne2
    have hpe : Odd (p ^ n.factorization p) := hodd.pow
    have heven : Even (1 + p ^ n.factorization p) := by
      rw [add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
      exact hpe
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := heven.two_dvd
    exact (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 2)
      (by omega : 1 + p ^ n.factorization p ≠ 0)).mp hdvd
  have hcard : S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
    rw [card_eq_sum_ones]
    exact sum_le_sum hone
  have hsub :
      ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 ≤
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => Nat.zero_le _
  calc
    S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := hcard
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := hsub
    _ = (2 * n).factorization 2 := hsum
    _ = n.factorization 2 + 1 := h2n
