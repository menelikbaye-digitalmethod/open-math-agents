import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R3.H2.R14.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_m3 (p e : ℕ) (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨h2, s, rfl⟩ := h
  have h4 : 4 ^ s % 3 = 1 := by (rw [Nat.pow_mod]) <;> norm_num
  have hm : p ^ (2 * s + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul]
    norm_num
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H2
  intro a
  have hm0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hsplit : (2 ^ a + 1).primeFactors.card =
      ((2 ^ a + 1).primeFactors.filter (fun p => p < 16)).card +
      ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card := by
    first
      | exact (Finset.card_filter_add_card_filter_not _).symm
      | exact (Finset.filter_card_add_filter_neg_card_eq_card _).symm
  have hA : ((2 ^ a + 1).primeFactors.filter (fun p => p < 16)).card ≤ 6 := by
    have hsub : (2 ^ a + 1).primeFactors.filter (fun p => p < 16) ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpS, hp16⟩ := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpS
      interval_cases p <;> first | (exfalso; norm_num at hpp; done) | simp
    calc _ ≤ ({2, 3, 5, 7, 11, 13} : Finset ℕ).card := Finset.card_le_card hsub
      _ = 6 := by decide
  have hB : 16 ^ ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card ≤ 2 ^ a + 1 := by
    calc 16 ^ ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card
        = ∏ p ∈ (2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16), 16 := (Finset.prod_const 16).symm
      _ ≤ ∏ p ∈ (2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16), p :=
          Finset.prod_le_prod' (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
      _ ≤ ∏ p ∈ (2 ^ a + 1).primeFactors, p :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
            (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
      _ ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  have h2 : 2 ^ a + 1 ≤ 2 ^ (a + 1) := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := a); omega
  have h16 : 16 ^ ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card =
      2 ^ (4 * ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card) := by
    rw [pow_mul]; norm_num
  have hb4 : 4 * ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card ≤ a + 1 := by
    by_contra hcon
    have hle : 2 ^ (a + 2) ≤ 2 ^ (4 * ((2 ^ a + 1).primeFactors.filter (fun p => ¬ p < 16)).card) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h22 : 2 ^ (a + 2) = 2 * 2 ^ (a + 1) := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  omega

end ODStep_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H2 := ODStep_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H2.leaf
