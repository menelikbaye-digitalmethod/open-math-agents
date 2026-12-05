import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1

-- Bound the prime-power components whose successor escapes both odd primes.
def H1 : Prop :=
  ∀ b : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    n.factorization 3 = b →
    (((n.primeFactors.erase 2).erase 3).filter (fun p =>
      ¬ (p % 3 = 2 ∧ Odd (n.factorization p)) ∧ ¬ 5 ∣ 1 + p ^ n.factorization p)).card ≤ K

-- Control the multiplicity available at the auxiliary prime.
def H2 : Prop :=
  ∀ b : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    n.factorization 3 = b → n.factorization 5 ≤ L

lemma five_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)).card ≤ n.factorization 5 := by
  obtain ⟨hpos, he⟩ := OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2.sum_udiv_eq_prod hpos.ne'] at he
  have hv := congrArg (fun m : ℕ => m.factorization 5) he
  change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 5 = (2 * n).factorization 5 at hv
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply] at hv
  have hz : (2 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [hz, zero_add] at hv
  rw [← hv, Finset.card_filter]
  apply Finset.sum_le_sum
  intro p hp
  split_ifs with h
  · exact (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 5) (by positivity)).mp h
  · exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2.H2 := by
  intro hr hv b
  obtain ⟨K, hK⟩ := hr b
  obtain ⟨L, hL⟩ := hv b
  refine ⟨K + L, ?_⟩
  intro n hn hd hb
  let S := ((n.primeFactors.erase 2).erase 3).filter
    (fun p => ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let P := fun p : ℕ => 5 ∣ 1 + p ^ n.factorization p
  have hcovered : (S.filter P).card ≤ L := by
    refine (Finset.card_le_card ?_).trans ((five_budget hn).trans (hL n hn hd hb))
    intro p hp
    obtain ⟨hs, h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1), h⟩
  have hrest : (S.filter (fun p => ¬ P p)).card ≤ K := by
    simpa [S, P, Finset.filter_filter] using hK n hn hd hb
  change S.card ≤ K + L
  have := Finset.card_filter_add_card_filter_not (s := S) P
  omega

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R2_H2_R1
