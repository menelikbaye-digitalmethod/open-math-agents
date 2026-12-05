import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2

-- A square root congruent to ±2 gives the common covering prime five.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    (q ^ (n.factorization q / 2) % 5 = 2 ∨ q ^ (n.factorization q / 2) % 5 = 3) →
    Even (n.factorization q) →
    5 ∈ n.primeFactors.erase 2 ∧ 5 ∣ 1 + q ^ n.factorization q

-- Only square roots congruent to zero or to ±1 require further primes.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∃ T : Finset ℕ, T ⊆ n.primeFactors.erase 2 ∧ T.card ≤ K ∧
      ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → Even (n.factorization q) →
        q ^ (n.factorization q / 2) % 5 ∈ ({0, 1, 4} : Finset ℕ) →
        ∃ r ∈ T, r ∣ 1 + q ^ n.factorization q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1.H1 := by
  classical
  rintro h ⟨K, hK⟩
  refine ⟨K + 1, fun n hn hs => ?_⟩
  obtain ⟨T, ht, hc, hcov⟩ := hK n hn hs
  let U := (insert 5 T) ∩ (n.primeFactors.erase 2)
  refine ⟨U, Finset.inter_subset_right, ?_, ?_⟩
  · exact (Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_insert_le _ _).trans (by omega))
  · intro q hq
    obtain ⟨hp, hne, he, hev⟩ := Finset.mem_filter.mp hq
    let a := q ^ (n.factorization q / 2) % 5
    by_cases ha : a = 2 ∨ a = 3
    · obtain ⟨hm, hd⟩ := h n q hn hp ha hev
      exact ⟨5, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hm⟩, hd⟩
    · have hb : a < 5 := Nat.mod_lt _ (by decide)
      have hm : a ∈ ({0, 1, 4} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨r, hr, hd⟩ := hcov q hp hne he hev hm
      exact ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hr, ht hr⟩, hd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H1_R2
