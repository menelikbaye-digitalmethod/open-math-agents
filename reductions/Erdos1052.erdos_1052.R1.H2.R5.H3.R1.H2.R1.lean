import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R1

/-- Bound the distinct prime divisors supplied by the power of two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ s ∈ n.primeFactors, s ≠ 2 → p ≤ s) →
    2 ≤ (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card →
    (1 + 2 ^ n.factorization 2).primeFactors.card ≤ A

/-- Bound the combined prime support of the successors of the odd prime powers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ s ∈ n.primeFactors, s ≠ 2 → p ≤ s) →
    2 ≤ (n.primeFactors.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card →
    ((n.primeFactors.erase 2).biUnion
      (fun q => (1 + q ^ n.factorization q).primeFactors)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n p q r hn hp hp2 hmin hq hr hne hdq hdr
  have hpair : ({r, q} : Finset ℕ) ⊆
      n.primeFactors.filter (fun s => p ∣ 1 + s ^ n.factorization s) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hr, hdr⟩
    · exact Finset.mem_filter.mpr ⟨hq, hdq⟩
  have hc := Finset.card_le_card hpair
  simp [hne] at hc
  specialize hA n p hn hp hp2 hmin hc
  specialize hB n p hn hp hp2 hmin hc
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _ |>.trans (Nat.add_le_add hA hB))
  intro t ht
  have hprod : t ∣ ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ht) 2
  obtain ⟨s, hs, hd⟩ := ((Nat.prime_of_mem_primeFactors ht).prime.dvd_finsetProd_iff _).mp hprod
  have hm : t ∈ (1 + s ^ n.factorization s).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors ht, hd, by omega⟩
  by_cases h : s = 2
  · subst s
    exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨h, hs⟩, hm⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R1
