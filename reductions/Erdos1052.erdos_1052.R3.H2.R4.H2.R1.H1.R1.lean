import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1

open Finset

/-- Every prime outside the forced divisor is supplied by an odd prime component. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors,
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ p ∣ 1 + q ^ n.factorization q

/-- Count the new primes supplied by components occurring to the first power. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (((n.primeFactors.filter fun q => q ≠ 2 ∧ n.factorization q = 1).biUnion
      fun q => (1 + q).primeFactors) \ (1 + 2 ^ padicValNat 2 n).primeFactors).card ≤ B

/-- Count the new primes supplied by components of higher multiplicity. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (((n.primeFactors.filter fun q => q ≠ 2 ∧ 1 < n.factorization q).biUnion
      fun q => (1 + q ^ n.factorization q).primeFactors) \
      (1 + 2 ^ padicValNat 2 n).primeFactors).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1.H1 := by
  rintro h ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨B + C, fun n hn => ?_⟩
  specialize hb n hn
  specialize hc n hn
  apply le_trans _ (Nat.add_le_add hb hc)
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨q, hq, hodd, hd⟩ := h n hn p hp
  obtain ⟨hpn, hout⟩ := mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpn
  by_cases he : n.factorization q = 1
  · simp only [he, pow_one] at hd
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,
      mem_filter.mpr ⟨hq, hodd, he⟩, Nat.mem_primeFactors.mpr ⟨hprime, hd, by omega⟩⟩, hout⟩)
  · have hpos : n.factorization q ≠ 0 := by
      simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hq
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,
      mem_filter.mpr ⟨hq, hodd, by omega⟩,
      Nat.mem_primeFactors.mpr ⟨hprime, hd, by positivity⟩⟩, hout⟩)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1
