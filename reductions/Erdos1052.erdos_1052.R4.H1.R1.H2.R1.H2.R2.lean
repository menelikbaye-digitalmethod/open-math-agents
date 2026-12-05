import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2

/-- Distinct prime factors above the kth root have product dividing m. -/
def H1 : Prop :=
  ∀ m k : ℕ, 0 < m → 0 < k →
    (m.primeFactors.filter (fun p => m < p ^ k)).card < k

/-- Only the factors below a fixed power threshold require a uniform estimate. -/
def H2 : Prop :=
  ∃ k B : ℕ, 0 < k ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter
        (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ^ k ≤ 1 + q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1.H2 := by
  rintro hlarge ⟨k, B, hk, hsmall⟩
  refine ⟨B + (k - 1), ?_⟩
  intro n hn q hq hodd hone
  let S := (1 + q).primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ^ k ≤ 1 + q)
  let L := (1 + q).primeFactors.filter (fun p => 1 + q < p ^ k)
  have hs : S.card ≤ B := hsmall n hn q hq hodd hone
  have hl : L.card < k := hlarge (1 + q) k (by omega) hk
  have hsub : (1 + q).primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ S ∪ L := by
    intro p hp
    obtain ⟨hpf, hpodd, hpone⟩ := Finset.mem_filter.mp hp
    rcases le_or_gt (p ^ k) (1 + q) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, hpodd, hpone, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, h⟩)
  have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le S L)
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
