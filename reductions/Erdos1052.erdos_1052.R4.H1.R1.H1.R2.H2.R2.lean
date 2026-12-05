import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2

-- Two distinct primes above the square root would have product exceeding m.
def H1 : Prop :=
  ∀ m : ℕ, (m.primeFactors.filter (fun p => m < p ^ 2)).card ≤ 1

def H2 : Prop :=
  ∃ C : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
    let a := n.factorization 2
    let m := 1 + 2 ^ (ordCompl[q] a)
    (1 + 2 ^ a).factorization q + 2 ≤ n.factorization q →
    (2 * q - 1) ^ 2 ≤ m →
    (m.primeFactors.filter (fun p => p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2.H2 := by
  rintro hlarge ⟨C, hsmall⟩
  refine ⟨C + 1, ?_⟩
  intro n q hn ha hq hne
  dsimp only
  intro hv hs
  let m := 1 + 2 ^ (ordCompl[q] (n.factorization 2))
  let S := m.primeFactors.filter (fun p => n.factorization p = 1 ∧ q ∣ 1 + p)
  let L := m.primeFactors.filter (fun p => m < p ^ 2)
  let T := m.primeFactors.filter (fun p => p ^ 2 ≤ m ∧ n.factorization p = 1 ∧ q ∣ 1 + p)
  have hsub : S ⊆ T ∪ L := by
    intro p hp
    obtain ⟨hm, hshift⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_union.mpr
    rcases le_or_gt (p ^ 2) m with h | h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hm, h, hshift⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hm, h⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le T L).trans
    (Nat.add_le_add (hsmall n q hn ha hq hne hv hs) (hlarge m)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2
