import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ n.factorization p

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 1 →
    K < n.factorization p →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ n.factorization q)).card ≤ K
def H3 : Prop :=
  ∀ p q e : ℕ, p.Prime → q.Prime → q ≠ p →
    p ∣ 1 + q ^ (e % (p - 1)) → p ∣ 1 + q ^ e


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4.H1 := by
  rintro hcount ⟨K, hlarge⟩ hlift
  refine ⟨K, ?_⟩
  intro n hn hc p hp ho hmod _
  by_cases hsmall : n.factorization p ≤ K
  · exact (hcount n hn p hp ho).trans hsmall
  · apply le_trans _ (hlarge n hn hc p hp ho hmod (by omega))
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hm, hne, hd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hm, hne, hlift p q _ hp (Nat.prime_of_mem_primeFactors hm) hne hd⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1
