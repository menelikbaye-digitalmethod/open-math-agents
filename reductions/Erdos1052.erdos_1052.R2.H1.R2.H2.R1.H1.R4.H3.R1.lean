import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3.R1 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1

def H1 : Prop :=
  ∀ p x e : ℕ, p.Prime → p % 8 = 5 → 4 ∣ e → ¬ p ∣ 1 + x ^ e

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 5 →
    padicValNat 2 (p - 1) = 2 →
      (n.primeFactors.filter (fun q => n.factorization q % 2 = 1 ∧ q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 5 →
    padicValNat 2 (p - 1) = 2 →
      (n.primeFactors.filter (fun q => n.factorization q % 4 = 2 ∧ q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4.H3 := by
  rintro hfour ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, ?_⟩
  intro n hn hc p hp hodd hmod hv
  specialize ha n hn hc p hp hodd hmod hv
  specialize hb n hn hc p hp hodd hmod hv
  apply le_trans _ (Nat.add_le_add ha hb)
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hq, hne, hd⟩ := Finset.mem_filter.mp hq
  have hperiod : 4 ∣ p - 1 := by omega
  have hnon : ¬ 4 ∣ n.factorization q := by
    intro he
    exact hfour p q _ hp hmod ((Nat.dvd_mod_iff hperiod).mpr he) hd
  apply Finset.mem_union.mpr
  by_cases ho : n.factorization q % 2 = 1
  · exact Or.inl (Finset.mem_filter.mpr ⟨hq, ho, hne, hd⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hq, by omega, hne, hd⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1
