import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2

-- The product of the unitary divisor factors is twice n. Hence a single
-- factor supplies the unique copy of 3, whether or not that factor comes from 2.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 = 1 →
    (n.primeFactors.filter fun q => 3 ∣ 1 + q ^ n.factorization q).card = 1

-- Bound the number of prime powers whose unitary divisor sum is coprime to 3.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    2 ≤ padicValNat 2 n →
    (n.primeFactors.filter fun q => ¬ 3 ∣ 1 + q ^ n.factorization q).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2.H1 := by
  rintro hthree ⟨K, hK⟩
  have hfin := (Set.finite_Iic (K + 1)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn a hsq _ hv ha _ _ _
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  have hcard := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
    (fun q => 3 ∣ 1 + q ^ n.factorization q)
  rw [hthree n hn hv] at hcard
  have hrest := hK n hn hsq hv ha
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R2_H1_R2
