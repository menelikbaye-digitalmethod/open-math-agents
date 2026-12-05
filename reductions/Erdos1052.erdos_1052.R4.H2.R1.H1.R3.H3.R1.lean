import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1

/-- Count components whose full prime power is supplied by internal factors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    (S.filter (fun q => q ^ n.factorization q ∣ ∏ p ∈ S, (1 + p ^ n.factorization p))).card ≤ B

/-- An expanding finite-set iteration stabilizes within the number of initially missing vertices. -/
def H2 : Prop :=
  ∀ (S I : Finset ℕ) (F : Finset ℕ → Finset ℕ), I ⊆ S →
    (∀ A ⊆ S, A ⊆ F A ∧ F A ⊆ S) →
    ∀ d : ℕ, (S \ I).card ≤ d → ∀ k : ℕ, (F^[k]) I ⊆ (F^[d]) I

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3.H3 := by
  rintro ⟨B, hB⟩ hiter
  refine ⟨B, fun n hn => ?_⟩
  classical
  intro S I F q hq
  obtain ⟨k, hk⟩ := hq
  apply hiter S I F (Finset.filter_subset _ _) _ B _ k hk
  · intro A hA
    refine ⟨Finset.subset_union_left, Finset.union_subset hA ?_⟩
    intro r hr
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_filter.mp hp).1
  · apply le_trans (Finset.card_le_card ?_) (hB n hn)
    intro r hr
    obtain ⟨hrS, hrI⟩ := Finset.mem_sdiff.mp hr
    have hrP := (Finset.mem_filter.mp hrS).1
    let u := ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p)
    have hcop : Nat.Coprime (r ^ n.factorization r) u := by
      apply Nat.Coprime.pow_left
      apply (Nat.prime_of_mem_primeFactors hrP).coprime_iff_not_dvd.mpr
      exact fun h => hrI (Finset.mem_filter.mpr ⟨hrS, h⟩)
    refine Finset.mem_filter.mpr ⟨hrS, hcop.dvd_of_dvd_mul_left ?_⟩
    dsimp only [u]
    rw [Finset.prod_sdiff (show S ⊆ n.primeFactors from Finset.filter_subset _ _),
      OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact (Nat.ordProj_dvd n r).trans (dvd_mul_left n 2)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1
