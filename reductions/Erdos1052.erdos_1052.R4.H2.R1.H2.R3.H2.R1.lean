import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H2.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1

def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors → Odd q →
    3 ≤ n.factorization q → Odd (n.factorization q) →
    ((1 + q ^ n.factorization q) / (1 + q)).minFac ∈ n.primeFactors

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun q => q % 12 = 7 ∧ 7 ≤ q ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  (S.image f).card ≤ K

def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ r ∈ n.primeFactors,
  let S := n.primeFactors.filter (fun q => q % 12 = 7 ∧ 7 ≤ q ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  (S.filter (fun q => f q = r)).card ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3.H2 := by
  rintro hclose ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨M * K, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q % 12 = 7 ∧ 7 ≤ q ∧
    3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  have hf : ∀ r ∈ S.image f, (S.filter (fun q => f q = r)).card ≤ M := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqmem, hmod, _, he, hodd⟩ := Finset.mem_filter.mp hq
    exact hM n hn _ (hclose n q hn hqmem (by exact ⟨q / 2, by omega⟩) he hodd)
  refine (Finset.card_le_card (t := S) ?_).trans
    ((Finset.card_le_mul_card_image S M hf).trans (Nat.mul_le_mul_left M (hK n hn)))
  intro q hq
  obtain ⟨hqmem, hmod, hge, he, ho, _⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqmem, hmod, hge, he, ho⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H2_R1
