import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1

-- A bounded alternating geometric sum bounds both its base and its prime power.
-- Distinct bases then give a bound on the entire product.
def H1 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (T : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ T, 2 ≤ q ∧ 3 ≤ e q ∧ Odd (e q) ∧
      (1 + q ^ e q) / (1 + q) ≤ K) →
    (∏ q ∈ T, q ^ e q) ≤ B

-- The arithmetic bound needed concerns just one odd cofactor at a time.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    ∀ q ∈ T, (1 + q ^ n.factorization q) / (1 + q) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1.H1 := by
  intro hprod hlocal
  obtain ⟨K, hK⟩ := hlocal
  obtain ⟨B, hB⟩ := hprod K
  refine ⟨B, fun n hn hS _ hthree htwo _ _ _ => hB _ _ ?_⟩
  intro q hq
  obtain ⟨hp, _, he, ho⟩ := Finset.mem_filter.mp hq
  exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
    OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1.three_le_of_two_le_and_odd he ho,
    ho, hK n hn hS hthree htwo q hq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1
