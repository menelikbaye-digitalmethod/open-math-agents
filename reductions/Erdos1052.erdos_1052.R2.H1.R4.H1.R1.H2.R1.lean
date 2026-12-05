import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R1

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    ∀ q ∈ R_even, q ≤ P

def H2 : Prop :=
  ∀ q : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    q ∈ R_even → n.factorization q ≤ A

def H3 : Prop :=
  ∀ (P : ℕ) (A : ℕ → ℕ), ∃ B : ℕ, ∀ (E : Finset ℕ) (f : ℕ → ℕ),
    (∀ q ∈ E, q.Prime ∧ q ≤ P ∧ f q ≤ A q) → (∏ q ∈ E, q ^ f q) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1.H2 := by
  intro hs he hp
  obtain ⟨P, hP⟩ := hs
  change ∀ q : ℕ, ∃ A : ℕ, _ at he
  choose A hA using he
  obtain ⟨B, hB⟩ := hp P A
  refine ⟨B, fun n hn hS h3 ha hsq hv hc hr => ?_⟩
  apply hB
  intro q hq
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1,
    hP n hn hS h3 ha hsq hv hc hr q hq,
    hA q n hn hS h3 ha hsq hv hc hr hq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R1
