import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3
-- Credit: @Lenqth

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1

/-! This separates the two uniformity issues in the assigned step.  `H1` asks for
a uniform bound on the number of repeated odd prime components, while `H2`
is the fixed-component-count case. -/

/-- The number of repeated odd prime components is uniformly bounded in this branch. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K

/-- With a fixed bound on the number of repeated odd prime components, the two-adic
exponent is uniformly bounded. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    S.card ≤ K → padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H3 := by
  rintro ⟨K, hK⟩ hfixed
  obtain ⟨A₂, hA₂⟩ := hfixed K
  refine ⟨A₂, fun n hn hnsq S hS hlarge hprod ha4 h4a hord hodd h3 hferm hoddpart
    hsum hz => ?_⟩
  have hcard : S.card ≤ K :=
    hK n hn hnsq S hS hlarge hprod ha4 h4a hord hodd h3 hferm hoddpart hsum hz
  exact hA₂ n hn hnsq S hS hlarge hprod ha4 h4a hord hodd h3 hferm hoddpart hsum hz hcard

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1
