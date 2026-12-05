import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ D k a : ℕ, ∀ T : Finset ℕ,
    Odd D → 1 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
    (∑ p ∈ T, (1 + p).factorization 2) = a + 1 - k ∧ T.card ≤ a + 1 - k

def H2 : Prop :=
  ∀ D k a : ℕ, ∀ T : Finset ℕ,
    Odd D → 1 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
    (∏ p ∈ T, ordCompl[2] (1 + p)) ∣ D * (∏ p ∈ T, p) ∧
    ∀ p ∈ T, 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p

def H3 : Prop :=
  ∀ q k₀ j : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    {a : ℕ | k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
        (∑ p ∈ S', (1 + p).factorization 2) = a + 1 - k₀ ∧
        (∏ p ∈ S', ordCompl[2] (1 + p)) ∣ q ^ j * (∏ p ∈ S', p) ∧
        ∀ p ∈ S', 2 * ordCompl[2] (1 + p) ≤ 1 + p ∧ ordCompl[2] (1 + p) < p}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3.H1 := by
  intro hH1 hH2 hH3 q k₀ j hq hq2 hk0 hj hlt
  refine (hH3 q k₀ j hq hq2 hk0 hj hlt).subset fun a ha => ?_
  obtain ⟨hak, hndvd, hsqf, S', hS1, hSlen, hSp, h2dvd, hqdvd, hbal⟩ := ha
  have hD : Odd (q ^ j) := (hq.odd_of_ne_two hq2).pow
  have hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hSp p hp).1, (hSp p hp).2.1⟩
  obtain ⟨hsum, _⟩ := hH1 (q ^ j) k₀ a S' hD (by omega) hS' hbal
  obtain ⟨hodd, hdesc⟩ := hH2 (q ^ j) k₀ a S' hD (by omega) hS' hbal
  exact ⟨hak, hndvd, hsqf, S', hS1, hSlen, hSp, h2dvd, hqdvd, hbal, hsum, hodd, hdesc⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1
