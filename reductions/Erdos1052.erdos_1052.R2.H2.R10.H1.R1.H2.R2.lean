import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 0 < a → (∀ q ∈ P, q.Prime ∧ q ≠ 2) →
    (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q) →
    (a.factorization 2 = 2 → 17 ∈ P) ∧
    (a.factorization 2 = 3 → 257 ∈ P ∧ 43 ∈ P ∧ 11 ∈ P)

def H2 : Prop :=
  {a : ℕ | ((a.factorization 2 = 2 ∧ 92 ≤ a ∧ ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a) ∨
     (a.factorization 2 = 3 ∧ 40 ≤ a ∧ ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a)) ∧
    ∃ P : Finset ℕ,
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
        q ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)) ∧
      (a.factorization 2 = 2 → 17 ∈ P) ∧
      (a.factorization 2 = 3 → 257 ∈ P ∧ 43 ∈ P ∧ 11 ∈ P) ∧
      (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H2 := by
  intro force finite
  apply finite.subset
  rintro a ⟨shape, S, _, _, hpS, E⟩
  have ha : 0 < a := by
    rcases shape with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega
  obtain ⟨hpr, hout, heq⟩ := Core42255027.balance_of_test (by omega : 0 < a) hpS E
  have hp_core : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := fun q h => by
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1, (hpr q h).2, hh⟩
  obtain ⟨_, _, hrest, hnat, _, _⟩ := Core3139Seed.residual ha hp_core heq
  obtain ⟨h17, h257⟩ := force a _ ha (fun q h => ⟨(hrest q h).1, (hrest q h).2.1⟩) hnat
  exact ⟨shape, _, hrest, h17, h257, hnat⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2
