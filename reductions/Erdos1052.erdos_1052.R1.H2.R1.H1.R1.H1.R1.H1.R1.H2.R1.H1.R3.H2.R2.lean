import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- Credit: @alanaut24. The cases describe actual residual prime support.
-- The first hypothesis fixes the smallest seven residual primes; the other
-- two exclude the two possible seventh primes.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2
open scoped BigOperators

def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    ∃ q ∈ ({37,43} : Finset ℕ),
      insert q ({5,7,11,13,19,31} : Finset ℕ) ⊆ P ∧
      (∀ p ∈ P, p < q + 1 → p ∈ insert q ({5,7,11,13,19,31} : Finset ℕ))

def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    insert 37 ({5,7,11,13,19,31} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 38 → p ∈ insert 37 ({5,7,11,13,19,31} : Finset ℕ)) → False

def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 2 ^ 80 < a →
    (∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    (2 ^ a + 1) * 256 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 243 * (∏ p ∈ P, p) →
    (∀ q ∈ P, q ∣ 2 ^ a + 1 → 2 ^ 81 ≤ q) → a % 6 = 5 →
    insert 43 ({5,7,11,13,19,31} : Finset ℕ) ⊆ P →
    (∀ p ∈ P, p < 44 → p ∈ insert 43 ({5,7,11,13,19,31} : Finset ℕ)) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  intro hforce h37 h43 a P ha hbig hP E hfloor ha5
  obtain ⟨q, hq, hinc, hbelow⟩ := hforce a P ha hbig hP E hfloor ha5
  have hcases : q = 37 ∨ q = 43 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hq
  rcases hcases with rfl | rfl
  · exact h37 a P ha hbig hP E hfloor ha5 hinc hbelow
  · exact h43 a P ha hbig hP E hfloor ha5 hinc hbelow

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R2
