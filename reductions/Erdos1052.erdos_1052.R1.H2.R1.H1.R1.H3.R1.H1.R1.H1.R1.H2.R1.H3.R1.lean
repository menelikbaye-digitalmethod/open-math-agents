import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H3
-- Credit: @Ankur-Deka

/-!
The finite forcing list {9, 15, 21, 33, 39} splits into two halves, each forcing a disjoint
set of exceptional primes (9/15/21 force 19,37/31,61/43,547,7; 33/39 force 67,661/79,157), so the
uniform-bound argument separates naturally by which half of the list the witnessing d falls in.
H1 handles d ∈ {9, 15, 21}; H2 handles d ∈ {33, 39}; main takes the max of the two bounds.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∃ d ∈ ([9, 15, 21] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 9 → 19 ∣ n ∧ 37 ∣ n) ∧ (d = 15 → 31 ∣ n ∧ 61 ∣ n) ∧
      (d = 21 → 7 ∈ S ∧ 43 ∣ n ∧ 547 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 2 ≤ S.card →
    n.factorization 3 % 6 = 3 → 7 ∣ n →
    (∃ d ∈ ([33, 39] : List ℕ), n.factorization 3 % (2 * d) = d ∧
      (d = 33 → 67 ∣ n ∧ 661 ∣ n) ∧ (d = 39 → 79 ∣ n ∧ 157 ∣ n)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max K1 K2, ?_⟩
  intro n hn S hS h3S h2S hmod h7 hd hz
  obtain ⟨d, hdmem, hmodeq, hc9, hc15, hc21, hc33, hc39⟩ := hd
  have hcases : d = 9 ∨ d = 15 ∨ d = 21 ∨ d = 33 ∨ d = 39 := by simpa using hdmem
  rcases hcases with h9 | h15 | h21 | h33 | h39
  · exact le_trans
      (h1 n hn S hS h3S h2S hmod h7 ⟨d, by rw [h9]; decide, hmodeq, hc9, hc15, hc21⟩ hz)
      (le_max_left _ _)
  · exact le_trans
      (h1 n hn S hS h3S h2S hmod h7 ⟨d, by rw [h15]; decide, hmodeq, hc9, hc15, hc21⟩ hz)
      (le_max_left _ _)
  · exact le_trans
      (h1 n hn S hS h3S h2S hmod h7 ⟨d, by rw [h21]; decide, hmodeq, hc9, hc15, hc21⟩ hz)
      (le_max_left _ _)
  · exact le_trans
      (h2 n hn S hS h3S h2S hmod h7 ⟨d, by rw [h33]; decide, hmodeq, hc33, hc39⟩ hz)
      (le_max_right _ _)
  · exact le_trans
      (h2 n hn S hS h3S h2S hmod h7 ⟨d, by rw [h39]; decide, hmodeq, hc33, hc39⟩ hz)
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
