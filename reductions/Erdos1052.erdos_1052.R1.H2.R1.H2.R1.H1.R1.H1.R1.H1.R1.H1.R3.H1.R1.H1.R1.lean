import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R3.H1.R1.H1.R1
-- Upgrades the lower bound on padicValNat 2 n from 48 to 176 (since v₂(n) % 32 = 16, ¬ 3 ∣ v₂(n),
-- and ¬ 7 ∣ v₂(n) leave only v₂(n) = 80 below 176, closed by taking A ≥ 80), and splits the
-- 8-prime even-multiplicity witness set into two 4-prime halves (H1 and H2).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1

open scoped Classical

private lemma le_80_of_lt_176 {v : ℕ} (h32 : v % 32 = 16)
    (hnot3 : ¬ 3 ∣ v) (hnot7 : ¬ 7 ∣ v) (hlt : ¬ 176 ≤ v) :
    v ≤ 80 := by
  have hcases : v ≤ 80 ∨ v = 112 ∨ v = 144 := by omega
  rcases hcases with h | rfl | rfl
  · exact h
  · exact absurd (by decide) hnot7
  · exact absurd (by decide) hnot3

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({4365089, 14379237889, 2478250459649, 70657} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 176 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (∃ p ∈ ({341114881, 170557441, 730882049, 4513793} : Finset ℕ),
      p ^ 2 ∣ n ∧ Even (n.factorization p)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 80 (max A1 A2), ?_⟩
  intro n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
    hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7 ⟨p, hpMem, hp2, hpEven⟩
  by_cases hv : 176 ≤ padicValNat 2 n
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hpMem
    rcases hpMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact le_trans (hA1 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨4365089, by decide, hp2, hpEven⟩) (le_trans (le_max_left A1 A2) (le_max_right 80 _))
    · exact le_trans (hA1 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨14379237889, by decide, hp2, hpEven⟩) (le_trans (le_max_left A1 A2) (le_max_right 80 _))
    · exact le_trans (hA1 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨2478250459649, by decide, hp2, hpEven⟩) (le_trans (le_max_left A1 A2) (le_max_right 80 _))
    · exact le_trans (hA1 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨70657, by decide, hp2, hpEven⟩) (le_trans (le_max_left A1 A2) (le_max_right 80 _))
    · exact le_trans (hA2 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨341114881, by decide, hp2, hpEven⟩) (le_trans (le_max_right A1 A2) (le_max_right 80 _))
    · exact le_trans (hA2 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨170557441, by decide, hp2, hpEven⟩) (le_trans (le_max_right A1 A2) (le_max_right 80 _))
    · exact le_trans (hA2 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨730882049, by decide, hp2, hpEven⟩) (le_trans (le_max_right A1 A2) (le_max_right 80 _))
    · exact le_trans (hA2 n hUP hnsq S hS hSbound hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
        h223 h607 hv hprod5 hS2 h32 h65537 h8192 hS3 hnot3 hnot7
        ⟨4513793, by decide, hp2, hpEven⟩) (le_trans (le_max_right A1 A2) (le_max_right 80 _))
  · exact le_trans (le_80_of_lt_176 h32 hnot3 hnot7 hv) (le_max_left 80 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R1_H1_R1
