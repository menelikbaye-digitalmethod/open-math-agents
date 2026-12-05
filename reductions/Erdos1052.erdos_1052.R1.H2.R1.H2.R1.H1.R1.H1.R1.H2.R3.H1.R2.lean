import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3

-- Reduction: split the bounded count of simple primes p ≥ 5057 into
-- the residue class p % 3 = 1 and its complement. These are disjoint
-- and their union is the whole filtered set, so the two bounds add.
-- Credit: @zangetsu787

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (n.primeFactors.filter (fun p => 5057 ≤ p ∧ n.factorization p = 1 ∧
      p < (padicValNat 2 n + 2)^2 ∧ p % 3 = 1)).card ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (n.primeFactors.filter (fun p => 5057 ≤ p ∧ n.factorization p = 1 ∧
      p < (padicValNat 2 n + 2)^2 ∧ p % 3 ≠ 1)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro hH1 hH2
  rcases hH1 with ⟨A1, hA1⟩
  rcases hH2 with ⟨A2, hA2⟩
  refine ⟨A1 + A2, ?_⟩
  intro n hn hsf S hS hSlo hSprod h4 h3 h5 h7 h19 hN h16 hv h31 hsmall h223 h607 h3967 h48 hprod5
  let F : Finset ℕ := n.primeFactors.filter (fun p => 5057 ≤ p ∧ n.factorization p = 1 ∧
    p < (padicValNat 2 n + 2)^2)
  have ha1 := hA1 n hn hsf S hS hSlo hSprod h4 h3 h5 h7 h19 hN h16 hv h31 hsmall h223 h607 h3967 h48 hprod5
  have ha2 := hA2 n hn hsf S hS hSlo hSprod h4 h3 h5 h7 h19 hN h16 hv h31 hsmall h223 h607 h3967 h48 hprod5
  have ha1p : (F.filter (fun p => p % 3 = 1)).card ≤ A1 := by
    simpa [F, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using ha1
  have ha2p : (F.filter (fun p => p % 3 ≠ 1)).card ≤ A2 := by
    simpa [F, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using ha2
  let F1 : Finset ℕ := F.filter (fun p => p % 3 = 1)
  let F2 : Finset ℕ := F.filter (fun p => p % 3 ≠ 1)
  have hcard : F.card = F1.card + F2.card := by
    have hunion : F1 ∪ F2 = F := by
      ext p
      by_cases h : p % 3 = 1 <;> simp [F1, F2, h]
    have hdisj : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp [F1] at hp1
      simp [F2] at hp2
      exact hp2.2 hp1.2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  change F.card ≤ A1 + A2
  rw [hcard]
  exact Nat.add_le_add ha1p ha2p


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2
