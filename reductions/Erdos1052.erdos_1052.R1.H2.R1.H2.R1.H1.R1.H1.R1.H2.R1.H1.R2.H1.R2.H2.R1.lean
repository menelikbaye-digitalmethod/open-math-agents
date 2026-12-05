import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2

/- The repeated component 65537 limits the kernel. Binary divisibility
   classes and four phases of its exponent narrow the remaining bound. -/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,8191} : Finset ℕ), p ∣ n) →
    (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 →
    65537 ∈ S → padicValNat 2 n % 32 = 16 →
    S.card ≤ 121 ∧ (∀ d ∈ ({185,439,463,565,577,1735,3335,12673,12797,19343,23249,25021,26867,
      33611,33659,33667,35351,38897,40217,40687,44689,45457,46243,47357,47503,49087,
      49915,50719,52531,55151,55945,58637,60031,62113,64699,66277,66679} : Finset ℕ), ¬ d ∣ padicValNat 2 n) ∧
    (∀ j q : ℕ,
      (j,q) ∈ ({(9,70657),(12,4513793),(15,3604481),(17,786433)} : Finset (ℕ × ℕ)) →
      n.factorization 65537 % (2 ^ (j+1)) = 2 ^ j → q ∈ S ∧ Even (n.factorization q))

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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    (∀ d ∈ ({17, 31, 41, 83, 95, 109, 229} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    128 ∣ n.factorization 65537 → 65537 ^ 128 ∣ n →
    (S.card ≤ 121 ∧ (∀ d ∈ ({185,439,463,565,577,1735,3335,12673,12797,19343,23249,25021,26867,
      33611,33659,33667,35351,38897,40217,40687,44689,45457,46243,47357,47503,49087,
      49915,50719,52531,55151,55945,58637,60031,62113,64699,66277,66679} : Finset ℕ), ¬ d ∣ padicValNat 2 n) ∧
    (∀ j q : ℕ,
      (j,q) ∈ ({(9,70657),(12,4513793),(15,3604481),(17,786433)} : Finset (ℕ × ℕ)) →
      n.factorization 65537 % (2 ^ (j+1)) = 2 ^ j → q ∈ S ∧ Even (n.factorization q))) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 1800 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2.H2 := by
  intro hLimited hBound
  obtain ⟨A, hA⟩ := hBound
  refine ⟨A, ?_⟩
  intro n hn hSquare S hS hSize hWeight h4 h3 h5 h7 h19 hN h16 h64 h31
    hSmall h223 h607 h3967 h80 hLowSum hLowPrime h8191 hSimple8191 hPhase
    hOld1 h65537 he16 he64 he128 hOld2 he128dvd hPow
  have hCore : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191} : Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h8191
  apply hA n hn hSquare S hS hSize hWeight h4 h3 h5 h7 h19 hN h16 h64 h31
    hSmall h223 h607 h3967 h80 hLowSum hLowPrime h8191 hSimple8191 hPhase
    hOld1 h65537 he16 he64 he128 hOld2 he128dvd hPow
  exact hLimited n hn S hS (fun p hp => (hSize p hp).2) hWeight hCore hLowSum h65537 hPhase

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R2_H2_R1
