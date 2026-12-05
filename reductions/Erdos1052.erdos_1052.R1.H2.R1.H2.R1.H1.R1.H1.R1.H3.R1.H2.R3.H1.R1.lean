import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

/-! Partition the simple primes with no simple successor by the odd part of their shift. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R3.H1
-- Credit: @CataP97

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1

open Finset

/-- Bound the additional simple Mersenne primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => q ∉ ({3, 7, 31} : Finset ℕ) ∧
      1+q = 2^(1+q).factorization 2).card ≤ A

/-- Bound the non-Mersenne simple primes with no simple successor. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    let T := n.primeFactors \ insert 2 S
    (T.filter fun q => (T.filter fun p => p ∣ 1+q).card=0 ∧
      1+q ≠ 2^(1+q).factorization 2).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨3+A1+A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  have hM := h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  have hR := h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
    hSixtyFour h31 hSmall h223 h991 h1783 hFortyEight hMass hCard hOneTwentyEight hRepeated
  let T := n.primeFactors \ insert 2 S
  let Z := T.filter fun q => (T.filter fun p => p ∣ 1+q).card=0
  let K : Finset ℕ := {3, 7, 31}
  let M := T.filter fun q => q ∉ K ∧ 1+q=2^(1+q).factorization 2
  let R := T.filter fun q => (T.filter fun p => p ∣ 1+q).card=0 ∧
    1+q≠2^(1+q).factorization 2
  have hCover : Z ⊆ K ∪ (M ∪ R) := by
    intro q hq
    obtain ⟨hqT, hNo⟩ := mem_filter.mp hq
    by_cases hKnown : q ∈ K
    · exact mem_union_left _ hKnown
    · apply mem_union_right
      by_cases hPower : 1+q=2^(1+q).factorization 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hqT, hKnown, hPower⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hqT, hNo, hPower⟩)
  have hMC : M.card ≤ A1 := hM
  have hRC : R.card ≤ A2 := hR
  change Z.card ≤ 3+A1+A2
  calc
    _ ≤ (K ∪ (M ∪ R)).card := card_le_card hCover
    _ ≤ K.card+(M ∪ R).card := card_union_le _ _
    _ ≤ K.card+(M.card+R.card) := Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ _ := by
      have hKC : K.card = 3 := by decide
      rw [hKC, Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.add_le_add hMC hRC) 3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1
