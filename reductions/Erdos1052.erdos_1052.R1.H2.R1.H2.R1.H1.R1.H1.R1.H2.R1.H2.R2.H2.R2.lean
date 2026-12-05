import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H2
-- Credit: @thematthewdunlop-cpu

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

open Finset

-- Once the finite arithmetic certificates are supplied, the two factor-59
-- branches admit one common bound.  Keeping their shared context here avoids
-- elaborating it twice.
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 128 = 64 → (∀ d ∈ ({3, 13} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → 2 ≤ S.card →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ d ∈ ({23, 31, 55} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    ((59 ∣ padicValNat 2 n → 75521 ∈ S → 438017 ∈ S → S.card ≤ 96 →
        32 ∣ n.factorization 75521 → 16 ∣ n.factorization 438017 →
        padicValNat 2 n ≤ A) ∧
      (¬ 59 ∣ padicValNat 2 n → padicValNat 2 n ≤ A))

-- The three small odd divisors of the binary exponent are excluded uniformly.
def H2 : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 25000 ≤ z) → 2 ∣ n → 5 ∣ n →
    padicValNat 2 n % 128 = 64 →
    ∀ d ∈ ({23, 31, 55} : Finset ℕ), ¬ d ∣ padicValNat 2 n

-- The factor-59 branch supplies two repeated primes, their exponent divisibilities,
-- and enough product mass to cap the repeated-prime set.
def H3 : Prop :=
  ∀ n : ℕ, ∀ S : Finset ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    2 ∣ n → 5 ∣ n → (∀ z ∈ S, 25000 ≤ z) →
    padicValNat 2 n % 128 = 64 → (274177 ∈ S ∨ 137089 ∈ S) →
    59 ∣ padicValNat 2 n →
    75521 ∈ S ∧ 438017 ∈ S ∧ S.card ≤ 96 ∧
      32 ∣ n.factorization 75521 ∧ 16 ∣ n.factorization 438017

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  rintro ⟨A, hBound⟩ hSmallDivisors hFactor59
  refine ⟨A, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191 h7933 hN7933sq ha hD hMb hOr hCard h8e hE32 hE128
  -- Avoid asking `omega` to preprocess the entire large reduction context.
  -- The existing exponent lower bound is already enough.
  have h2n : 2 ∣ n :=
    dvd_of_one_le_padicValNat (le_trans (by decide : 1 ≤ 64) h64le)
  have small := hSmallDivisors n S hn hS h25000 h2n h5 ha
  obtain ⟨hYes59, hNo59⟩ :=
    hBound n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen
      hSixtyFour h31 hSmall h223 h607 h3967 h64le hMassHi h25000 hN8191
      h7933 hN7933sq ha hD hMb hOr hCard h8e hE32 hE128 small
  by_cases h59 : 59 ∣ padicValNat 2 n
  · obtain ⟨mem75521, mem438017, hcap, val75521, val438017⟩ :=
      hFactor59 n S hn hS hFloor hProd hEnlarge hSmall h2n h5 h25000 ha hOr h59
    exact hYes59 h59 mem75521 mem438017 hcap val75521 val438017
  · exact hNo59 h59

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2
