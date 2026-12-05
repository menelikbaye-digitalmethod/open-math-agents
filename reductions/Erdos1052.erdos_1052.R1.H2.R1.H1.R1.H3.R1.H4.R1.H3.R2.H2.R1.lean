import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2

-- Reduction of the uniform bound by the residue of the 2-adic valuation modulo 24.
-- Every multiple of 8 is 0, 8 or 16 mod 24, and those three classes make
-- 2 ^ a + 1 congruent to 2, 10 or 4 mod 13. Mod 3 and mod 5 are already in the notes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1

/- Multiples of 8 that are 0 mod 24: the core `2 ^ a + 1` is 2 mod 13. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → padicValNat 2 n % 8 = 0 → 608 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      n.factorization 257 % 4 = 0 ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      n.factorization 65537 % 4 = 0 ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    padicValNat 2 n % 24 = 0 →
    padicValNat 2 n ≤ A

/- Multiples of 8 that are 8 mod 24: the core `2 ^ a + 1` is 10 mod 13. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → padicValNat 2 n % 8 = 0 → 608 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      n.factorization 257 % 4 = 0 ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      n.factorization 65537 % 4 = 0 ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    padicValNat 2 n % 24 = 8 →
    padicValNat 2 n ≤ A

/- Multiples of 8 that are 16 mod 24: the core `2 ^ a + 1` is 4 mod 13. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → ¬ 5 ∣ n → padicValNat 2 n % 8 = 0 → 608 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1 ∧ p % 5 ≠ 4) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∀ q ∈ S, q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) → n.factorization q % 4 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ padicValNat 2 n → ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      2 ^ (t + 2) ∣ q - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ padicValNat 2 n + 1).factorization z) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd ((1 + q ^ n.factorization q).factorization z)) →
    (padicValNat 2 n % 16 = 8 → 257 ∈ S) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S) →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      n.factorization 257 % 4 = 0 ∧
      (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (n.factorization 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      n.factorization 65537 % 4 = 0 ∧
      (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
      (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (n.factorization 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (n.factorization 641 % 16 = 8 → 17 ∈ S)) →
    padicValNat 2 n % 24 = 16 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2.H2 := by

  intro h0 h8 h16
  obtain ⟨A0, hA0⟩ := h0
  obtain ⟨A8, hA8⟩ := h8
  obtain ⟨A16, hA16⟩ := h16
  refine ⟨max A0 (max A8 A16), ?_⟩
  intro n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e hodd hsup hfer hsp
    hmod16 hmod32 hmod64 hmod128 h257 h65537 h641
  have hcover :
      padicValNat 2 n % 24 = 0 ∨ padicValNat 2 n % 24 = 8 ∨ padicValNat 2 n % 24 = 16 := by
    obtain ⟨k, hk⟩ := (Nat.dvd_iff_mod_eq_zero (m := 8) (n := padicValNat 2 n)).mpr hmod8
    rw [hk]
    have hmul : (8 * k) % (8 * 3) = 8 * (k % 3) := Nat.mul_mod_mul_left 8 k 3
    have hk3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
      omega
    rcases hk3 with hk3 | hk3 | hk3
    · left
      rw [hmul, hk3]
    · right
      left
      rw [hmul, hk3]
    · right
      right
      rw [hmul, hk3]
  rcases hcover with hres | hres | hres
  · have hle := hA0 n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e hodd hsup hfer hsp
      hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres
    exact le_trans hle (Nat.le_max_left _ _)
  · have hle := hA8 n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e hodd hsup hfer hsp
      hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres
    exact le_trans hle (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  · have hle := hA16 n hUP S hmem hcard hcut hn3 hn5 hmod8 hlo hsim h3e h5e hodd hsup hfer hsp
      hmod16 hmod32 hmod64 hmod128 h257 h65537 h641 hres
    exact le_trans hle (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H2_R1
