import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
The 2-valuation is 16 mod 32, so it is 16, 48, 80, or 112 mod 128.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R2

private theorem mod128_of_mod32 {v : ℕ} (h : v % 32 = 16) :
    v % 128 = 16 ∨ v % 128 = 48 ∨ v % 128 = 80 ∨ v % 128 = 112 := by
  have hlt : v % 128 < 128 := Nat.mod_lt v (by decide)
  have hd : 32 ∣ 128 := by decide
  have hmod : (v % 128) % 32 = 16 := by
    rw [Nat.mod_mod_of_dvd v hd, h]
  omega

private theorem le_sum4 (a b c d : ℕ) :
    a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d := by
  omega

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
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → 256 ∣ n.factorization 414721 →
    padicValNat 2 n % 128 = 16 →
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → 256 ∣ n.factorization 414721 →
    padicValNat 2 n % 128 = 48 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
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
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → 256 ∣ n.factorization 414721 →
    padicValNat 2 n % 128 = 80 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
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
    5 ∣ padicValNat 2 n → 414721 ∈ S → 4 ∣ n.factorization 414721 →
    n.factorization 414721 % 16 ≠ 8 → n.factorization 414721 % 32 ≠ 16 →
    n.factorization 414721 % 64 ≠ 32 → n.factorization 414721 % 128 ≠ 64 →
    44479210368001 ∈ S → Even (n.factorization 44479210368001) →
    n.factorization 44479210368001 % 16 ≠ 8 → n.factorization 44479210368001 % 32 ≠ 16 →
    3 ≤ S.card →
        n.factorization 44479210368001 % 256 ≠ 128 → 256 ∣ n.factorization 414721 →
    padicValNat 2 n % 128 = 112 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro h16 h48 h80 h112
  obtain ⟨A16, k16⟩ := h16
  obtain ⟨A48, k48⟩ := h48
  obtain ⟨A80, k80⟩ := h80
  obtain ⟨A112, k112⟩ := h112
  refine ⟨A16 + A48 + A80 + A112, ?_⟩
  intro n hn hsq S hS hbig hprod h4 h3 h5 h7 h19 hN h16v hne64 h31 hq h223 h607 h3967 h80v
    hprod2 h25000 h8191 h8191sq hmod32 hd h65537 h16e hne64e hne128e h5v h414 h4e hne16a hne32a
    hne64a hne128a h444 heven hne16b hne32b hcard hne256 h256
  have hs := le_sum4 A16 A48 A80 A112
  rcases mod128_of_mod32 hmod32 with h | h | h | h
  · exact (k16 n hn hsq S hS hbig hprod h4 h3 h5 h7 h19 hN h16v hne64 h31 hq h223 h607 h3967 h80v
      hprod2 h25000 h8191 h8191sq hmod32 hd h65537 h16e hne64e hne128e h5v h414 h4e hne16a hne32a
      hne64a hne128a h444 heven hne16b hne32b hcard hne256 h256 h).trans hs.1
  · exact (k48 n hn hsq S hS hbig hprod h4 h3 h5 h7 h19 hN h16v hne64 h31 hq h223 h607 h3967 h80v
      hprod2 h25000 h8191 h8191sq hmod32 hd h65537 h16e hne64e hne128e h5v h414 h4e hne16a hne32a
      hne64a hne128a h444 heven hne16b hne32b hcard hne256 h256 h).trans hs.2.1
  · exact (k80 n hn hsq S hS hbig hprod h4 h3 h5 h7 h19 hN h16v hne64 h31 hq h223 h607 h3967 h80v
      hprod2 h25000 h8191 h8191sq hmod32 hd h65537 h16e hne64e hne128e h5v h414 h4e hne16a hne32a
      hne64a hne128a h444 heven hne16b hne32b hcard hne256 h256 h).trans hs.2.2.1
  · exact (k112 n hn hsq S hS hbig hprod h4 h3 h5 h7 h19 hN h16v hne64 h31 hq h223 h607 h3967 h80v
      hprod2 h25000 h8191 h8191sq hmod32 hd h65537 h16e hne64e hne128e h5v h414 h4e hne16a hne32a
      hne64a hne128a h444 heven hne16b hne32b hcard hne256 h256 h).trans hs.2.2.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H2_R2
