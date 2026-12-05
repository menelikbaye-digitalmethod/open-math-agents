import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2
import Mathlib.Data.Nat.ModEq

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R2.H1.R1
-- Credit: @aribradshaw
-- e_Q is 4 mod 8, hence 4 or 12 mod 16. The order of Q modulo 17 is 16,
-- so those classes send Q ^ e_Q to 13 and 4 respectively.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1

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
  223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  padicValNat 2 n % 1024 = 512 →
  2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
      1 + (padicValNat 2 n).factorization p = n.factorization p) →
  M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
  n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
  n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
  n.factorization Q % 8 = 4 → 6 ≤ S.card →
  (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
  (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
n.factorization Q % 16 = 4 → Q ^ n.factorization Q % 17 = 13 →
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
  223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
  5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
  2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
  padicValNat 2 n % 1024 = 512 →
  2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
  let M : ℕ := 7455602825647884208337395736200454918783366342657
  let Q : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  (∀ p∈({2424833,M,Q}:Finset ℕ), p∈S ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization p) +
      1 + (padicValNat 2 n).factorization p = n.factorization p) →
  M^64∣n → 64∣n.factorization M → Q^4∣n → 4∣n.factorization Q →
  n.factorization Q % 16 ≠ 8 → n.factorization Q % 64 ≠ 32 →
  n.factorization Q % 256 ≠ 128 → 4 ≤ S.card →
  n.factorization Q % 8 = 4 → 6 ≤ S.card →
  (1117553^4∣n ∧ 4∣n.factorization 1117553 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 1117553) = n.factorization 1117553) →
  (2091409^16∣n ∧ 16∣n.factorization 2091409 ∧
    (∑ u∈n.primeFactors.erase 2,(1+u^n.factorization u).factorization 2091409) = n.factorization 2091409) →
n.factorization Q % 16 = 12 → Q ^ n.factorization Q % 17 = 4 →
  padicValNat 2 n ≤ A

lemma pow_four (t : ℕ) :
    741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 4) % 17 = 13 := by
  have hQ : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ≡ 14 [MOD 17] := by decide
  have h16 : (14 : ℕ) ^ 16 ≡ 1 [MOD 17] := by decide
  have h4 : (14 : ℕ) ^ 4 ≡ 13 [MOD 17] := by decide
  have hpow : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 4) ≡ 14 ^ (16 * t + 4) [MOD 17] := hQ.pow _
  have hsplit : 14 ^ (16 * t + 4) ≡ (14 ^ 16) ^ t * 14 ^ 4 [MOD 17] := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hone : (14 ^ 16) ^ t ≡ 1 ^ t [MOD 17] := h16.pow t
  have hmul : (14 ^ 16) ^ t * 14 ^ 4 ≡ 1 ^ t * 14 ^ 4 [MOD 17] := hone.mul (Nat.ModEq.refl _)
  have hfin : 1 ^ t * 14 ^ 4 ≡ 14 ^ 4 [MOD 17] := by
    rw [one_pow, one_mul]
  have h : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 4) % 17 = 13 % 17 :=
    hpow.trans (hsplit.trans (hmul.trans (hfin.trans h4)))
  rwa [Nat.mod_eq_of_lt (by decide : (13 : ℕ) < 17)] at h

lemma pow_twelve (t : ℕ) :
    741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 12) % 17 = 4 := by
  have hQ : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ≡ 14 [MOD 17] := by decide
  have h16 : (14 : ℕ) ^ 16 ≡ 1 [MOD 17] := by decide
  have hr : (14 : ℕ) ^ 12 ≡ 4 [MOD 17] := by decide
  have hpow : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 12) ≡ 14 ^ (16 * t + 12) [MOD 17] := hQ.pow _
  have hsplit : 14 ^ (16 * t + 12) ≡ (14 ^ 16) ^ t * 14 ^ 12 [MOD 17] := by
    rw [Nat.pow_add, Nat.pow_mul]
  have hone : (14 ^ 16) ^ t ≡ 1 ^ t [MOD 17] := h16.pow t
  have hmul : (14 ^ 16) ^ t * 14 ^ 12 ≡ 1 ^ t * 14 ^ 12 [MOD 17] := hone.mul (Nat.ModEq.refl _)
  have hfin : 1 ^ t * 14 ^ 12 ≡ 14 ^ 12 [MOD 17] := by
    rw [one_pow, one_mul]
  have h : 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 ^ (16 * t + 12) % 17 = 4 % 17 :=
    hpow.trans (hsplit.trans (hmul.trans (hfin.trans hr)))
  rwa [Nat.mod_eq_of_lt (by decide : (4 : ℕ) < 17)] at h

lemma mod16_of_mod8 {e : ℕ} (h : e % 8 = 4) : e % 16 = 4 ∨ e % 16 = 12 := by omega


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2.H1 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max A1 A2, ?_⟩
  intro n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8
  intro M
  intro Q
  intro hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091
  have hQeq : Q = 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737 := rfl
  rcases mod16_of_mod8 he8 with hres | hres
  · have hpow : Q ^ n.factorization Q % 17 = 13 := by
      rw [hQeq]
      have he : n.factorization Q = 16 * (n.factorization Q / 16) + 4 := by
        have hd := (Nat.div_add_mod (n.factorization Q) 16).symm
        rwa [hres] at hd
      rw [he]
      exact pow_four (n.factorization Q / 16)
    have hle := hA1 n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow
    exact hle.trans (Nat.le_max_left _ _)
  · have hpow : Q ^ n.factorization Q % 17 = 4 := by
      rw [hQeq]
      have he : n.factorization Q = 16 * (n.factorization Q / 16) + 12 := by
        have hd := (Nat.div_add_mod (n.factorization Q) 16).symm
        rwa [hres] at hd
      rw [he]
      exact pow_twelve (n.factorization Q / 16)
    have hle := hA2 n hn hsq S hS hlarge hprod hd4 h3 h5 h7 h19 hN hd16 hne64 h31 hsmall h223 h607 h48 hgain hlo hhi h2626 hex h1024 h2424 hne8 hledger hM64 hvM hQ4 hvQ hne16 hne64q hne256 hsc4 he8 hsc6 h1117 h2091 hres hpow
    exact hle.trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H1_R1
