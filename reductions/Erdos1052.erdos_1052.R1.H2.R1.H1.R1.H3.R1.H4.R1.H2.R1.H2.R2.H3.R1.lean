import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2

/-! Split the remaining exponents of 17 (2 mod 4, or 0 mod 16): low branches force new repeated primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (dvd_two_mul_of_src)

/-- An odd prime that is 2 mod 3 and divides a component 1 + p^e is a repeated prime of n. -/
private theorem forced_member {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 → r % 3 = 1)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : q ≠ 2) (h3 : q % 3 = 2) (hc : q.Coprime 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ S := by
  have hqn : q ∣ n := hc.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hp hd)
  have hqf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hne : n.factorization q ≠ 1 := fun h1 => by
    have := hsimple q hqf h2 h1
    omega
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  exact (hS q).2 ⟨hq, h2, (hq.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩

/-- Exponent of 17 is 2 mod 4: 17^2+1 = 2*5*29 forces 5 and 29 into S. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 4 = 2 → 5 ∈ S → 29 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 is 16 mod 32: the factors 257 and 1801601 of 17^16+1 are forced into S. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 32 = 16 → 257 ∈ S → 1801601 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 is 32 mod 64: the factors 1409 and 165569 of 17^32+1 are forced into S. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 32 → 1409 ∈ S → 165569 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 17 is divisible by 64. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 ≠ 4 → n.factorization 17 % 16 ≠ 8 →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
    hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816
  obtain ⟨p17, _, hsquare⟩ := (hS 17).mp h17
  have hf := Nat.mem_primeFactors.mpr
    ⟨p17, (dvd_pow_self 17 (by decide : (2 : ℕ) ≠ 0)).trans hsquare, hn.2.ne'⟩
  have hev : n.factorization 17 % 2 = 0 := hpar 17 hf (by decide)
  by_cases hc1 : n.factorization 17 % 4 = 2
  · have hs : 1 + (17 : ℕ) ^ 2 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul hc1
    have m1 : 5 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 5 ∣ 1 + (17 : ℕ) ^ 2).trans hs)
    have m2 : 29 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 29 ∣ 1 + (17 : ℕ) ^ 2).trans hs)
    have hb := hA n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 hc1 m1 m2
    omega
  by_cases hc2 : n.factorization 17 % 32 = 16
  · have hs : 1 + (17 : ℕ) ^ 16 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul hc2
    have m1 : 257 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 257 ∣ 1 + (17 : ℕ) ^ 16).trans hs)
    have m2 : 1801601 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 1801601 ∣ 1 + (17 : ℕ) ^ 16).trans hs)
    have hb := hB n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 hc2 m1 m2
    omega
  by_cases hc3 : n.factorization 17 % 64 = 32
  · have hs : 1 + (17 : ℕ) ^ 32 ∣ 1 + 17 ^ n.factorization 17 :=
      one_add_pow_dvd_of_odd_mul hc3
    have m1 : 1409 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 1409 ∣ 1 + (17 : ℕ) ^ 32).trans hs)
    have m2 : 165569 ∈ S := forced_member hn hS hsimple hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 165569 ∣ 1 + (17 : ℕ) ^ 32).trans hs)
    have hb := hC n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 hc3 m1 m2
    omega
  have hc4 : n.factorization 17 % 64 = 0 := by omega
  have hb := hD n hn S hS hsize hkernel h3free heven hlarge hsimple hpar hseed
      hcount hbalance hmod h17 hnot17 hnosimple hsupplier h48 h816 hc4
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H3_R1
