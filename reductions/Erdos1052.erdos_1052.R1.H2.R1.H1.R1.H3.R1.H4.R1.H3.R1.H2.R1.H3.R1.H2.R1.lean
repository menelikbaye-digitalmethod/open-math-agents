import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-! Exponent of 65537 (in S): 2 mod 4 forces 5 and 8681; 4 mod 8 forces 17; 8 mod 16 forces 257 and 311537 into S. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1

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

/-- Exponent of 65537 is 2 mod 4: 5 and 8681 divide 65537^2+1 and are forced into S. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    n.factorization 65537 % 4 = 2 → 5 ∈ S → 8681 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 65537 is 4 mod 8: 17 divides 65537^4+1 and is forced into S. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    n.factorization 65537 % 8 = 4 → 17 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 65537 is 8 mod 16: 257 and 311537 divide 65537^8+1 and are forced into S. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    n.factorization 65537 % 16 = 8 → 257 ∈ S → 311537 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 65537 lies in none of the residue classes above. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ S, q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q ∧
      (∃ t < 16, ∃ k, Odd k ∧ n.factorization q = 2 ^ t * k ∧ 65537 ∣ q ^ (2 ^ t) + 1) ∧
      ∀ j, 65537 ^ j ∣ n.factorization q → j + 2 ≤ S.card) →
    n.factorization 65537 % 4 ≠ 2 → n.factorization 65537 % 8 ≠ 4 → n.factorization 65537 % 16 ≠ 8 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  obtain ⟨pz, _, hsq⟩ := (hS 65537).mp x11
  have hf := Nat.mem_primeFactors.mpr
    ⟨pz, (dvd_pow_self 65537 (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn.2.ne'⟩
  by_cases c1 : n.factorization 65537 % 4 = 2
  · have hs : 1 + (65537 : ℕ) ^ 2 ∣ 1 + 65537 ^ n.factorization 65537 :=
      one_add_pow_dvd_of_odd_mul c1
    have m1 : 5 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 5 ∣ 1 + (65537 : ℕ) ^ 2).trans hs)
    have m2 : 8681 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 8681 ∣ 1 + (65537 : ℕ) ^ 2).trans hs)
    have hb := h1 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 c1 m1 m2
    exact le_max_of_le_left hb
  by_cases c2 : n.factorization 65537 % 8 = 4
  · have hs : 1 + (65537 : ℕ) ^ 4 ∣ 1 + 65537 ^ n.factorization 65537 :=
      one_add_pow_dvd_of_odd_mul c2
    have m1 : 17 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 17 ∣ 1 + (65537 : ℕ) ^ 4).trans hs)
    have hb := h2 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 c2 m1
    exact le_max_of_le_right (le_max_of_le_left hb)
  by_cases c3 : n.factorization 65537 % 16 = 8
  · have hs : 1 + (65537 : ℕ) ^ 8 ∣ 1 + 65537 ^ n.factorization 65537 :=
      one_add_pow_dvd_of_odd_mul c3
    have m1 : 257 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 257 ∣ 1 + (65537 : ℕ) ^ 8).trans hs)
    have m2 : 311537 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 311537 ∣ 1 + (65537 : ℕ) ^ 8).trans hs)
    have hb := h3 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 c3 m1 m2
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hb))
  have hb := h4 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 c1 c2 c3
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hb))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
