import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1

/-! Exponent of 18913 (in S): 2 mod 4 forces 5 and 797; 8 mod 16 forces 113; 32 mod 64 forces 9473 into S. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R1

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

/-- Exponent of 18913 is 2 mod 4: 5 and 797 divide 18913^2+1 and are forced into S. -/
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
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    18913 ∈ S →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 18913 % 4 = 2 → 5 ∈ S → 797 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 18913 is 8 mod 16: 113 divides 18913^8+1 and is forced into S. -/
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
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    18913 ∈ S →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 18913 % 16 = 8 → 113 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 18913 is 32 mod 64: 9473 divides 18913^32+1 and is forced into S. -/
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
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    18913 ∈ S →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 18913 % 64 = 32 → 9473 ∈ S →
    padicValNat 2 n ≤ A

/-- Exponent of 18913 lies in none of the residue classes above. -/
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
    n.factorization 17 % 16 = 8 → 18913 ∈ n.primeFactors → 184417 ∈ n.primeFactors →
    18913 ∈ S →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 18913 % 4 ≠ 2 → n.factorization 18913 % 16 ≠ 8 → n.factorization 18913 % 64 ≠ 32 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
  obtain ⟨pz, _, hsq⟩ := (hS 18913).mp x18
  have hf := Nat.mem_primeFactors.mpr
    ⟨pz, (dvd_pow_self 18913 (by decide : (2 : ℕ) ≠ 0)).trans hsq, hn.2.ne'⟩
  by_cases c1 : n.factorization 18913 % 4 = 2
  · have hs : 1 + (18913 : ℕ) ^ 2 ∣ 1 + 18913 ^ n.factorization 18913 :=
      one_add_pow_dvd_of_odd_mul c1
    have m1 : 5 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 5 ∣ 1 + (18913 : ℕ) ^ 2).trans hs)
    have m2 : 797 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 797 ∣ 1 + (18913 : ℕ) ^ 2).trans hs)
    have hb := h1 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 c1 m1 m2
    exact le_max_of_le_left hb
  by_cases c2 : n.factorization 18913 % 16 = 8
  · have hs : 1 + (18913 : ℕ) ^ 8 ∣ 1 + 18913 ^ n.factorization 18913 :=
      one_add_pow_dvd_of_odd_mul c2
    have m1 : 113 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 113 ∣ 1 + (18913 : ℕ) ^ 8).trans hs)
    have hb := h2 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 c2 m1
    exact le_max_of_le_right (le_max_of_le_left hb)
  by_cases c3 : n.factorization 18913 % 64 = 32
  · have hs : 1 + (18913 : ℕ) ^ 32 ∣ 1 + 18913 ^ n.factorization 18913 :=
      one_add_pow_dvd_of_odd_mul c3
    have m1 : 9473 ∈ S := forced_member hn hS x5 hf (by norm_num) (by decide) (by decide)
      (by decide) ((by decide : 9473 ∣ 1 + (18913 : ℕ) ^ 32).trans hs)
    have hb := h3 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 c3 m1
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left hb))
  have hb := h4 n hn S hS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 c1 c2 c3
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right hb))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H1_R1
