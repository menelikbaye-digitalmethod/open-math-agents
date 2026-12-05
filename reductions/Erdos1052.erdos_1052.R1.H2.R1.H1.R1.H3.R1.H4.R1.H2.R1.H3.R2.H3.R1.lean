import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2

/-!
The exponent a is 68u. Remove the power of 2, its unitary component,
and the full squares of the two distinct donor primes forced by #50855.
Writing b for the remaining odd cofactor gives an odd-part balance and
a valuation sum congruent to seven modulo sixteen. The two open branches
ask for a uniform bound on u when four copies of 354689 go into u, or
when the missing copies must go into b. The large-exponent obstruction
uses the primitive-prime lemma from CataP97's merged #40529.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H3_R1

open Finset

/-- Normal form, exact valuation, odd balance, and a forced prime in the large-exponent case. -/
def H1 : Prop :=
  ∀ n a : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    a % 8 = 4 → 17 ∣ a → n.factorization 354689 % 16 = 8 →
    1553 ^ 2 ∣ n → 7793 ^ 2 ∣ n →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    ∃ u b : ℕ, let m := (2 ^ a + 1) * (1553 * 7793) ^ 2 * b
      Odd u ∧ Odd b ∧ a = 68*u ∧ n = 2 ^ a * m ∧
      (padicValNat 354689 u + padicValNat 354689 b) % 16 = 7 ∧
      (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 ^ (a+1) * (1553*7793)^2 * b ∧
      (354689 ^ 4 ∣ u → ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ 8 * 354689 ^ 4 ∣ q-1 ∧ q^2 ∣ m)

/-- Bound the reduced exponent when it forces a repeated prime in the indicated progression. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ u b : ℕ,
    let a := 68*u
    let m := (2 ^ a + 1) * (1553 * 7793) ^ 2 * b
    Odd u → Odd b → 2 ≤ u → ¬ 3 ∣ m →
    (padicValNat 354689 u + padicValNat 354689 b) % 16 = 7 →
    354689 ^ 4 ∣ u →
    (∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ 8 * 354689 ^ 4 ∣ q-1 ∧ q^2 ∣ m) →
    (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 ^ (a+1) * (1553*7793)^2 * b →
    u ≤ A

/-- Bound the reduced exponent when its missing 354689-adic factors occur in the odd cofactor. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ u b : ℕ,
    let a := 68*u
    let m := (2 ^ a + 1) * (1553 * 7793) ^ 2 * b
    Odd u → Odd b → 2 ≤ u → ¬ 3 ∣ m →
    (padicValNat 354689 u + padicValNat 354689 b) % 16 = 7 →
    ¬ 354689 ^ 4 ∣ u → 354689 ^ (7 - padicValNat 354689 u) ∣ b →
    (∏ q ∈ m.primeFactors, (1 + q ^ m.factorization q)) = 2 ^ (a+1) * (1553*7793)^2 * b →
    u ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2.H3 := by
  rintro hform ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨68 * max A B, ?_⟩
  intro n hn S hS _ _ h3n _ h125 _ hpar _ _ _ h8 _ h17 _ _ _ he h1553 h7793
  obtain ⟨u, b, hu, hb, ha, hN, hv, hbal, hprime⟩ :=
    hform n (padicValNat 2 n) hn rfl h8 h17 he ((hS _).mp h1553).2.2
      ((hS _).mp h7793).2.2 hpar
  rw [ha] at hN hbal hprime h125 ⊢
  have hfree : ¬ 3 ∣ (2 ^ (68*u) + 1) * (1553 * 7793)^2 * b :=
    fun hd => h3n (hN ▸ dvd_mul_of_dvd_right hd _)
  have hu2 : 2 ≤ u := by omega
  apply Nat.mul_le_mul_left
  by_cases high : 354689 ^ 4 ∣ u
  · exact (hA u b hu hb hu2 hfree hv high (hprime high) hbal).trans (le_max_left A B)
  · let : Fact (Nat.Prime 354689) := ⟨by norm_num⟩
    have hlo : ¬ 4 ≤ padicValNat 354689 u :=
      fun h => high ((padicValNat_dvd_iff_le hu.pos.ne').mpr h)
    have hsum := Nat.mod_le (padicValNat 354689 u + padicValNat 354689 b) 16
    have hd : 354689 ^ (7 - padicValNat 354689 u) ∣ b :=
      (padicValNat_dvd_iff_le hb.pos.ne').mpr (by omega)
    exact (hB u b hu hb hu2 hfree hv high hd hbal).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R2_H3_R1
