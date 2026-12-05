import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2.R2.H3
-- Credit: @muhuuh

/-!
Here `S = {7, 17, 184417, q}` with `q % 204 = 67`, every simple odd prime is `1 (mod 3)`, and every prime
`2 (mod 3)` dividing `n` has even exponent, hence lies in `S`. So `17` is the only prime `2 (mod 3)` dividing `n`.
If `e = n.factorization w` satisfies `e % (2 * d) = d`, then `w ^ d + 1` divides `w ^ e + 1`, which divides
`2 * n` (`H1`), so every odd prime factor of `w ^ d + 1` divides `n`. A prime factor `2 (mod 3)` other than
`17` excludes the class:
- `w = 184417`: d = 1, 2, 4, 8 by 41, 5, 449, 18353, so `16 ∣ e`;
- `w = 7`: d = 2, 8, 16 by 5, 169553, 353.
`H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H3_R1

open Finset
open scoped BigOperators Classical

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the excluded residue classes of the exponents of `184417` and `7`. -/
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
    n.factorization 18913 = 1 → 7 ∈ S → 193 ∈ n.primeFactors →
    (184417 ∈ S ∨ (n.factorization 184417 = 1 ∧ 41 ∈ S ∧ 173 ∈ S ∧ 13 ∈ n.primeFactors)) →
    n.factorization 184417 % 2 = 0 →
    (16 ∣ n.factorization 184417 ∧ n.factorization 7 % 4 ≠ 2 ∧ n.factorization 7 % 16 ≠ 8 ∧
      n.factorization 7 % 32 ≠ 16) →
    (∃ q ∈ S, S={7,17,184417,q} ∧ q%204=67 ∧ Odd (n.factorization q) ∧
      Odd ((1+q^n.factorization q).factorization 17) ∧ Even ((1+q^n.factorization q).factorization 2)) →
    padicValNat 2 n ≤ A

/-- A prime `2 (mod 3)` other than `17` dividing `w ^ d + 1` excludes `e % (2 * d) = d`. -/
theorem excl (L : H1) {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hSeq : S = {7, 17, 184417, q}) (hq : q % 204 = 67) {w d c : ℕ} (hwS : w ∈ S)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1) (hc3 : c % 3 = 2) (hc17 : c ≠ 17) :
    n.factorization w % (2 * d) ≠ d := by
  intro hl
  obtain ⟨hwp, -, hw2⟩ := (hS w).1 hwS
  have hwn : w ∣ n := (dvd_pow_self w two_ne_zero).trans hw2
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  have hcn : c ∣ n := hcop.dvd_of_dvd_mul_left h2n
  have hmem : c ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hc, hcn, hn0⟩
  have hev := hmod c hmem hc3
  have hpos := hc.factorization_pos_of_dvd hn0 hcn
  have hsq : c ^ 2 ∣ n := (hc.pow_dvd_iff_le_factorization hn0).2 (by omega)
  have hcS : c ∈ S := (hS c).2 ⟨hc, hc2, hsq⟩
  rw [hSeq] at hcS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcS
  rcases hcS with h | h | h | h <;> omega

theorem facts (L : H1) {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmod : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hSeq : S = {7, 17, 184417, q}) (hq : q % 204 = 67) :
    16 ∣ n.factorization 184417 ∧ n.factorization 7 % 4 ≠ 2 ∧ n.factorization 7 % 16 ≠ 8 ∧
      n.factorization 7 % 32 ≠ 16 := by
  have h7 : (7 : ℕ) ∈ S := by rw [hSeq]; simp
  have hb : (184417 : ℕ) ∈ S := by rw [hSeq]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a1 := excl L hn hS hmod hSeq hq hb (d := 1) (c := 41) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have a2 := excl L hn hS hmod hSeq hq hb (d := 2) (c := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have a4 := excl L hn hS hmod hSeq hq hb (d := 4) (c := 449) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have a8 := excl L hn hS hmod hSeq hq hb (d := 8) (c := 18353) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have b2 := excl L hn hS hmod hSeq hq h7 (d := 2) (c := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have b8 := excl L hn hS hmod hSeq hq h7 (d := 8) (c := 169553) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have b16 := excl L hn hS hmod hSeq hq h7 (d := 16) (c := 353) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2.H3 := by
  rintro L ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn S hS hcard2 hnl h3 ha2 ha125 hsimp hmod hz hpc hsup ha8 h17 h17a hno hex he17
    h18913 h184417 f18913 h7 h193 hor heven hw
  obtain ⟨q, hqS, hSeq, hq, hrest⟩ := hw
  exact hA n hn S hS hcard2 hnl h3 ha2 ha125 hsimp hmod hz hpc hsup ha8 h17 h17a hno hex he17
    h18913 h184417 f18913 h7 h193 hor heven (facts L hn hS hmod hSeq hq) ⟨q, hqS, hSeq, hq, hrest⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R2_H3_R1
