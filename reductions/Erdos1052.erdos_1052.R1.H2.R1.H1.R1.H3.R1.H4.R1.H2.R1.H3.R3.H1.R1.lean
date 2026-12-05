import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3
import Mathlib

/-!
The 2-valuation is 4 mod 8, so it is 4 or 12 mod 16.
Each residue gets its own bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H1_R1

private theorem mod16_of_mod8 {a : ℕ} (h : a % 8 = 4) : a % 16 = 4 ∨ a % 16 = 12 := by
  have hlt : a % 16 < 16 := Nat.mod_lt a (by decide)
  have hd : 8 ∣ 16 := by decide
  have hmod : (a % 16) % 8 = 4 := by
    rw [Nat.mod_mod_of_dvd a hd, h]
  omega

private theorem le_sum (a b : ℕ) : a ≤ a + b ∧ b ≤ a + b := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    padicValNat 17 (padicValNat 2 n)+1 ≤ (S.filter fun q => q%3=2 ∧ q%8=1).card →
    n.factorization 2879347902817 % 2 = 0 → 2879347902817 ∈ S →
    (S.filter fun q => q%3=2 ∧ q%8=1).card + 1 ≤ S.card →
    (padicValNat 2879347902817 (padicValNat 2 n) % 2 = 1 ∨
      (n.factorization 17 % 51416926836 = 25708463418 ∧ 5 ∈ S ∧ 29 ∈ S) ∨
      (n.factorization 354689 % 479891317136 = 239945658568 ∧ 1553 ∈ S ∧ 7793 ∈ S) ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 354689 ∧ q ≠ 2879347902817 ∧
        Odd ((1+q^n.factorization q).factorization 2879347902817)) →
    padicValNat 2 n % 16 = 4 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    padicValNat 17 (padicValNat 2 n)+1 ≤ (S.filter fun q => q%3=2 ∧ q%8=1).card →
    n.factorization 2879347902817 % 2 = 0 → 2879347902817 ∈ S →
    (S.filter fun q => q%3=2 ∧ q%8=1).card + 1 ≤ S.card →
    (padicValNat 2879347902817 (padicValNat 2 n) % 2 = 1 ∨
      (n.factorization 17 % 51416926836 = 25708463418 ∧ 5 ∈ S ∧ 29 ∈ S) ∨
      (n.factorization 354689 % 479891317136 = 239945658568 ∧ 1553 ∈ S ∧ 7793 ∈ S) ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ q ≠ 354689 ∧ q ≠ 2879347902817 ∧
        Odd ((1+q^n.factorization q).factorization 2879347902817)) →
    padicValNat 2 n % 16 = 12 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3.H1 := by
  intro h4 h12
  obtain ⟨A4, k4⟩ := h4
  obtain ⟨A12, k12⟩ := h12
  refine ⟨A4 + A12, ?_⟩
  intro n hn S hS h3 h2 h125 hp hq hz hcard hforall h8 h17 h17d hsq hj hv17 heven hQin hfilter
    hdisj
  have hs := le_sum A4 A12
  rcases mod16_of_mod8 h8 with h16 | h16
  · exact (k4 n hn S hS h3 h2 h125 hp hq hz hcard hforall h8 h17 h17d hsq hj hv17 heven hQin
      hfilter hdisj h16).trans hs.1
  · exact (k12 n hn S hS h3 h2 h125 hp hq hz hcard hforall h8 h17 h17d hsq hj hv17 heven hQin
      hfilter hdisj h16).trans hs.2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R3_H1_R1
