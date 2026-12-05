import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1
import Mathlib

/-!
The 2-valuation is 0, 1, or 2 mod 3.
Each residue gets its own bound on the number of repeated odd primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R4

private theorem mod3_cover (a : ℕ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  omega

private theorem le_sum3 (a b c : ℕ) :
    a ≤ a + b + c ∧ b ≤ a + b + c ∧ c ≤ a + b + c := by
  omega

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    n.factorization 2 % 3 = 0 →
    R.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    n.factorization 2 % 3 = 1 →
    R.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    n.factorization 2 % 3 = 2 →
    R.card ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1.H3 := by
  intro h0 h1 h2
  obtain ⟨K0, k0⟩ := h0
  obtain ⟨K1, k1⟩ := h1
  obtain ⟨K2, k2⟩ := h2
  refine ⟨K0 + K1 + K2, ?_⟩
  intro n hn S R hcard ha hcap heq hdiv
  have hs := le_sum3 K0 K1 K2
  rcases mod3_cover (n.factorization 2) with h | h | h
  · exact (k0 n hn hcard ha hcap heq hdiv h).trans hs.1
  · exact (k1 n hn hcard ha hcap heq hdiv h).trans hs.2.1
  · exact (k2 n hn hcard ha hcap heq hdiv h).trans hs.2.2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R4
