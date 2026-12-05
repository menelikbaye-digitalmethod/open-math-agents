import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R2 (bound the number of odd
multiplicity-one primes p of n whose unitary factor p + 1 has an odd prime divisor).

Let T be that set of primes.  Each p in T has exponent 1, so 1 + p is a factor of the balance
product, which equals 2 * n.  The odd part of 1 + p is odd and different from 1, hence at least
3.  The product of these odd parts divides 2 * n and is odd, so it divides the odd part
n / 2^a of n.  Hence 3^|T| <= n / 2^a, and bounding the odd part bounds |T|.

H1 (a lemma, proved in a companion pull request): for every unitary perfect n and the set S of
   odd primes whose square divides n, 3 ^ |T| <= n / 2^(padicValNat 2 n).
H2 (the core, reshaped): the odd part n / 2^a is bounded over the same unitary perfect numbers
   (same premises as the step).
main: |T| < 3^|T| <= n / 2^a <= M. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4

-- Three to the number of odd simple primes p with p + 1 not a power of two is at most the odd
-- part of a unitary perfect number.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ^ (((n.primeFactors.erase 2) \ S).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card ≤ n / 2 ^ padicValNat 2 n

-- The odd part n / 2^a is bounded over the unitary perfect numbers satisfying the premises of
-- the step.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hsq S hS h3 h4 h5 h6 h7
  have hm := hM n hn hsq S hS h3 h4 h5 h6 h7
  have ht := h1 n hn S hS
  have hlt := Nat.lt_pow_self (n := (((n.primeFactors.erase 2) \ S).filter
      (fun p => p + 1 ≠ 2 ^ (p + 1).factorization 2)).card) (by norm_num : 1 < 3)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4
