import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R2.H1.R1.H2.R3 (for a fixed prime q of the
repeated odd core c, the number of simple odd primes p with q | p + 1 is bounded).

Every simple odd prime p of n contributes the factor 1 + p to the balance product, which equals
2 * n.  So if k simple primes p have q | p + 1, then q^k divides 2 * n, and since q is odd it
divides n: k is at most the exponent of q in n.  Counting donors is therefore controlled by the
exponent of the recipient prime.

H1 (a lemma, proved in a companion pull request): for a unitary perfect n and a prime q dividing
   the repeated odd core c, the number of simple odd primes p with q | p + 1 is at most
   n.factorization q.
H2 (the core, reshaped): for each fixed prime q, the exponent n.factorization q is bounded over
   the unitary perfect n with at least four simple odd primes and q | c.
main: count <= n.factorization q <= K q. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4

-- Donors to a prime q of the repeated odd core are at most the exponent of q in n.
def H1 : Prop :=
  ∀ q n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    q.Prime → q ∣ c → (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q

-- For a fixed prime q, the exponent of q is bounded over the unitary perfect numbers with at
-- least four simple odd primes in which q divides the repeated odd core.
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c → n.factorization q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3.H2 := by
  intro h1 h2 q
  obtain ⟨K, hK⟩ := h2 q
  refine ⟨K, ?_⟩
  intro n hn S R c hS hq hqc
  exact le_trans (h1 q n hn hq hqc) (hK n hn hS hq hqc)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4
