import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4 (for each prime q, the
exponent of q in n is bounded over the unitary perfect numbers n with at least 4 simple odd primes
for which q divides the repeated odd core c = prod over R of p^(e_p)).

A prime q dividing c divides one of the prime powers p^(e_p) with p in R, so q = p.  Hence q is an
odd prime factor of n whose exponent is not 1, i.e. at least 2.

H1 (a lemma, proved in a companion pull request): if a prime q divides the repeated odd core c of n,
   then q is odd, q divides n and the exponent of q in n is at least 2.
H2 (the core, restated without c): for each prime q, the exponent of q in n is bounded over the
   unitary perfect numbers n with at least 4 simple odd primes such that q is an odd prime factor
   of n with exponent at least 2.
main: H1 turns the hypothesis q | c into the premises of H2. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1

-- A prime dividing the repeated odd core of n is an odd prime factor of n of exponent at least 2.
def H1 : Prop :=
  ∀ n q : ℕ, q.Prime →
    q ∣ ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p →
    q ≠ 2 ∧ q ∣ n ∧ 2 ≤ n.factorization q

-- For each prime q, the exponent of q is bounded over the unitary perfect numbers with at least
-- 4 simple odd primes in which q is an odd prime factor of exponent at least 2.
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q → n.factorization q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4.H2 := by
  intro h1 h2 q
  obtain ⟨K, hK⟩ := h2 q
  refine ⟨K, ?_⟩
  intro n hn
  intro S R c hS hq hqc
  obtain ⟨hq2, hqn, he⟩ := h1 n q hq hqc
  exact hK n hn hS hq hq2 hqn he

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1
