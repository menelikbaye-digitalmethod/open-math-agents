import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R4 (the odd part m = n / 2^a, with
a = padicValNat 2 n, is bounded over the unitary perfect numbers n with non-squarefree odd part
whose set S of non-simple odd primes is not admissible).

By the balance equation, the product of (1 + p^e) over the prime powers p^e exactly dividing n
equals 2 * n.  If n were odd, every factor would be even, so 2^k divides 2 * n for k the number of
prime factors of n; hence k is at most 1, and k = 0 or k = 1 both contradict the equation.  So a > 0,
and then the odd factor 1 + 2^a divides 2^(a+1) * m, hence divides m.

H1 (a lemma, proved in a companion pull request): every unitary perfect n has
   0 < a and 2^a + 1 divides n / 2^a.
H2 (the core, with these two facts available as hypotheses): the odd part n / 2^a is bounded over
   the same unitary perfect numbers (non-squarefree odd part, S not admissible) for which a > 0
   and 2^a + 1 divides n / 2^a.
main: feed H1 into H2. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3

-- Every unitary perfect number is even, and 2^a + 1 divides its odd part.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

-- The odd part is bounded over the unitary perfect numbers with non-squarefree odd part whose
-- set S of non-simple odd primes is not admissible, given a > 0 and 2^a + 1 dividing the odd part.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hsq S hS hadm
  exact hM n hn hsq S hS hadm (h1 n hn).1 (h1 n hn).2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R3
