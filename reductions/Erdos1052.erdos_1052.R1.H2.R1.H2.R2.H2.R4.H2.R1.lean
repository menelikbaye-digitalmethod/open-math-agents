import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4
import Mathlib

/-! Reduction of step H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R4 (the odd part m = n / 2^a,
with a = padicValNat 2 n, is bounded over the unitary perfect numbers satisfying the premises of
the step).

By the balance equation, the product of (1 + p^e) over the prime powers p^e exactly dividing n
equals 2 * n.  If n were odd, every factor would be even, so 2^k divides 2 * n for k the number of
prime factors of n; hence k is at most 1, and k = 0 or k = 1 both contradict the equation.  So a > 0,
and then the odd factor 1 + 2^a divides 2^(a+1) * m, hence divides m.

H1 (a lemma, proved in a companion pull request): every unitary perfect n has
   0 < a and 2^a + 1 divides n / 2^a.
H2 (the core, with these two facts available as extra hypotheses): the odd part n / 2^a is
   bounded over the unitary perfect numbers satisfying the premises of the step.
main: feed H1 into H2. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R1

-- Every unitary perfect number is even, and 2^a + 1 divides its odd part.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

-- The odd part is bounded over the unitary perfect numbers satisfying the premises of the step,
-- given a > 0 and 2^a + 1 dividing the odd part.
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
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hsq S hS h3 h4 h5 h6 h7
  exact hM n hn hsq S hS h3 h4 h5 h6 h7 (h1 n hn).1 (h1 n hn).2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R4_H2_R1
