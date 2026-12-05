import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import Mathlib

/-! Reduction of step H1 of Erdos1052.erdos_1052.R1.H2.R1 (the 2-adic valuation a of n is bounded
over the unitary perfect numbers n with non-squarefree odd part whose set S of non-simple odd
primes is not admissible).

Write n = 2^a * m with m = n / 2^a.  By the balance equation, the product of (1 + p^e) over the
prime powers p^e exactly dividing n equals 2 * n = 2^(a+1) * m; for a > 0 the factor 1 + 2^a of
the prime 2 is odd, so it divides m, hence a < 2^a < m.  For a = 0 simply 0 < n = m.  So the
2-adic valuation is always smaller than the odd part, and bounding the odd part bounds a.

H1 (a lemma, proved in a companion pull request): every unitary perfect n satisfies
   padicValNat 2 n < n / 2^(padicValNat 2 n).
H2 (the core, reshaped): the odd part n / 2^a is bounded over the same unitary perfect numbers
   (non-squarefree odd part, S not admissible).
main: a < n / 2^a <= M. -/

-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4

-- The 2-adic valuation of a unitary perfect number is smaller than its odd part.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n < n / 2 ^ padicValNat 2 n

-- The odd part n / 2^a is bounded over the unitary perfect numbers with non-squarefree odd part
-- whose set S of non-simple odd primes is not admissible.
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H1 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hsq S hS hadm
  have hm := hM n hn hsq S hS hadm
  have ha := h1 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4
