import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R4

Credit: @aroth01.

The step is hypothesis `H1` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1`: for unitary perfect
numbers `n = 2 ^ a * 5 ^ 4 * (simple odd primes)` with `a = 2 mod 4` (and the sieve conditions of the step), `a` is
bounded. Of the conditions on `a` only `a = 2 mod 4` is kept. This reduction splits on whether the primes `73` and
`733` divide `n`:
* `H1`: `73 ∣ n`;
* `H2`: not `73 ∣ n`, `733 ∣ n`;
* `H3`: not `73 ∣ n`, not `733 ∣ n`.

Why. With `5 ∣ 2 ^ a + 1` (so `5 ^ 4` does not divide the product of the `p + 1`) and the forced primes
`313 ∣ 1 + 5 ^ 4`, `157 ∣ 313 + 1`, `79 ∣ 157 + 1`, the exact search of the proofs of steps `...H4.R1.H2.R1.H1` and
`...H2.R1.H1.R1.H2`, run by the kernel as in the proof of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`, closes the step in about 1.8 million steps with no
other condition. The checker gives one file 30 minutes, which is about one million steps on its machines, so the
step is cut on the first primes on which the search really branches: the three cases take about 0.76, 0.31 and 0.77
million steps, and each is then one file. With `H1`, `H2`, `H3` the whole case `5 ^ 4` is closed (the other three
hypotheses of reduction `...R1.H2.R1.H1.R1.H2.R1.H2.R1` are proved).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R4

-- H1: 73 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 73 ∣ n → padicValNat 2 n ≤ A

-- H2: 73 does not divide n, 733 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → ¬ 73 ∣ n → 733 ∣ n → padicValNat 2 n ≤ A

-- H3: neither 73 nor 733 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → ¬ 73 ∣ n → ¬ 733 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he hcls _ _ _ _ _ => ?_⟩
  by_cases c : 73 ∣ n
  · exact (h1 n h hS he hcls c).trans (le_max_left _ _)
  · by_cases c' : 733 ∣ n
    · exact (h2 n h hS he hcls c c').trans (le_max_of_le_right (le_max_left _ _))
    · exact (h3 n h hS he hcls c c').trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R4
