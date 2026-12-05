import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R2

Credit: @aroth01.

The step is hypothesis `H2` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1`: for unitary perfect
numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a = 4 mod 8`, `a` is bounded.
This reduction splits on whether the primes `19` and `47` divide `n`:
* `H1`: `19 ∣ n`;
* `H2`: not `19 ∣ n`, `47 ∣ n`;
* `H3`: not `19 ∣ n`, not `47 ∣ n`.

Why. With `17 ∣ 2 ^ a + 1` the exact search of the proofs of steps `...H4.R1.H2.R1.H1` and
`...H2.R1.H1.R1.H2`, run by the kernel as in the proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`,
closes the step in about 2.0 million steps. The checker gives one file 30 minutes, which is about one million steps on
its machines, so the step is cut on the first primes on which the search really branches: the cases take about
0.5, 0.4 and 0.7 million steps, and each is then one file.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

-- H1: 19 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 19 ∣ n → padicValNat 2 n ≤ A

-- H2: 19 does not divide n, 47 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → ¬ 19 ∣ n → 47 ∣ n → padicValNat 2 n ≤ A

-- H3: 19 does not divide n, 47 does not divide n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → ¬ 19 ∣ n → ¬ 47 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he _ hcls _ _ => ?_⟩
  by_cases c : 19 ∣ n
  · exact (h1 n h hS he hcls c).trans (le_max_left _ _)
  · by_cases c' : 47 ∣ n
    · exact (h2 n h hS he hcls c c').trans (le_max_of_le_right (le_max_left _ _))
    · exact (h3 n h hS he hcls c c').trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2
