import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2.H3.R1

Credit: @aroth01.

The step is hypothesis `H3` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2`: for unitary perfect
numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a = 8 mod 16`, not `47 ∣ n`, not `61 ∣ n`, `a` is bounded.
This reduction splits on whether the prime `103` divides `n`:
* `H1`: `103 ∣ n`;
* `H2`: not `103 ∣ n`.

Why. With `257 ∣ 2 ^ a + 1 (and then 43 ∣ 257 + 1, 11 ∣ 43 + 1)` the exact search of the proofs of steps `...H4.R1.H2.R1.H1` and
`...H2.R1.H1.R1.H2`, run by the kernel as in the proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`,
closes the step in about 1.4 million steps. The checker gives one file 30 minutes, which is about one million steps on
its machines, so the step is cut on the first prime on which the search really branches: the cases take about
0.6 and 0.7 million steps, and each is then one file.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1

-- H1: 103 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → 103 ∣ n → padicValNat 2 n ≤ A

-- H2: 103 does not divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → ¬ 103 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hS he hcls c47 c61 => ?_⟩
  by_cases c : 103 ∣ n
  · exact (h1 n h hS he hcls c47 c61 c).trans (le_max_left _ _)
  · exact (h2 n h hS he hcls c47 c61 c).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H3_R1
