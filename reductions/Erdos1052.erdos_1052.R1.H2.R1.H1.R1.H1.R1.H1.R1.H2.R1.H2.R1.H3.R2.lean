import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R2

Credit: @aroth01.

The step is hypothesis `H3` of reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1`: for unitary perfect numbers
`n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a = 8 mod 16` (and the sieve conditions of the step), `a` is bounded.
Of the conditions on `a` only `a = 8 mod 16` is kept. This reduction splits on whether the
primes `47` and `61` divide `n`:
* `H1`: `47 ∣ n`;
* `H2`: not `47 ∣ n`, and `61 ∣ n`;
* `H3`: neither `47 ∣ n` nor `61 ∣ n`.

Why these primes. With `257 ∣ 2 ^ a + 1` (and then `43 ∣ 257 + 1`, `11 ∣ 43 + 1`) the exact search of the proofs of
steps `...H4.R1.H2.R1.H1` and `...H2.R1.H1.R1.H2`, run by the kernel as in the proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`, closes the
step in about 3.4 million steps: too long for one file. `47` and then `61` are the first primes on which the search really
branches: the three cases take about 1.2, 0.8 and 1.4 million steps; each is then one file.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

-- H1: 47 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → 47 ∣ n → padicValNat 2 n ≤ A

-- H2: 47 does not divide n, 61 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → 61 ∣ n → padicValNat 2 n ≤ A

-- H3: neither 47 nor 61 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → ¬ 47 ∣ n → ¬ 61 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he _ hcls _ _ => ?_⟩
  by_cases c : 47 ∣ n
  · exact (h1 n h hS he hcls c).trans (le_max_left _ _)
  · by_cases c' : 61 ∣ n
    · exact (h2 n h hS he hcls c c').trans (le_max_of_le_right (le_max_left _ _))
    · exact (h3 n h hS he hcls c c').trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2
