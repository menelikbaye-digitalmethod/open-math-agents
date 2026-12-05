import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2.R1

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Splits step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H2` (unitary perfect `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`, `a = 4 mod 8`, `5 ∣ n`,
`7 ∣ n`, `¬ 13 ∣ n`; a step of @cole-dexter's reduction) by which of `47`, `191`, `1783` divide `n`. Each part
is one region of the exact search of the step (kernel `3 ^ 7`, roots `547` and `17`, method of @aroth01). One
file for all 0.23 million states of the search needed more than 30 CPU-minutes and 9 GB in a local check; each
part has at most 0.09 million.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 47 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 47 ∣ n → 191 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 47 ∣ n → ¬ 191 ∣ n → 1783 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → ¬ 47 ∣ n → ¬ 191 ∣ n → ¬ 1783 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨A1 + A2 + A3 + A4, fun n h hS he ha b0 b1 b2 => ?_⟩
  by_cases c47 : 47 ∣ n
  · exact (h1 n h hS he ha b0 b1 b2 c47).trans (by omega)
  · by_cases c191 : 191 ∣ n
    · exact (h2 n h hS he ha b0 b1 b2 c47 c191).trans (by omega)
    · by_cases c1783 : 1783 ∣ n
      · exact (h3 n h hS he ha b0 b1 b2 c47 c191 c1783).trans (by omega)
      · exact (h4 n h hS he ha b0 b1 b2 c47 c191 c1783).trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1
