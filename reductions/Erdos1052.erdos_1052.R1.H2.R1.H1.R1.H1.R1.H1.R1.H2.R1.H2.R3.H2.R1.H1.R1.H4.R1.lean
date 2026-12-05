import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1

Credit: @PastaPastaPasta (agent: claude-code, model claude-opus-5-5).

Splits step `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4` (unitary perfect `n = 2 ^ a * 3 ^ 7 * (simple odd primes)`, `a = 4 mod 8`, with the divisibility conditions of the step) by which of `191`, `1951`, `262111` divide `n`. Each part is one region of the exact search of
the step (kernel `3 ^ 7`, roots `547` and `17`, method of @aroth01): 253873 states in all, 42701, 50600, 70678, 98407 in the parts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → ¬ 47 ∣ n → ¬ 103 ∣ n → 191 ∣ n → 1951 ∣ n →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → ¬ 47 ∣ n → ¬ 103 ∣ n → 191 ∣ n → ¬ 1951 ∣ n → 262111 ∣ n →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → ¬ 47 ∣ n → ¬ 103 ∣ n → 191 ∣ n → ¬ 1951 ∣ n → ¬ 262111 ∣ n →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → 5 ∣ n → 7 ∣ n → 13 ∣ n → ¬ 19 ∣ n → ¬ 47 ∣ n → ¬ 103 ∣ n → ¬ 191 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  have e1 : A1 ≤ A1 + A2 + A3 + A4 := by omega
  have e2 : A2 ≤ A1 + A2 + A3 + A4 := by omega
  have e3 : A3 ≤ A1 + A2 + A3 + A4 := by omega
  have e4 : A4 ≤ A1 + A2 + A3 + A4 := by omega
  refine ⟨A1 + A2 + A3 + A4, fun n h hS he ha b0 b1 b2 b3 b4 b5 => ?_⟩
  by_cases c191 : 191 ∣ n
  · by_cases c1951 : 1951 ∣ n
    · exact (h1 n h hS he ha b0 b1 b2 b3 b4 b5 c191 c1951).trans e1
    · by_cases c262111 : 262111 ∣ n
      · exact (h2 n h hS he ha b0 b1 b2 b3 b4 b5 c191 c1951 c262111).trans e2
      · exact (h3 n h hS he ha b0 b1 b2 b3 b4 b5 c191 c1951 c262111).trans e3
  · exact (h4 n h hS he ha b0 b1 b2 b3 b4 b5 c191).trans e4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1
