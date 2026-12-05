import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H1
-- Credit: @zangetsu787

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-- Leaf a % 4 = 0. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 0 → padicValNat 2 n ≤ A

/-- Leaf a % 4 = 1. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 1 → padicValNat 2 n ≤ A

/-- Leaf a % 4 = 2. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

/-- Leaf a % 4 = 3. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) →
    padicValNat 2 n % 4 = 3 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro h0 h1 h2 h3
  obtain ⟨A0, hA0⟩ := h0
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  obtain ⟨A3, hA3⟩ := h3
  refine ⟨max (max A0 A1) (max A2 A3), ?_⟩
  intro n perf ker seven hi sieve ferm odd no1291 nohigh
  have hcases : padicValNat 2 n % 4 = 0 ∨ padicValNat 2 n % 4 = 1 ∨
      padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 4 = 3 := by omega
  rcases hcases with r0 | r1 | r2 | r3
  · exact (hA0 n perf ker seven hi sieve ferm odd no1291 nohigh r0).trans
      (le_trans (le_max_left A0 A1) (le_max_left (max A0 A1) (max A2 A3)))
  · exact (hA1 n perf ker seven hi sieve ferm odd no1291 nohigh r1).trans
      (le_trans (le_max_right A0 A1) (le_max_left (max A0 A1) (max A2 A3)))
  · exact (hA2 n perf ker seven hi sieve ferm odd no1291 nohigh r2).trans
      (le_trans (le_max_left A2 A3) (le_max_right (max A0 A1) (max A2 A3)))
  · exact (hA3 n perf ker seven hi sieve ferm odd no1291 nohigh r3).trans
      (le_trans (le_max_right A2 A3) (le_max_right (max A0 A1) (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R1
