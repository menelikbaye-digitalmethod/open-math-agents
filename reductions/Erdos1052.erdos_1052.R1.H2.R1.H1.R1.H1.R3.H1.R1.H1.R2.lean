import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1

/-!
# Subbarao-Warren (1966) / Wall (1975) structural decomposition for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R1.H1

We decompose `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R1.H1` into three classical Subbarao-Warren / Wall theorems and a
strictly narrowed core:
- `H1`: For every unitary perfect number `n`, `5 ≤ n.primeFactors.card ↔ 4 ≤ padicValNat 2 n`
  and `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
- `H2`: For every unitary perfect number `n`, `padicValNat 2 n ≠ 4` and `padicValNat 2 n ≠ 5`.
- `H3`: For every unitary perfect number `n` with `4 ≤ padicValNat 2 n` and `¬ 3 ∣ n`,
  `12 ≤ padicValNat 2 n`, `Even (padicValNat 2 n)`, and `12 ≤ (n.primeFactors.erase 2).card`.
- `H4`: The core statement equipped with all three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (5 ≤ n.primeFactors.card ↔ 4 ≤ padicValNat 2 n) ∧
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    padicValNat 2 n ≠ 4 ∧ padicValNat 2 n ≠ 5

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → ¬ 3 ∣ n →
    12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    
    (5 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n) →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (5 ≤ n.primeFactors.card → ¬ 3 ∣ n →
      12 ≤ padicValNat 2 n ∧ Even (padicValNat 2 n) ∧ 12 ≤ (n.primeFactors.erase 2).card) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    ((n.factorization 3 = 5 ∧ 31 ∣ n ∧ 61 ∣ n ∧
        ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 137, 142, 143, 146, 149, 152, 155, 157, 166, 171, 173, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) ∨
     (n.factorization 3 = 7 ∧ 23 ∣ n ∧ 137 ∣ n ∧ 547 ∣ n ∧
        ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 107, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 193, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1.H1 := by
  rintro h1 h2 h3 ⟨B, h4⟩
  refine ⟨B, fun n hn => ?_⟩
  obtain ⟨hiff, hdvd⟩ := h1 n hn
  obtain ⟨hne4, hne5⟩ := h2 n hn
  exact h4 n hn (fun h5 => by have := hiff.mp h5; omega) hdvd
    (fun h5 hndvd3 => h3 n hn (hiff.mp h5) hndvd3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1_H1_R2
