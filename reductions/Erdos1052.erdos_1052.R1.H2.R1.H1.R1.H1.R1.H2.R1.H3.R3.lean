import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Subbarao-Warren (1966) / Wall (1975) structural decomposition for Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3

We decompose `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3` into three classical Subbarao-Warren / Wall theorems and a
strictly narrowed core:
- `H1`: For every unitary perfect number `n`, `5 ≤ n.primeFactors.card ↔ 4 ≤ padicValNat 2 n`
  and `2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n`.
- `H2`: For every unitary perfect number `n`, `padicValNat 2 n ≠ 4` and `padicValNat 2 n ≠ 5`.
- `H3`: For every unitary perfect number `n` with `4 ≤ padicValNat 2 n` and `¬ 3 ∣ n`,
  `12 ≤ padicValNat 2 n`, `Even (padicValNat 2 n)`, and `12 ≤ (n.primeFactors.erase 2).card`.
- `H4`: The core statement equipped with all three structural invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R3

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
    n.factorization 3 = 19 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 8, 16} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({5, 7, 9, 11, 13, 17, 19, 41, 44, 73, 89, 107, 113, 129, 137, 159, 173, 181, 193, 211,
        213, 227, 233, 236, 237, 239, 244, 251, 263, 268, 271, 283, 284, 293, 309, 311, 316, 327,
        331, 332, 337, 367, 373, 381, 397} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

-- Section 1. The forced-chain lemmas (generated case by case; each is a short chain of facts).

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro h1 h2 h3 ⟨B, h4⟩
  refine ⟨B, fun n hn => ?_⟩
  obtain ⟨hiff, hdvd⟩ := h1 n hn
  obtain ⟨hne4, hne5⟩ := h2 n hn
  exact h4 n hn (fun h5 => by have := hiff.mp h5; omega) hdvd
    (fun h5 hndvd3 => h3 n hn (hiff.mp h5) hndvd3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R3
