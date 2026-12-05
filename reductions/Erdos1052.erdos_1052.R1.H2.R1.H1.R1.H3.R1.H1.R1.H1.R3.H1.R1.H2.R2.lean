import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1
import Mathlib

/-!
# Small-Case Elimination, Dyadic Product Split, and Odd-Part Decomposition (R2) for `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1.H2`

We reformulate `Erdos1052.IsUnitaryPerfect n` via three load-bearing arithmetic theorems:
1. `H1`: Lower bound `6 ≤ n` eliminating all small integers `n ≤ 5`.
2. `H2`: Split dyadic Euler-product equation `(2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) = 2 * n`.
3. `H3`: Explicit odd-part decomposition `n = 2 ^ padicValNat 2 n * m` with `Odd m` and `3 ≤ m`.
4. `H4`: The target bound restated directly in terms of `6 ≤ n`, the split dyadic product, and the odd part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) = 2 * n

def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ n = 2 ^ padicValNat 2 n * m

def H4 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, 6 ≤ n → (2 ^ padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, (p ^ n.factorization p + 1) = 2 * n → (∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ n = 2 ^ padicValNat 2 n * m) →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ r^(p-1) ≡ 1 [MOD p^2]))).card ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1.H2 := by
  intro h1 h2 h3 h4 q
  obtain ⟨B, hB⟩ := h4 q
  exact ⟨B, fun n hup => hB n (h1 n hup) (h2 n hup) (h3 n hup)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H2_R2
