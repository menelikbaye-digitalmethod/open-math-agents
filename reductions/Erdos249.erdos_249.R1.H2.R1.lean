import OMAReductions.R_Erdos249_erdos_249_R1

namespace OMA.R_Erdos249_erdos_249_R1_H2_R1

open scoped Nat

/--
Reduces the Pure-`ℕ` Dyadic Rational-Exclusion Core `OMA.R_Erdos249_erdos_249_R1.H2` by:
1. dividing out `gcd p q` to restrict to coprime pairs `Nat.Coprime p q`;
2. discharging all rationals `p / q ≤ 1` directly at `M = 4` (where `P(4) = 18 > 16 = 2^4`) and all
   rationals `p / q ≥ 3 / 2` directly at `M = 5` (where `P(5) + 7 = 47 < 48 = (3 / 2) * 2^5`),
   narrowing `H2` to coprime pairs in `(1, 3 / 2)` (which also forces `3 ≤ q`).
-/
def H1 : Prop :=
  (∀ p q : ℕ, 3 ≤ q → Nat.Coprime p q → q < p → 2 * p < 3 * q →
    ∃ M : ℕ,
      p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
      q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M) →
  (
    ∀ p q : ℕ, 1 ≤ q → ∃ M : ℕ,
      p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
      q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M
  )

def H2 : Prop :=
  ∀ p q : ℕ, 3 ≤ q → Nat.Coprime p q → q < p → 2 * p < 3 * q →
    ∃ M : ℕ,
      p * 2 ^ M ≤ q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) ∨
      q * (∑ n ∈ Finset.range (M + 1), φ n * 2 ^ (M - n)) + q * (M + 2) < p * 2 ^ M

theorem main : H1 → H2 → OMA.R_Erdos249_erdos_249_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos249_erdos_249_R1_H2_R1
