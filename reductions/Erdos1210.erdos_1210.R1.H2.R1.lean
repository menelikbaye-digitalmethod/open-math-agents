import OMAReductions.R_Erdos1210_erdos_1210_R1

-- Reduction Erdos1210.erdos_1210.R1.H2.R1 of step Erdos1210.erdos_1210.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Erdős Problem 1210 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1210_erdos_1210_R1.H2` completely out of `ℚ` and rational division `/`:
letting `S = (Finset.range n).filter Nat.Prime`, `P = ∏ b ∈ B, b` (positive since `2 ≤ b`),
and `Q = ∏ p ∈ S, p` (positive since primes are positive), multiplying by `P * Q > 0`
reduces `∑ b ∈ B, 1 / b ≤ ∑ p ∈ S, 1 / p + C` losslessly to the pure-`ℕ` inequality
`Q * ∑ b ∈ B, P / b ≤ P * ∑ p ∈ S, Q / p + C * P * Q`.
-/

namespace OMA.R_Erdos1210_erdos_1210_R1_H2_R1

open Finset

def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    let S : Finset ℕ := (Finset.range n).filter Nat.Prime
    let P : ℕ := ∏ b ∈ B, b
    let Q : ℕ := ∏ p ∈ S, p
    Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q) →
  (
    ∃ C : ℕ, ∀ n : ℕ, ∀ B : Finset ℕ,
      (∀ b ∈ B, 2 ≤ b ∧ b < n) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
      ∑ b ∈ B, (1 : ℚ) / (b : ℚ) ≤
        (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ)
  )

def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    let S : Finset ℕ := (Finset.range n).filter Nat.Prime
    let P : ℕ := ∏ b ∈ B, b
    let Q : ℕ := ∏ p ∈ S, p
    Q * (∑ b ∈ B, P / b) ≤ P * (∑ p ∈ S, Q / p) + C * P * Q

theorem main : H1 → H2 → OMA.R_Erdos1210_erdos_1210_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1210_erdos_1210_R1_H2_R1
