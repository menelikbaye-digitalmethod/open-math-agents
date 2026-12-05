import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1

-- Reduction OeisA38771.conjecture1.R1.H2.R1.H2.R1 of step OeisA38771.conjecture1.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator Reduction of Admissible Semiprime Primorial Offsets (`OeisA38771`)

Reduces `OMA.R_OeisA38771_conjecture1_R1_H2_R1.H2` (eventual existence of an admissible
semiprime `q * r ≤ (2 + ε) * p_n ^ 2` with `p_n# + q * r` prime) completely out of `ℝ`,
`ε > 0`, and `∀ᶠ` into a pure-`ℕ` inequality: for every `m ≥ 1`, eventually there exist
admissible primes `q, r ≥ p_n` with `m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2`.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1

open Filter Finset

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2) →
  (
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ q r : ℕ,
      (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
          ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
        (q * r : ℝ) ≤ (2 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1
