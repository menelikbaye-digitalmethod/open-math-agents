import OMAReductions.R_OeisA115366_conjecture_R1

-- Reduction OeisA115366.conjecture.R1.H2.R1 of step OeisA115366.conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Window-Bounds Reduction for OEIS A115366 (`OeisA115366`)

Eliminates `ℝ`, the real window endpoints `α, β ∈ [1.77, 1.78]`, division by `Nat.primeCounting' (10 ^ n)`,
and `∀ᶠ` from `OMA.R_OeisA115366_conjecture_R1.H2`, reducing the localization bound to the exact
natural-number inequalities `177 * Nat.primeCounting' (10 ^ n) ≤ 100 * a n` and
`100 * a n ≤ 178 * Nat.primeCounting' (10 ^ n)`.
-/

namespace OMA.R_OeisA115366_conjecture_R1_H2_R1

open Filter OeisA115366

def H1 : Prop :=
  (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    177 * Nat.primeCounting' (10 ^ n) ≤ 100 * a n ∧
      100 * a n ≤ 178 * Nat.primeCounting' (10 ^ n)) →
  (∃ α β : ℝ, 1.77 ≤ α ∧ β ≤ 1.78 ∧ ∀ᶠ N in atTop,
    α ≤ (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) N ∧
    (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) N ≤ β)

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    177 * Nat.primeCounting' (10 ^ n) ≤ 100 * a n ∧
      100 * a n ≤ 178 * Nat.primeCounting' (10 ^ n)

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA115366_conjecture_R1_H2_R1
