import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1

-- Reduction OeisA38771.conjecture1.R1.H2.R1.H1.R1 of step OeisA38771.conjecture1.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Semiprime Offset Reduction for OEIS A38771 (`OeisA38771`)

Eliminates `ℝ`, `ε > 0`, and `∃ᶠ` from the 2nd-level step `OMA.R_OeisA38771_conjecture1_R1_H2_R1.H1`,
reducing `(q * r : ℝ) ≤ (1 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2` (frequently) to the exact
natural-number inequality `k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2` for every integer `k ≥ 1`
and arbitrarily large `n ≥ N`.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1

open Filter Finset

def H1 : Prop :=
  (∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2) →
  (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      (q * r : ℝ) ≤ (1 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2)

def H2 : Prop :=
  ∀ k N : ℕ, 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1
