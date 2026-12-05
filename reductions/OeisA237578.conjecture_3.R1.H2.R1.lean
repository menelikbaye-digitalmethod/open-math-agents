import OMAReductions.R_OeisA237578_conjecture_3_R1

-- Reduction OeisA237578.conjecture_3.R1.H2.R1 of step OeisA237578.conjecture_3.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Quadratic-Window Reduction for OEIS A237578 (`OeisA237578`)

Eliminates `ℝ` and `Real.sqrt` from the open tail `OMA.R_OeisA237578_conjecture_3_R1.H2`,
reducing `(k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3` for `20000 < n` identically to the pure
natural-number quadratic bound `(k - 3) ^ 2 < 9 * n`.
-/

namespace OMA.R_OeisA237578_conjecture_3_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 20000 < n →
    ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime) →
  (∀ n : ℕ, 20000 < n →
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) < 3 * Real.sqrt (n : ℝ) + 3 ∧
      (Nat.primeCounting (k * n)).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 20000 < n →
    ∃ k : ℕ, 0 < k ∧ (k - 3) ^ 2 < 9 * n ∧ (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_OeisA237578_conjecture_3_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA237578_conjecture_3_R1_H2_R1
