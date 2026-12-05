import Mathlib

/-!
# Golden ratio roots for the eight by eight perfect-power matrix

Source: https://math.stackexchange.com/questions/2304557
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We formalize the explicitly displayed case n = 8 of the question. The matrix has
a one in position (i,j), with one-based indices, exactly when i+j is a perfect
power. For the sums 2 through 16, it suffices to test bases 2 through 16 and
exponents 2 through 4. Each of the two real roots of X²−X−1 is an eigenvalue,
expressed by the existence of a nonzero eigenvector.
-/

namespace OMA.S_mse_2304557

def entry (i j : Fin 8) : ℕ :=
  if ∃ b : Fin 17, ∃ e : Fin 5, 2 ≤ b.val ∧ 2 ≤ e.val ∧
      b.val ^ e.val = i.val + j.val + 2 then 1 else 0

def matrix : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => entry i j

theorem main : ∀ x : ℝ, (x = (1 + Real.sqrt 5) / 2 ∨ x = (1 - Real.sqrt 5) / 2) →
    ∃ v : Fin 8 → ℝ, v ≠ 0 ∧ matrix.mulVec v = x • v := by
  sorry

end OMA.S_mse_2304557