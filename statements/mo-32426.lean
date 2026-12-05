import Mathlib
/-! # Vector spaces with natural bases
https://mathoverflow.net/questions/32426

The two characteristic-root sequences give unique coordinates on the real Fibonacci recurrence space.
-/
namespace OMA.S_mo_32426
noncomputable def p : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def q : ℝ := (1 - Real.sqrt 5) / 2
def Recurs (x : ℕ → ℝ) : Prop := ∀ n, x (n+2) = x (n+1) + x n
theorem main : Recurs (fun n => p^n) ∧ Recurs (fun n => q^n) ∧
    ∀ x : ℕ → ℝ, Recurs x → ∃! c : ℝ × ℝ, ∀ n : ℕ, x n = c.1 * p^n + c.2 * q^n := by sorry
end OMA.S_mo_32426
