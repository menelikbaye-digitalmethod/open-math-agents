import Mathlib

/-!
# Real iterates of exp(x)-1 starting at 1
The question notes that the real parts of fⁿ(1) tend to infinity for
f(z)=exp(z)-1. The real recurrence below satisfies the explicit lower
bound uₙ ≥ 1+n/4, and therefore diverges to positive infinity.

Source: https://mathoverflow.net/questions/359739
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_359739

noncomputable def u : ℕ → ℝ
  | 0 => 1
  | n+1 => Real.exp (u n)-1

theorem main : ∀ n : ℕ, 1 + (n:ℝ)/4 ≤ u n := by sorry

end OMA.S_mo_359739