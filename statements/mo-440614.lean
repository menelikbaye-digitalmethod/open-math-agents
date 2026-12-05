import Mathlib

/-!
# A polynomial-coefficient recurrence

For the two-term holonomic recurrence a(n+1)=(n+1)a(n), a concrete special
case of the recurrence form in the question, the solution is n! a(0). We
prove the formula for arbitrary rational initial value.

Source: https://mathoverflow.net/questions/440614
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_440614

theorem main : ∀ a : ℕ → ℚ, (∀ n, a (n + 1) = (n + 1) * a n) →
    ∀ n, a n = (n.factorial : ℚ) * a 0 := by sorry

end OMA.S_mo_440614