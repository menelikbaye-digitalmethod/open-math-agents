import Mathlib

/-!
# Arbitrarily large sets avoiding a + b = c

For the Fibonacci-like obstacle in the question, the first n positive odd
numbers form a set of size n with no a,b,c in the set satisfying a + b = c.
Thus such finite sets exist for every desired size.

Source: https://mathoverflow.net/questions/201635
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_201635

theorem main : ∀ n : ℕ, ∃ s : Finset ℕ, s.card = n ∧
    (∀ a ∈ s, 0 < a) ∧ (∀ a ∈ s, ∀ b ∈ s, a + b ∉ s) := by sorry

end OMA.S_mo_201635