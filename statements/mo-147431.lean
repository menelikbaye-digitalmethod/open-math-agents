import Mathlib

/-!
# A constant-ratio obstruction to the stated lemma

The question's preliminary lemma counts exponents n for all rational α,β.
As stated it cannot hold for any nonempty set Q: choose α to be any element
of Q and β = 1. Then every positive exponent gives the same element of Q.
The theorem gives arbitrarily many distinct positive exponents, so positive
density cannot repair the assertion without restricting β or the counting.

Source: https://mathoverflow.net/questions/147431
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_147431

theorem main : ∀ Q : Set ℕ, Q.Nonempty → ∀ N : ℕ,
    ∃ α β : ℚ, ∃ ns : Finset ℕ, N < ns.card ∧
      ∀ n ∈ ns, 0 < n ∧ ∃ k ∈ Q, α * β ^ n = (k : ℚ) := by sorry

end OMA.S_mo_147431