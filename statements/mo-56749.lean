import Mathlib

/-!
# A sumset decomposition for finite intervals

The question asks how to recognize sets of the form A+B. For nonnegative
integers m and n, the sumset of the intervals {0,...,m} and {0,...,n}
is exactly {0,...,m+n}. The statement spells out sumset membership.

Source: https://mathoverflow.net/questions/56749
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_56749

theorem main : ∀ m n t : ℕ,
    (∃ a b : ℕ, a ≤ m ∧ b ≤ n ∧ t = a + b) ↔ t ≤ m + n := by sorry

end OMA.S_mo_56749