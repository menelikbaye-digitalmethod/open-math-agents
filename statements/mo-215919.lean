import Mathlib

/-!
# A finite instance of the factorial promise problem

For p = 5 and s = 2 in the question, we classify all promised inputs a < p
that satisfy 0 < a! mod p < s. Exactly a = 0, 1, and 3 satisfy it.

Source: https://mathoverflow.net/questions/215919
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_215919

theorem main : Nat.Prime 5 ∧ ∀ a : ℕ, a < 5 →
    ((0 < a.factorial % 5 ∧ a.factorial % 5 < 2) ↔ a = 0 ∨ a = 1 ∨ a = 3) := by sorry

end OMA.S_mo_215919