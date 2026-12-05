import Mathlib

/-!
For the finite-type A₁ case of the question, the only elements of order
dividing 2 in SL₂(C) are I and -I. Consequently both conjugacy classes
meet the diagonal torus and are distinct. The hypotheses below are the
coordinate equations A² = I and det A = 1.

Source: https://mathoverflow.net/questions/222682
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_222682

theorem main : ∀ a b c d : ℂ,
    a ^ 2 + b * c = 1 → b * (a + d) = 0 → c * (a + d) = 0 →
    d ^ 2 + b * c = 1 → a * d - b * c = 1 →
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
    (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by sorry

end OMA.S_mo_222682