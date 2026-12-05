import Mathlib

/-!
An illustrative quadratic change of generator for the discriminant question:
if r² = 5, then θ = (1+r)/2 satisfies θ²-θ-1 = 0 and r = 2θ-1. Modulo 2,
X²-5 has a repeated root, while X²-X-1 has no root in F₂. Thus the reduction
behavior can change with the integral primitive generator.

Source: https://mathoverflow.net/questions/239233
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239233

open Polynomial

theorem main :
    (∀ r : ℝ, r ^ 2 = 5 → ((1 + r) / 2) ^ 2 - ((1 + r) / 2) - 1 = 0 ∧
      2 * ((1 + r) / 2) - 1 = r) ∧
    (∀ x : ZMod 2, x ^ 2 - 5 = (x + 1) ^ 2) ∧
    ((1 : ZMod 2) ^ 2 - 5 = 0 ∧ 2 * (1 : ZMod 2) = 0) ∧
    (∀ x : ZMod 2, x ^ 2 - x - 1 ≠ 0) := by sorry

end OMA.S_mo_239233