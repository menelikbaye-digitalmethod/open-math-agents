import Mathlib

/-!
# Evaluating the quadratic-exponent sum modulo 5

The question asks for efficient expressions for q(x) modulo a prime. This
formalizes the explicit expression for the special case p = 5.

Source: https://mathoverflow.net/questions/457010
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_457010

theorem main : ∀ x : ZMod 5,
    (∑ k ∈ Finset.range 5, x^(k^2)) = 1 + 2*x + 2*x^4 := by sorry

end OMA.S_mo_457010