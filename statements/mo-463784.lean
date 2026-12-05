import Mathlib

/-!
# The truncated Todd-class inverse

The question gives a proposed inverse for 1 + t/2 + t²/12 through degree
three. This verifies that their product is 1 modulo t⁴ over the rationals.
It is the formal power-series calculation in the question, without asserting
its geometric interpretation.

Source: https://mathoverflow.net/questions/463784
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_463784

theorem main : ∀ t : ℚ,
    (1 + t/2 + t^2/12) * (1 - t/2 + t^2/6 - t^3/24) =
      1 - t^4/144 - t^5/288 := by sorry

end OMA.S_mo_463784