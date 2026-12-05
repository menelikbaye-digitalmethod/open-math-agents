import Mathlib

/-!
The unit circle is an example for the question: every complex root of the
restriction x² + y² − 1 to a real line y = kx is real.

Source: https://mathoverflow.net/questions/225548
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_225548

theorem main : ∀ (k : ℝ) (z : ℂ),
    z ^ 2 + ((k : ℂ) * z) ^ 2 - 1 = 0 → z.im = 0 := by sorry

end OMA.S_mo_225548