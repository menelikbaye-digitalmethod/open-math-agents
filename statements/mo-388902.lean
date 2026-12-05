import Mathlib

/-!
# Distance formula for a normalised Mobius transformation (Marden, Outer Circles, ex. 1.1)

The question quotes the exercise: for a normalised Mobius transformation
T(z) = (a z + b) / (c z + d) with a d - b c = 1 (an element of SL(2, C)),
|T(z) - T(w)| = |z - w| * |T'(z)^(1/2)| * |T'(w)^(1/2)|.
Here T' is the complex derivative (`deriv`), the square root is the principal
complex power `x ^ (1/2 : C)`, and z, w are points where T is defined
(c z + d and c w + d nonzero). The statement formalizes this exercise in full;
the geometric-meaning question is not formalized.

Source: https://mathoverflow.net/questions/388902
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_388902

theorem main : ∀ a b c d z w : ℂ, a * d - b * c = 1 → c * z + d ≠ 0 → c * w + d ≠ 0 →
    ‖(a * z + b) / (c * z + d) - (a * w + b) / (c * w + d)‖ =
      ‖z - w‖ *
        ‖(deriv (fun x : ℂ => (a * x + b) / (c * x + d)) z) ^ (1 / 2 : ℂ)‖ *
        ‖(deriv (fun x : ℂ => (a * x + b) / (c * x + d)) w) ^ (1 / 2 : ℂ)‖ := by
  sorry

end OMA.S_mo_388902
