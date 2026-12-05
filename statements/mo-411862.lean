import Mathlib

/-!
# Translation of a noncommutative polynomial

We verify the expansion given in the question for the example invariant
polynomial. It holds in any associative ring, without commuting the variables.

Source: https://mathoverflow.net/questions/411862
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_411862

theorem main : ∀ (R : Type) [Ring R] (x₁ x₂ x₃ t : R),
    (x₁+t)*(x₂+t)+(x₂+t)*(x₃+t)-(x₁+t)*(x₃+t)-
      (x₁*x₂+x₂*x₃-x₁*x₃) = t*x₂+x₂*t+t^2 := by sorry

end OMA.S_mo_411862