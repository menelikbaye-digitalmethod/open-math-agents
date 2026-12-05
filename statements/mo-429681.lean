import Mathlib

/-!
# Initial coefficients of a square root of the theta series

The question gives the first terms 1 + q - q²/2 of a formal square root of
1 + 2q + 2q⁴ + ⋯. After multiplying by four to clear denominators, we verify
that its square agrees with the displayed theta series through degree two.

Source: https://mathoverflow.net/questions/429681
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_429681

open Polynomial

theorem main : (X : ℤ[X])^3 ∣ (2 + 2*X - X^2)^2 - (4 + 8*X) := by sorry

end OMA.S_mo_429681