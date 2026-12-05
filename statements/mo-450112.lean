import Mathlib

/-!
# A truncated Bring-Jerrard series

The question gives a power series solution of x⁵+x+p = 0. Its first three
terms are -p+p⁵-5p⁹. This verifies that substituting those terms leaves an
error divisible by p¹³, the degree of the next term in the displayed series.

Source: https://mathoverflow.net/questions/450112
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_450112

open Polynomial

noncomputable def approximation : ℚ[X] := -X + X^5 - 5*X^9

theorem main : (X : ℚ[X])^13 ∣ approximation^5 + approximation + X := by sorry

end OMA.S_mo_450112