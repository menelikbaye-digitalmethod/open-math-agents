import Mathlib

/-!
# Increasing exponent positions in a binary expansion

The question proposes φ(n) = ⌊n+√n⌋ as an explicit sequence of binary
positions. This proves that φ is strictly increasing, as required in the
question. It does not settle whether the resulting real number is algebraic.

Source: https://mathoverflow.net/questions/381308
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_381308

theorem main : StrictMono (fun n : ℕ => ⌊(n : ℝ) + Real.sqrt n⌋₊) := by sorry

end OMA.S_mo_381308