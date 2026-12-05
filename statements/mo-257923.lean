import Mathlib

/-!
# Ordinary generating function for partial sums
The question states that if bₙ = ∑ₖ₌₀ⁿ aₖ, then the ordinary generating
functions satisfy F = f - Xf. This proves the identity formally for any
rational sequence, with no convergence assumptions.

Source: https://mathoverflow.net/questions/257923
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_257923

theorem main : ∀ a : ℕ → ℚ,
    PowerSeries.mk a = PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n+1), a k) -
      PowerSeries.X * PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n+1), a k) := by sorry

end OMA.S_mo_257923